import DistributedAlgorithms.IOA.AsyncLayeredBFSReplies

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def stamp (s : Local Edge) : Nat := (s.lastPhase.map Nat.succ).getD 0

def PhaseClockOK (s : Local Edge) : Prop :=
  match s.mode with
  | .advance h => stamp s = h
  | .active h => s.lastPhase = some h
  | .idle | .done => True

def ClockStep (s t : Local Edge) : Prop :=
  PhaseClockOK t ∧ stamp s ≤ stamp t ∧
    (∀ h, t.mode = .active h → stamp s = stamp t → s.mode = .active h) ∧
    (stamp s < stamp t → ∃ h, t.mode = .active h)

omit [DecidableEq Edge] in
private theorem clock_keep {s t : Local Edge} (ok : PhaseClockOK s)
    (phase : t.lastPhase = s.lastPhase) (mode : t.mode = s.mode) : ClockStep s t := by
  refine ⟨?_,?_,(fun h active _ => mode ▸ active),?_⟩
  · unfold PhaseClockOK at *
    rw [mode,phase]
    cases old : s.mode <;> simp_all [stamp]
  · simp [stamp,phase]
  · simp [stamp,phase]

private theorem start_clock (s : Local Edge) (i : Node) (h : Nat)
    (older : stamp s ≤ h) : ClockStep s (startLayer G i h s) := by
  unfold startLayer
  split <;> constructor
  all_goals
    first
    | rfl
    | constructor
      · simpa [stamp] using older.step
      · constructor
        · intro j _ same
          have impossible : stamp s = h+1 := by simpa [stamp] using same
          omega
        · exact fun _ => ⟨h,rfl⟩

omit [DecidableEq Edge] in
private theorem notify_clock (s : Local Edge) (i : Node) : ClockStep s (finishNotify G i s) := by
  refine ⟨trivial,Nat.le_refl _,?_,fun lt => (Nat.lt_irrefl _ lt).elim⟩
  intro j active
  cases active

private theorem close_clock {i : Node} {s t : Local Edge} {h : Nat}
    (active : s.mode = .active h) (ok : PhaseClockOK s) (closes : closeLayer G root i h s t) :
    ClockStep s t := by
  have before : s.lastPhase = some h := by simpa [PhaseClockOK,active] using ok
  unfold closeLayer at closes
  split at closes
  · split at closes
    · subst t
      refine ⟨?_,Nat.le_refl _,?_,fun lt => (Nat.lt_irrefl _ lt).elim⟩
      · simp [PhaseClockOK,stamp,before]
      · intro j invalid
        cases invalid
    · subst t
      exact notify_clock s i
  · obtain ⟨_,_,rfl⟩ := closes
    refine ⟨trivial,Nat.le_refl _,?_,fun lt => (Nat.lt_irrefl _ lt).elim⟩
    intro j invalid
    cases invalid

private theorem phase_guard_clock (i : Node) (e : Edge) (h : Nat) (s : Local Edge)
    (ok : PhaseClockOK s) : ClockStep s (phaseReceived G i e h s) := by
  unfold phaseReceived
  split
  · rename_i guard
    apply start_clock
    have fresh := guard.2.2.2
    cases previous : s.lastPhase with
    | none => simp [stamp,previous]
    | some j =>
      have lt : j < h := by simpa [previous] using fresh
      simpa [stamp,previous] using Nat.succ_le_of_lt lt
  · exact clock_keep ok rfl rfl

theorem local_phase_clock {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (ok : PhaseClockOK s) (move : localStep G root i s a t) : ClockStep s t := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact clock_keep ok rfl rfl
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact clock_keep ok rfl rfl
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact clock_keep ok rfl rfl
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,mode,rfl⟩ := move
      apply start_clock
      have eq : stamp s = h := by simpa [PhaseClockOK,mode] using ok
      exact eq.le
    | complete =>
      obtain ⟨_,_,_,_,active,closes⟩ := move
      exact close_clock active ok closes
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    split
    · exact clock_keep ok rfl rfl
    · cases m <;> simp only [handleFrame]
      case phase h => exact phase_guard_clock i e h s ok
      case search h =>
        unfold searchReceived
        split <;> exact clock_keep ok rfl rfl
      case answer h found =>
        simp only [answerReceived]
        split <;> exact clock_keep ok rfl rfl
      case done h found =>
        simp only [doneReceived]
        split <;> exact clock_keep ok rfl rfl
      case finished =>
        split
        · exact notify_clock s i
        · exact clock_keep ok rfl rfl

theorem actual_clock_step (run : r.IsExecution (network G root)) (k : Nat) (i : Node)
    (before : PhaseClockOK (node (r.stateAt k) i)) :
    ClockStep (node (r.stateAt k) i) (node (r.stateAt (k+1)) i) := by
  cases hit : r.events.get? k with
  | none =>
    have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
    rw [same]
    exact clock_keep before rfl rfl
  | some event =>
    obtain ⟨a,t⟩ := event
    have step := run.2 _ _ _ hit
    rw [Path.poststate hit]
    by_cases here : actor G a = i
    · subst i
      exact local_phase_clock before (actor_step step)
    · rw [other_endpoint step here]
      exact clock_keep before rfl rfl

theorem actual_clock_ok (run : r.IsExecution (network G root)) (k : Nat) (i : Node) :
    PhaseClockOK (node (r.stateAt k) i) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init]
    by_cases here : i = root <;> simp [start,here,PhaseClockOK,stamp]
  | succ k ih => exact (actual_clock_step run k i ih).1

theorem actual_stamp_mono (run : r.IsExecution (network G root)) (i : Node) :
    Monotone (fun k => stamp (node (r.stateAt k) i)) := by
  intro a b later
  induction later with
  | refl => rfl
  | @step k _ ih =>
    exact ih.trans (actual_clock_step run k i (actual_clock_ok run k i)).2.1

theorem active_stamp (run : r.IsExecution (network G root)) {k : Nat} {i : Node} {h : Nat}
    (phase : (node (r.stateAt k) i).mode = .active h) :
    stamp (node (r.stateAt k) i) = h+1 := by
  have previous : (node (r.stateAt k) i).lastPhase = some h := by
    simpa [PhaseClockOK,phase] using actual_clock_ok run k i
  simp [stamp,previous]

/-- Reaching the same active phase at two boundaries certifies it stayed
active throughout. A new activation would have advanced the phase stamp. -/
theorem active_between (run : r.IsExecution (network G root)) {a b : Nat} {i : Node} {h : Nat}
    (first : (node (r.stateAt a) i).mode = .active h)
    (last : (node (r.stateAt b) i).mode = .active h)
    {k : Nat} (lo : a ≤ k) (hi : k ≤ b) :
    (node (r.stateAt k) i).mode = .active h := by
  have fixed (j : Nat) (after : a ≤ j) (before : j ≤ b) :
      stamp (node (r.stateAt j) i) = h+1 := by
    have lower : stamp (node (r.stateAt a) i) ≤ stamp (node (r.stateAt j) i) :=
      actual_stamp_mono run i after
    have upper : stamp (node (r.stateAt j) i) ≤ stamp (node (r.stateAt b) i) :=
      actual_stamp_mono run i before
    rw [active_stamp run first] at lower
    rw [active_stamp run last] at upper
    exact Nat.le_antisymm upper lower
  have backward (j : Nat) (after : a ≤ j) (later : j+1 ≤ b)
      (next : (node (r.stateAt (j+1)) i).mode = .active h) :
      (node (r.stateAt j) i).mode = .active h := by
    have same : stamp (node (r.stateAt j) i) = stamp (node (r.stateAt (j+1)) i) :=
      (fixed j after (by omega)).trans (fixed (j+1) (by omega) later).symm
    exact (actual_clock_step run j i (actual_clock_ok run j i)).2.2.1 h next same
  have go (n : Nat) : ∀ j, a ≤ j → j+n = b → (node (r.stateAt j) i).mode = .active h := by
    induction n with
    | zero =>
      intro j _ eq
      have same : j = b := by omega
      exact same ▸ last
    | succ n ih =>
      intro j after eq
      exact backward j after (by omega) (ih (j+1) (by omega) (by omega))
  exact go (b-k) k lo (by omega)

/-- The local completion theorem needs only the endpoints of the active
phase. The execution invariant supplies the continuous interval. -/
theorem phase_barrier_reply_origins {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (first : (node (r.stateAt a) i).mode = .active h)
    (last : (node (r.stateAt b) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ j l k, j < l ∧ l < k ∧ a ≤ k ∧ k < b ∧ ∃ found generation t u v,
      r.events.get? j = some (generation,t) ∧
      r.events.get? l = some (.send (G.reverse e) (reply kind h found),u) ∧
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),v) ∧
      ReplyOrigin (G := G) (root := root) kind h found (G.reverse e) (G.target e)
        (node (r.stateAt j) (G.target e)) generation :=
  complete_requires_reply_origins run span (fun _ lo hi => active_between run first last lo hi)
    ready kind e port initialWait

private theorem start_layer_active (i : Node) (h : Nat) (s : Local Edge) :
    (startLayer G i h s).mode = .active h := by
  unfold startLayer
  split <;> rfl

/-- An actual frontier completion proves that every eligible outgoing search
was received, then answered, before the completion. -/
theorem frontier_completed_searches {i : Node} {h a b : Nat} {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (eligible : searchEligible G i s e) :
    ∃ j l k, j < l ∧ l < k ∧ a ≤ k ∧ k < b ∧ ∃ found u v w,
      r.events.get? j = some (.receive e (.search h),u) ∧
      r.events.get? l = some (.send (G.reverse e) (.answer h found),v) ∧
      r.events.get? k = some (.receive (G.reverse e) (.answer h found),w) ∧
      (found = true ↔ (node (r.stateAt j) (G.target e)).depth = none) := by
  have first : (node (r.stateAt a) i).mode = .active h := by rw [began,start_layer_active]
  have waits : waiting .search (node (r.stateAt a) i) e = true := by
    rw [began]
    exact (start_layer_waiting h s i e).1.mpr ⟨frontier,eligible⟩
  obtain ⟨_,_,ready,_,_,_⟩ := actor_step (run.2 _ _ _ closed)
  obtain ⟨j,l,k,gen,send,lower,upper,found,event,u,v,w,produced,sent,received,origin⟩ :=
    phase_barrier_reply_origins run span first last ready .search e eligible.1 waits
  have reason : event = .receive e (.search h) ∧
      (found = true ↔ (node (r.stateAt j) (G.target e)).depth = none) := by
    simpa [ReplyOrigin,G.reverse_reverse] using origin
  exact ⟨j,l,k,gen,send,lower,upper,found,u,v,w,reason.1 ▸ produced,sent,received,reason.2⟩

end DistributedAlgorithms.LayeredBFS

import DistributedAlgorithms.IOA.AsyncLayeredBFSPhaseExact
import DistributedAlgorithms.IOA.LabeledFIFOProjection

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def probeMark (kind : ProbeKind) (h : Nat) (m : Frame) : Bool :=
  match kind, m with
  | .phase, .phase j | .search, .search j => decide (j = h)
  | _, _ => false

@[simp] theorem probeMark_true {kind : ProbeKind} {h : Nat} {m : Frame} :
    probeMark kind h m = true ↔ m = probe kind h := by
  cases kind <;> cases m <;> simp [probeMark,probe]

def probeSend (kind : ProbeKind) (h : Nat) (e : Edge) : Act Node Edge → Nat
  | .send d m => if d = e ∧ probeMark kind h m = true then 1 else 0
  | _ => 0

def probeCount (kind : ProbeKind) (h : Nat) (e : Edge) (s : Local Edge) : Nat :=
  (s.pending e).countP (probeMark kind h)

def probeCredit (h : Nat) (s : Local Edge) : Nat := if h < stamp s then 1 else 0

private theorem append_other_count {s : Local Edge} {e d : Edge} {m : Frame}
    {kind : ProbeKind} {h : Nat} (other : probeMark kind h m = false) :
    probeCount kind h e (appendOn s d m) = probeCount kind h e s := by
  by_cases same : e = d
  · subst d
    simp [probeCount,appendOn,List.countP_append,other]
  · simp [probeCount,appendOn,Function.update_of_ne same]

omit [DecidableEq Edge] in
private theorem notification_probe_count (kind : ProbeKind) (h : Nat) (i : Node) (e : Edge) (s : Local Edge) :
    probeCount kind h e (finishNotify G i s) = probeCount kind h e s := by
  simp only [probeCount,finishNotify]
  split <;> cases kind <;> simp [List.countP_append,probeMark]

private theorem local_probe_start_bound (kind : ProbeKind) (h j : Nat) (i : Node) (e : Edge) (s : Local Edge)
    (ready : stamp s ≤ j) :
    probeCount kind h e (startLayer G i j s) + probeCredit h s ≤
      probeCount kind h e s + probeCredit h (startLayer G i j s) := by
  have mono : (if h < stamp s then 1 else 0) ≤ (if h < j+1 then 1 else 0) := by
    by_cases credit : h < stamp s
    · have more : h < j+1 := by omega
      simp [credit,more]
    · simp [credit]
  have newCredit :
      (if j = h then 1 else 0) + (if h < stamp s then 1 else 0) ≤ (if h < j+1 then 1 else 0) := by
    by_cases same : j = h
    · subst j
      simp [Nat.not_lt_of_ge ready]
    · simpa [same] using mono
  by_cases front : s.depth = some j
  · simp only [startLayer,ite_eq_left front,probeCount,probeCredit,stamp]
    change (if searchEligible G i s e then s.pending e ++ [.search j] else s.pending e).countP
      (probeMark kind h) + (if h < stamp s then 1 else 0) ≤
        (s.pending e).countP (probeMark kind h) + (if h < j+1 then 1 else 0)
    split
    · cases kind
      · simpa [List.countP_append,probeMark] using
          Nat.add_le_add_left mono ((s.pending e).countP (probeMark .phase h))
      · simpa [List.countP_append,probeMark,Nat.add_assoc] using
          Nat.add_le_add_left newCredit ((s.pending e).countP (probeMark .search h))
    · exact Nat.add_le_add_left mono _
  · simp only [startLayer,ite_eq_right front,probeCount,probeCredit,stamp]
    change (if childPort G i s e then s.pending e ++ [.phase j] else s.pending e).countP
      (probeMark kind h) + (if h < stamp s then 1 else 0) ≤
        (s.pending e).countP (probeMark kind h) + (if h < j+1 then 1 else 0)
    split
    · cases kind
      · simpa [List.countP_append,probeMark,Nat.add_assoc] using
          Nat.add_le_add_left newCredit ((s.pending e).countP (probeMark .phase h))
      · simpa [List.countP_append,probeMark] using
          Nat.add_le_add_left mono ((s.pending e).countP (probeMark .search h))
    · exact Nat.add_le_add_left mono _

private theorem non_send_probe_budget {s t : Local Edge} {i : Node} {a : Act Node Edge}
    (kind : ProbeKind) (h : Nat) (e : Edge)
    (ok : PhaseClockOK s) (move : localStep G root i s a t)
    (noSend : ∀ d m, a ≠ .send d m) :
    probeCount kind h e t + probeCredit h s ≤ probeCount kind h e s + probeCredit h t := by
  cases a with
  | send d m => exact (noSend d m rfl).elim
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact Nat.le_refl _
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact Nat.le_refl _
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,j,mode,rfl⟩ := move
      have eq : stamp s = j := by simpa [PhaseClockOK,mode] using ok
      exact local_probe_start_bound kind h j i e s eq.le
    | complete =>
      obtain ⟨_,_,_,_,_,close⟩ := move
      unfold closeLayer at close
      split at close
      · split at close
        · subst t
          exact Nat.le_refl _
        · subst t
          rw [notification_probe_count]
          exact Nat.le_refl _
      · obtain ⟨d,_,rfl⟩ := close
        rw [append_other_count (s := {s with mode := .idle})
          (show probeMark kind h (.done _ _) = false by cases kind <;> rfl)]
        exact Nat.le_refl _
  | receive d m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped]
    · rw [ite_eq_right stopped]
      cases m <;> simp only [handleFrame]
      case phase j =>
        unfold phaseReceived
        split
        · rename_i guard
          apply local_probe_start_bound
          have fresh := guard.2.2.2
          cases previous : s.lastPhase with
          | none => simp [stamp,previous]
          | some p =>
            have earlier : p < j := by simpa [previous] using fresh
            simpa [stamp,previous] using Nat.succ_le_of_lt earlier
        · rfl
      case search j =>
        unfold searchReceived
        split
        · rw [append_other_count (s := {s with depth := some (j+1),parent := some d})
            (show probeMark kind h (.answer j true) = false by cases kind <;> rfl)]
          exact Nat.le_refl _
        · rw [append_other_count (show probeMark kind h (.answer j false) = false by cases kind <;> rfl)]
          exact Nat.le_refl _
      case answer j found => simp only [answerReceived]; split <;> exact Nat.le_refl _
      case done j found => simp only [doneReceived]; split <;> exact Nat.le_refl _
      case finished =>
        split
        · rw [notification_probe_count]
          exact Nat.le_refl _
        · exact Nat.le_refl _

private theorem local_probe_budget {s t : Local Edge} {i : Node} {a : Act Node Edge}
    (kind : ProbeKind) (h : Nat) (e : Edge)
    (ok : PhaseClockOK s) (move : localStep G root i s a t) :
    probeCount kind h e t + probeSend kind h e a + probeCredit h s ≤
      probeCount kind h e s + probeCredit h t := by
  cases a with
  | send d m =>
    obtain ⟨_,_,tail,old,rfl⟩ := move
    by_cases same : e = d
    · subst d
      by_cases marked : probeMark kind h m = true
      · simp [probeCount,probeCredit,stamp,probeSend,old,marked]
        exact Nat.le_refl _
      · have off : probeMark kind h m = false := Bool.eq_false_of_not_eq_true marked
        simp [probeCount,probeCredit,stamp,probeSend,old,off]
        exact Nat.le_refl _
    · simp [probeCount,probeCredit,stamp,probeSend,same,Ne.symm same,Function.update_of_ne]
      exact Nat.le_refl _
  | invoke i x => exact x.elim
  | stop j => exact non_send_probe_budget kind h e ok move (by intro d m eq; cases eq)
  | respond j x => exact non_send_probe_budget kind h e ok move (by intro d m eq; cases eq)
  | internal j cmd => exact non_send_probe_budget kind h e ok move (by intro d m eq; cases eq)
  | receive d m => exact non_send_probe_budget kind h e ok move (by intro e' m' eq; cases eq)

def probeSpent (kind : ProbeKind) (h : Nat) (e : Edge)
    (r : Path (Config Node Edge) (Act Node Edge)) : Nat → Nat
  | 0 => 0
  | k+1 => probeSpent kind h e r k +
      match r.events.get? k with
      | none => 0
      | some (a,_) => probeSend kind h e a

theorem actual_probe_budget (run : r.IsExecution (network G root))
    (kind : ProbeKind) (h : Nat) (e : Edge) (k : Nat) :
    probeCount kind h e (node (r.stateAt k) (G.source e)) + probeSpent kind h e r k ≤
      probeCredit h (node (r.stateAt k) (G.source e)) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    simp [init,start,probeCount,probeSpent]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      simpa [same,probeSpent,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      simp only [probeSpent,hit]
      by_cases actorIsSource : actor G a = G.source e
      · have localMove := actor_step move
        rw [actorIsSource] at localMove
        have step := local_probe_budget kind h e (actual_clock_ok run k (G.source e)) localMove
        omega
      · have notSpent : probeSend kind h e a = 0 := by
          cases a <;> simp [probeSend]
          case send d m =>
            intro same
            exact (actorIsSource (congrArg G.source same)).elim
        rw [other_endpoint move actorIsSource,notSpent,Nat.add_zero]
        exact ih

omit [DecidableEq Node] in
private theorem probe_spent_mono (kind : ProbeKind) (h : Nat) (e : Edge) :
    Monotone (probeSpent kind h e r) := by
  intro a b later
  induction later with
  | refl => rfl
  | @step k _ ih =>
    exact ih.trans (Nat.le_add_right _ _)

theorem probe_send_unique (run : r.IsExecution (network G root))
    (kind : ProbeKind) {h : Nat} {e : Edge} {j k : Nat} {s t : Config Node Edge}
    (first : r.events.get? j = some (.send e (probe kind h),s))
    (second : r.events.get? k = some (.send e (probe kind h),t)) : j = k := by
  have increment {i : Nat} {u : Config Node Edge}
      (hit : r.events.get? i = some (.send e (probe kind h),u)) :
      probeSpent kind h e r (i+1) = probeSpent kind h e r i + 1 := by
    simp [probeSpent,hit,probeSend]
  have bound (i : Nat) : probeSpent kind h e r i ≤ 1 := by
    have budget := actual_probe_budget run kind h e i
    unfold probeCredit at budget
    split at budget <;> omega
  rcases lt_trichotomy j k with small | same | large
  · have growth : probeSpent kind h e r (j+1) ≤ probeSpent kind h e r k :=
      probe_spent_mono kind h e small
    have final := bound (k+1)
    rw [increment first] at growth
    rw [increment second] at final
    omega
  · exact same
  · have growth : probeSpent kind h e r (k+1) ≤ probeSpent kind h e r j :=
      probe_spent_mono kind h e large
    have final := bound (j+1)
    rw [increment second] at growth
    rw [increment first] at final
    omega

/-- The physical link also delivers a tagged probe at most once. A
matching FIFO send has the delivery's rank, and actual delivery ranks are
strictly increasing across different positions. -/
theorem probe_receive_unique (run : r.IsExecution (network G root))
    (kind : ProbeKind) {h : Nat} {e : Edge} {j k : Nat} {s t : Config Node Edge}
    (first : r.events.get? j = some (.receive e (probe kind h),s))
    (second : r.events.get? k = some (.receive e (probe kind h),t)) : j = k := by
  let fifo : Automaton (List Frame) (Act Node Edge) := PointToPoint.fifo e
  let coord (s : Config Node Edge) : List Frame := s (.inr e)
  have exec : (r.project fifo coord).IsExecution fifo :=
    family_execution_projection (PointToPoint.compatible (endpoints G root)) r run (.inr e)
  have rank (a b : Nat) (prior : a < b) {u : Config Node Edge}
      (hit : r.events.get? a = some (.receive e (probe kind h),u)) :
      (PointToPoint.linkReceived r e a).length < (PointToPoint.linkReceived r e b).length :=
    LabeledFIFO.projected_receive_rank_strict (decode := PointToPoint.port e) (coord := coord)
      exec (m := probe kind h) prior hit (by simp [PointToPoint.port])
  obtain ⟨a,_,u,firstSend,rankA⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run first
  obtain ⟨b,_,v,secondSend,rankB⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run second
  have same := probe_send_unique run kind firstSend secondSend
  rw [same,rankB] at rankA
  rcases lt_trichotomy j k with small | eq | large
  · exact (Nat.ne_of_lt (rank j k small first) rankA.symm).elim
  · exact eq
  · exact (Nat.ne_of_lt (rank k j large second) rankA).elim

end DistributedAlgorithms.LayeredBFS

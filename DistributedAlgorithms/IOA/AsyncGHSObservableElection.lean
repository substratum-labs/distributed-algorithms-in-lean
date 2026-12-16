import DistributedAlgorithms.IOA.AsyncGHSNoQuietFrontierGlobal

/-! A read-only election extension of GHS. The operation that first halts a
process also supplies its candidate from the process's own parent port. A
separate election channel on each directed port carries at most one UID. -/
namespace DistributedAlgorithms.GHS.Protocol.ObservableElection

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Each dedicated channel has room for its one possible transmission. -/
inductive Wire where
  | unused
  | pending (value : Nat)
  | used
  deriving DecidableEq

inductive Event (Node Port : Type) where
  | advance
  | send (port : Port)
  | deliver (port : Port)
  | announce (node : Node)
  deriving DecidableEq

structure Config (Node Port : Type) where
  boundary : Nat
  known : Node → Option Nat
  wire : Port → Wire
  announced : Node → Bool

def initial : Config Node Port :=
  ⟨0, fun _ => none, fun _ => .unused, fun _ => false⟩

/-- A process reads only its own GHS phase, its old parent port and the IDs
of itself and that port's neighbor. -/
def nomination (own : Nat) (peer : Port → Option Nat) (before after : State Port) : Option Nat :=
  if before.phase ≠ .halted ∧ after.phase = .halted then
    before.parent.elim (some own) fun p => (peer p).map (max own)
  else none

variable (W : WeightedLinks Node Port) (uid : Node → Nat)
variable (r : Path (Protocol.Config Node Port) (Protocol.Action Node Port))

/-- The transport extension attaches the sender's own UID to each GHS
Report packet. Its packet kind and FIFO position are unchanged. -/
def reportHeader (p : Port) : Packet → Option Nat
  | .report _ => some (uid (W.source p))
  | _ => none

/-- Local receipt registers for the Report headers. A receive writes only
the receiving process and its local reverse port. Erasing the header gives
the underlying GHS receive event. -/
def reportPeer : Nat → Node → Port → Option Nat
  | 0 => fun _ _ => none
  | n + 1 => fun i p =>
      match r.events.get? n with
      | some (.receive e (.report w), _) =>
          if W.target e = i ∧ W.reverse e = p then reportHeader W uid e (.report w)
          else reportPeer n i p
      | _ => reportPeer n i p

def localNomination (n : Nat) (i : Node) : Option Nat :=
  nomination (uid i) (reportPeer W uid r n i)
    (r.stateAt n (.inl i)) (r.stateAt (n + 1) (.inl i))

variable {W uid r} in
/-- A Report's delivered UID is the header on its matching, actual FIFO send. -/
theorem report_header_has_send (run : r.IsExecution (network W.toLinks))
    {n p w t} (received : r.events.get? n = some (.receive p (.report w), t)) :
    ∃ k < n, ∃ u, r.events.get? k = some (.send p (.report w), u) ∧
      WireOccurrenceMatch r p k n ∧ reportHeader W uid p (.report w) = some (uid (W.source p)) := by
  obtain ⟨k, earlier, u, sent, matching⟩ := receive_has_wire_occurrence run received
  exact ⟨k, earlier, u, sent, matching, rfl⟩

variable {W uid r} in
private theorem report_peer_correct {n i p v} (known : reportPeer W uid r n i p = some v) :
    v = uid (W.target p) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
      unfold reportPeer at known
      split at known
      · rename_i edge w _ _
        split at known
        · rename_i matching
          obtain ⟨_, same⟩ := matching
          subst p
          simpa [reportHeader, W.target_reverse] using (Option.some.inj known).symm
        · exact ih known
      · exact ih known

variable {W uid r} in
private theorem report_peer_after_receive {n m e w t}
    (received : r.events.get? n = some (.receive e (.report w), t))
    (later : n + 1 ≤ m) :
    reportPeer W uid r m (W.target e) (W.reverse e) = some (uid (W.source e)) := by
  induction later with
  | refl => simp [reportPeer, received, reportHeader]
  | @step m _ earlier =>
      unfold reportPeer
      split
      · rename_i edge best _ _
        split
        · rename_i matching
          have same := congrArg W.target matching.2
          rw [W.target_reverse, W.target_reverse] at same
          simp [reportHeader, same]
        · exact earlier
      · exact earlier

/-- An advance consumes one boundary on the actual GHS path. Each process
updates its own election register from its local part of that boundary.
Election sends, deliveries and external announcements leave GHS untouched. -/
def step (s : Config Node Port) : Event Node Port → Option (Config Node Port)
  | .advance => some {s with
      boundary := s.boundary + 1
      known := fun i => (s.known i).or (localNomination W uid r s.boundary i)}
  | .send p =>
      match s.known (W.source p), s.wire p with
      | some value, .unused =>
          some {s with wire := Function.update s.wire p (.pending value)}
      | _, _ => none
  | .deliver p =>
      match s.wire p with
      | .pending value =>
          let i := W.target p
          some {s with
            wire := Function.update s.wire p .used
            known := Function.update s.known i ((s.known i).or (some value))}
      | _ => none
  | .announce i =>
      if s.known i = some (uid i) ∧ s.announced i = false then
        some {s with announced := Function.update s.announced i true}
      else none

/-- A joint schedule interleaves a fixed legal GHS path with the additional
local and channel events. After a finite GHS path ends, advance just consumes
its repeated terminal state. Fairness is weak fairness for each action task. -/
structure Run where
  state : Nat → Config Node Port
  event : Nat → Event Node Port
  start : state 0 = initial
  legal : ∀ n, step W uid r (state n) (event n) = some (state (n + 1))
  fair : ∀ a, UnboundedlyOften (fun n => event n = a) ∨
    UnboundedlyOften (fun n => step W uid r (state n) a = none)

variable {W uid r}

theorem Run.eventually_occurs (q : Run W uid r) (a : Event Node Port) (n : Nat)
    (enabled : ∀ k ≥ n, step W uid r (q.state k) a ≠ none) :
    ∃ k ≥ n, q.event k = a := by
  rcases q.fair a with occurs | disabled
  · exact occurs n
  · obtain ⟨k, later, off⟩ := disabled n
    exact (enabled k later off).elim

theorem Run.boundary_step (q : Run W uid r) (n : Nat) :
    (q.state (n + 1)).boundary =
      (q.state n).boundary + if q.event n = .advance then 1 else 0 := by
  have transition := q.legal n
  cases event : q.event n <;> rw [event, step] at transition
  · rw [← Option.some.inj transition]
    simp
  · split at transition <;> first | rw [← Option.some.inj transition] | contradiction
    simp
  · split at transition <;> first | rw [← Option.some.inj transition] | contradiction
    simp
  · split at transition <;> first | rw [← Option.some.inj transition] | contradiction
    simp

theorem Run.boundary_mono (q : Run W uid r) : Monotone fun n => (q.state n).boundary :=
  monotone_nat_of_le_succ fun n => by rw [q.boundary_step]; omega

private theorem Run.next_advance (q : Run W uid r) (n : Nat) :
    ∃ k ≥ n, q.event k = .advance ∧ (q.state k).boundary = (q.state n).boundary := by
  classical
  have later := q.eventually_occurs .advance n (by simp [step])
  let first := Nat.find later
  have found : n ≤ first ∧ q.event first = .advance := Nat.find_spec later
  have constant : ∀ k, n ≤ k → k ≤ first → (q.state k).boundary = (q.state n).boundary := by
    intro k fromStart through
    induction fromStart with
    | refl => rfl
    | @step k prior ih =>
        have noAdvance : q.event k ≠ .advance := fun event =>
          Nat.find_min later (show k < first by omega) ⟨prior, event⟩
        rw [q.boundary_step, ite_eq_right noAdvance, Nat.add_zero]
        exact ih (by omega)
  exact ⟨first, found.1, found.2, constant first found.1 le_rfl⟩

theorem Run.reaches_boundary (q : Run W uid r) (b : Nat) : ∃ n, (q.state n).boundary = b := by
  induction b with
  | zero => exact ⟨0, by rw [q.start]; rfl⟩
  | succ b ih =>
      obtain ⟨n, atB⟩ := ih
      obtain ⟨k, _, advances, boundary⟩ := q.next_advance n
      exact ⟨k + 1, by rw [q.boundary_step, advances, ite_eq_left rfl, boundary, atB]⟩

theorem Run.known_step (q : Run W uid r) {n i value}
    (old : (q.state n).known i = some value) :
    (q.state (n + 1)).known i = some value := by
  have transition := q.legal n
  cases event : q.event n <;> rw [event, step] at transition
  · rw [← Option.some.inj transition]
    simp [old]
  · split at transition <;> first | rw [← Option.some.inj transition] | contradiction
    exact old
  · rename_i p
    split at transition <;> first | rw [← Option.some.inj transition] | contradiction
    by_cases same : W.target p = i
    · simp [same, old]
    · simp [Function.update_of_ne (Ne.symm same), old]
  · split at transition <;> first | rw [← Option.some.inj transition] | contradiction
    exact old

theorem Run.known_persists (q : Run W uid r) {n m i value} (before : n ≤ m)
    (old : (q.state n).known i = some value) : (q.state m).known i = some value := by
  induction before with
  | refl => exact old
  | step _ ih => exact q.known_step ih

theorem Run.nomination_learns (q : Run W uid r) {n i v}
    (hit : localNomination W uid r n i = some v) :
    ∃ k, (q.state k).known i = some v ∨ ∃ old, (q.state k).known i = some old := by
  obtain ⟨k, atN⟩ := q.reaches_boundary n
  obtain ⟨first, _, event, atFirst⟩ := q.next_advance k
  have transition := q.legal first
  rw [event, step] at transition
  refine ⟨first + 1, ?_⟩
  rw [← Option.some.inj transition]
  cases old : (q.state first).known i with
  | none => exact Or.inl (by simp [old, atFirst, atN, hit])
  | some value => exact Or.inr ⟨value, by simp [old]⟩

def Consistent {W : WeightedLinks Node Port} (winner : Nat) (s : Config Node Port) : Prop :=
  (∀ i, ∀ v, s.known i = some v → v = winner) ∧
  (∀ p, ∀ v, s.wire p = .pending v → v = winner) ∧
  (∀ p, s.wire p = .used → s.known (W.target p) = some winner)

theorem Run.consistent (q : Run W uid r) {winner}
    (valid : ∀ n i v, localNomination W uid r n i = some v → v = winner)
    (n : Nat) : Consistent (W := W) winner (q.state n) := by
  induction n with
  | zero => rw [q.start]; simp [Consistent, initial]
  | succ n ih =>
    have transition := q.legal n
    cases event : q.event n <;> rw [event, step] at transition
    · rw [← Option.some.inj transition]
      refine ⟨?_, ih.2.1, ?_⟩
      · intro i v value
        cases old : (q.state n).known i with
        | none => exact valid _ i v (by simpa [old] using value)
        | some u => exact ih.1 i v (by simpa [old] using value)
      · intro p used
        simp [ih.2.2 p used]
    · rename_i p
      split at transition
      · rename_i v known unused
        rw [← Option.some.inj transition]
        refine ⟨ih.1, ?_, ?_⟩
        · intro q w wire
          by_cases same : q = p
          · subst q
            have eq : v = w := by simpa using wire
            exact eq.symm.trans (ih.1 _ _ known)
          · exact ih.2.1 q w (by simpa [Function.update_of_ne same] using wire)
        · intro q used
          by_cases same : q = p
          · subst q; simp at used
          · exact ih.2.2 q (by simpa [Function.update_of_ne same] using used)
      · contradiction
    · rename_i p
      split at transition
      · rename_i v pending
        have winning := ih.2.1 p v pending
        subst v
        rw [← Option.some.inj transition]
        refine ⟨?_, ?_, ?_⟩
        · intro i v value
          by_cases same : i = W.target p
          · subst i
            cases old : (q.state n).known (W.target p) with
            | none => simpa [old] using value.symm
            | some u => exact (by simpa [old] using value.symm : v = u).trans (ih.1 _ _ old)
          · exact ih.1 _ _ (by simpa [Function.update_of_ne same] using value)
        · intro q v wire
          by_cases same : q = p
          · subst q; simp at wire
          · exact ih.2.1 q v (by simpa [Function.update_of_ne same] using wire)
        · intro q used
          by_cases same : q = p
          · subst q
            cases old : (q.state n).known (W.target p) with
            | none => simp
            | some u => simp [ih.1 _ _ old]
          · have old := ih.2.2 q (by simpa [Function.update_of_ne same] using used)
            by_cases target : W.target q = W.target p
            · simp [← target, old]
            · simp [Function.update_of_ne target, old]
      · contradiction
    · split at transition <;> first | rw [← Option.some.inj transition] | contradiction
      exact ih

theorem Run.wire_step (q : Run W uid r) (n : Nat) (p : Port) :
    (q.state (n + 1)).wire p =
      match q.event n with
      | .send e => if e = p then .pending (((q.state n).known (W.source p)).getD 0)
          else (q.state n).wire p
      | .deliver e => if e = p then .used else (q.state n).wire p
      | _ => (q.state n).wire p := by
  have transition := q.legal n
  cases event : q.event n <;> rw [event, step] at transition
  · rw [← Option.some.inj transition]
  · rename_i e
    split at transition
    · rename_i v known unused
      rw [← Option.some.inj transition]
      by_cases same : e = p
      · subst e; simp [known]
      · simp [same, Function.update_of_ne (Ne.symm same)]
    · contradiction
  · rename_i e
    split at transition
    · rw [← Option.some.inj transition]
      by_cases same : e = p
      · subst e; simp
      · simp [same, Function.update_of_ne (Ne.symm same)]
    · contradiction
  · split at transition <;> first | rw [← Option.some.inj transition] | contradiction

theorem Run.send_requires_unused (q : Run W uid r) {n p}
    (sent : q.event n = .send p) : (q.state n).wire p = .unused := by
  have transition := q.legal n
  rw [sent, step] at transition
  split at transition
  · assumption
  · contradiction

theorem Run.wire_ne_unused_persists (q : Run W uid r) {n m p} (ordered : n ≤ m)
    (used : (q.state n).wire p ≠ .unused) : (q.state m).wire p ≠ .unused := by
  induction ordered with
  | refl => exact used
  | @step k _ ih =>
      rw [q.wire_step]
      cases e : q.event k <;> simp [ih]
      all_goals split <;> simp [ih]

theorem Run.sends_at_most_once_per_port (q : Run W uid r) {m n p}
    (sent : q.event m = .send p) (again : q.event n = .send p) : m = n := by
  suffices noLater : ∀ {a b}, a < b → q.event a = .send p → q.event b ≠ .send p by
    rcases lt_trichotomy m n with before | eq | after
    · exact (noLater before sent again).elim
    · exact eq
    · exact (noLater after again sent).elim
  intro a b earlier first second
  have used : (q.state (a + 1)).wire p ≠ .unused := by
    simp [q.wire_step, first]

  exact (q.wire_ne_unused_persists earlier used) (q.send_requires_unused second)

theorem Run.neighbor_learns (q : Run W uid r) {winner}
    (valid : ∀ n i v, localNomination W uid r n i = some v → v = winner)
    {p n} (source : (q.state n).known (W.source p) = some winner) :
    ∃ k, (q.state k).known (W.target p) = some winner := by
  by_contra! never
  have notUsed (k : Nat) : (q.state k).wire p ≠ .used :=
    fun used => never k ((q.consistent valid k).2.2 p used)
  have notDelivered (k : Nat) : q.event k ≠ .deliver p := by
    intro delivered
    exact notUsed (k + 1) (by simp [q.wire_step, delivered])
  have pendingPersists {k m v} (before : k ≤ m)
      (pending : (q.state k).wire p = .pending v) : (q.state m).wire p = .pending v := by
    induction before with
    | refl => exact pending
    | @step h _ ih =>
      have notSent : q.event h ≠ .send p := fun sent => by
        have unused := q.send_requires_unused sent
        rw [ih] at unused
        cases unused
      rw [q.wire_step]
      cases e : q.event h with
      | advance | announce => exact ih
      | send port =>
          have different : port ≠ p := fun eq => notSent (eq ▸ e)
          simp [different, ih]
      | deliver port =>
          have different : port ≠ p := fun eq => notDelivered h (eq ▸ e)
          simp [different, ih]
  have neverPending (k : Nat) (v : Nat) : (q.state k).wire p ≠ .pending v := by
    intro pending
    obtain ⟨m, _, delivered⟩ := q.eventually_occurs (.deliver p) k (fun h later => by
      simp [step, pendingPersists later pending])
    exact notDelivered m delivered
  have alwaysUnused (k : Nat) : (q.state k).wire p = .unused := by
    cases current : (q.state k).wire p with
    | unused => rfl
    | used => exact (notUsed k current).elim
    | pending v => exact (neverPending k v current).elim
  obtain ⟨k, later, sent⟩ := q.eventually_occurs (.send p) n (fun h after => by
    simp [step, q.known_persists after source, alwaysUnused h])
  have next := q.wire_step k p
  simp [sent, q.known_persists later source] at next
  exact neverPending (k + 1) winner next

theorem Run.all_learn (q : Run W uid r) {winner}
    (valid : ∀ n i v, localNomination W uid r n i = some v → v = winner)
    (connected : W.graph.Connected)
    {i n} (seed : (q.state n).known i = some winner) :
    ∀ x, ∃ k, (q.state k).known x = some winner := by
  intro x
  obtain ⟨walk⟩ := connected i x
  have propagate {a b} (path : W.graph.Walk a b) :
      (∃ k, (q.state k).known a = some winner) → ∃ k, (q.state k).known b = some winner := by
    induction path with
    | nil => exact id
    | cons adjacent _ next =>
        rintro ⟨k, known⟩
        obtain ⟨port, source, target⟩ := (W.adjacent_iff _ _).mp adjacent
        exact next (target ▸ q.neighbor_learns valid (source.symm ▸ known))
  exact propagate walk ⟨n, seed⟩

omit [DecidableEq Node] [DecidableEq Port] in
private theorem incident_nonempty [Nontrivial Node] (connected : W.graph.Connected)
    (i : Node) : W.incident i ≠ [] := by
  obtain ⟨j, different⟩ := exists_ne i
  obtain ⟨path⟩ := connected i j
  intro noPorts
  cases path with
  | nil => exact different rfl
  | cons adjacent _ =>
      obtain ⟨port, source, _⟩ := (W.adjacent_iff _ _).mp adjacent
      have member := (W.incident_exact i port).mpr source
      simp [noPorts] at member

omit [DecidableEq Node] [DecidableEq Port] in
private theorem core_uid_eq_neighbor_max
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {p core : Port} (name : W.weight core = W.weight p) :
    uid (coreLeader W uid core) = max (uid (W.source p)) (uid (W.target p)) := by
  have edge (port : Port) : s(W.source port, W.target port) ∈ W.graph.edgeSet :=
    (W.adjacent_iff _ _).mpr ⟨port, rfl, rfl⟩
  have same := distinct (edge core) (edge p)
    ((W.correct_weight core).symm.trans (name.trans (W.correct_weight p)))
  have coreMax : uid (coreLeader W uid core) = max (uid (W.source core)) (uid (W.target core)) := by
    unfold coreLeader
    split
    · rename_i h; rw [max_eq_right h.le]
    · rename_i h; rw [max_eq_left (Nat.le_of_not_gt h)]
  rw [coreMax]
  rcases Sym2.eq_iff.mp same with ⟨source, target⟩ | ⟨source, target⟩
  · rw [source, target]
  · rw [source, target, max_comm]

private theorem completed_graph_stays_mst [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a b} (before : a ≤ b) (spans : (CompletedJoinGraph W r a).Preconnected) :
    CompletedJoinGraph W r b = T :=
  completed_join_graph_eq_mst_of_spanning run minimum
    (branch_graph_le_mst_global run minimum distinct onePort b)
    (fun x y => (spans x y).mono (completed_join_graph_mono W before))

private theorem core_persists_after_spanning [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a b i core birth} (before : a ≤ b) (spans : (CompletedJoinGraph W r a).Preconnected)
    (old : LogicalParticipationCore W r a i core birth) :
    LogicalParticipationCore W r b i core birth := by
  induction before with
  | refl => exact old
  | @step k earlier ih =>
      apply ih.persist_of_rank_eq (Nat.le_succ k)
      have atK := completed_graph_stays_mst run minimum distinct onePort earlier spans
      have atNext := completed_graph_stays_mst run minimum distinct onePort
        (Nat.le_trans earlier (Nat.le_succ k)) spans
      exact congrFun (completedLevels_at_unchanged_graph W (atNext.trans atK.symm)) i

theorem nomination_matches_spanning_core [Fintype Node] [Nontrivial Node]
    (run : r.IsExecution (network W.toLinks))
    (connected : W.graph.Connected)
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {k n i v core birth}
    (spans : (CompletedJoinGraph W r k).Preconnected)
    (chosen : LogicalParticipationCore W r k i core birth)
    (hit : localNomination W uid r n i = some v) : v = uid (coreLeader W uid core) := by
  unfold localNomination nomination at hit
  split at hit
  · rename_i halt
    obtain ⟨trace⟩ := physical_halt_has_report_parent_epochs run
      (incident_nonempty connected i) halt.1 halt.2
    obtain ⟨⟨other, origin, atN, named⟩, spanN⟩ :=
      trace.spanning_and_core_global run connected minimum distinct onePort
    let b := max k n
    have known := core_persists_after_spanning run minimum distinct onePort
      (show k ≤ b from le_max_left ..) spans chosen
    have observed := core_persists_after_spanning run minimum distinct onePort
      (show n ≤ b from le_max_right ..) spanN atN
    have forest := minimum.1.2.isAcyclic.anti
      (branch_graph_le_mst_global run minimum distinct onePort b)
    obtain ⟨_, same⟩ := observed.unique run forest known
    subst other
    rw [trace.parentAtHalt] at hit
    change (reportPeer W uid r n i trace.parent).map (max (uid i)) = some v at hit
    obtain ⟨peer, present, value⟩ := Option.map_eq_some_iff.mp hit
    rw [report_peer_correct present] at value
    rw [core_uid_eq_neighbor_max (uid := uid) distinct named, trace.owner]
    exact value.symm
  · contradiction

theorem singleton_nomination [Subsingleton Node] (n : Nat) (i : Node) :
    localNomination W uid r n i = if
      (r.stateAt n (.inl i)).phase ≠ .halted ∧
      (r.stateAt (n + 1) (.inl i)).phase = .halted then some (uid i) else none := by
  unfold localNomination nomination
  split
  · cases p : (r.stateAt n (.inl i)).parent with
    | none => rfl
    | some port =>
        have loop := (W.adjacent_iff _ _).mpr ⟨port, rfl, rfl⟩
        exact (loop.ne (Subsingleton.elim ..)).elim
  · rfl

private theorem singleton_asleep_or_halted [Subsingleton Node]
    (run : r.IsExecution (network W.toLinks)) (i : Node) (k : Nat) :
    (r.stateAt k (.inl i)).phase = .asleep ∨ (r.stateAt k (.inl i)).phase = .halted := by
  have noPort (p : Port) : False :=
    ((W.adjacent_iff _ _).mpr ⟨p, rfl, rfl⟩).ne (Subsingleton.elim ..)
  have noIncident : W.incident i = [] := by
    cases incident : W.incident i with
    | nil => rfl
    | cons p ps => exact (noPort p).elim
  induction k with
  | zero => exact Or.inl (by change (r.start (.inl i)).phase = .asleep; rw [run.1 (.inl i)]; rfl)
  | succ k ih =>
      cases occurred : r.events.get? k with
      | none => simpa only [Path.stateAt, occurred] using ih
      | some ev =>
          obtain ⟨action, next⟩ := ev
          have part := (run.2 k action next occurred).2 (.inl i)
          have post : r.stateAt (k + 1) = next := by simp only [Path.stateAt, occurred]
          rw [post]
          unfold Participates at part
          split at part
          · rwa [part]
          · cases action with
            | send p _ | receive p _ => exact (noPort p).elim
            | respond _ o => exact o.elim
            | stop _ => obtain ⟨_, eq⟩ := part; simpa [eq] using ih
            | internal _ _ =>
                have emptyInbox : (r.stateAt k (.inl i)).inbox = [] := by
                  cases inbox : (r.stateAt k (.inl i)).inbox with
                  | nil => rfl
                  | cons msg _ => exact (noPort msg.1).elim
                exact (part.2.2.2.1 emptyInbox).elim
            | invoke _ _ =>
                obtain ⟨_, eq⟩ := part
                rw [eq]
                by_cases stopped : (r.stateAt k (.inl i)).stopped = true
                · simpa [wakeInput, stopped] using ih
                · rcases ih with asleep | halted
                  · exact Or.inr (by simp [wakeInput, stopped, wake, asleep, noIncident, least])
                  · exact Or.inr (by simp [wakeInput, stopped, wake, halted])

theorem Run.announce_requires (q : Run W uid r) {n i} (event : q.event n = .announce i) :
    (q.state n).known i = some (uid i) ∧ (q.state n).announced i = false := by
  have transition := q.legal n
  rw [event, step] at transition
  split at transition
  · assumption
  · contradiction

theorem Run.announced_step (q : Run W uid r) (n : Nat) (i : Node) :
    (q.state (n + 1)).announced i =
      if q.event n = .announce i then true else (q.state n).announced i := by
  have transition := q.legal n
  cases event : q.event n <;> rw [event, step] at transition
  · rw [← Option.some.inj transition]; simp
  · split at transition <;> first | (rw [← Option.some.inj transition]; simp) | contradiction
  · split at transition <;> first | (rw [← Option.some.inj transition]; simp) | contradiction
  · rename_i other
    split at transition
    · rw [← Option.some.inj transition]
      by_cases same : other = i
      · subst other; simp
      · simp [same, Function.update_of_ne (Ne.symm same)]
    · contradiction

theorem Run.announcement_unique_for_node (q : Run W uid r) {m n i}
    (first : q.event m = .announce i) (second : q.event n = .announce i) : m = n := by
  have forbidLater : ∀ {a b}, a < b → q.event a = .announce i → q.event b ≠ .announce i := by
    intro a b before event repeated
    have marked : (q.state (a + 1)).announced i = true := by
      rw [q.announced_step, event, ite_eq_left rfl]
    have remains : ∀ k ≥ a + 1, (q.state k).announced i = true := by
      intro k later
      induction later with
      | refl => exact marked
      | @step k _ ih => rw [q.announced_step, ih]; simp
    have impossible := (q.announce_requires repeated).2
    rw [remains b before] at impossible
    contradiction
  rcases lt_trichotomy m n with before | same | after
  · exact (forbidLater before first second).elim
  · exact same
  · exact (forbidLater after second first).elim

theorem Run.winner_announces (q : Run W uid r) {i n}
    (known : (q.state n).known i = some (uid i)) : ∃ k, q.event k = .announce i := by
  by_contra! never
  have unannounced (k : Nat) : (q.state k).announced i = false := by
    induction k with
    | zero => rw [q.start]; rfl
    | succ k ih => rw [q.announced_step, ite_eq_right (never k), ih]
  obtain ⟨k, _, event⟩ := q.eventually_occurs (.announce i) n (fun k later => by
    simp [step, q.known_persists later known, unannounced k])
  exact never k event

/-- Every reported UID is the same, each process eventually knows that UID,
and one observable event announces its owner. -/
def Elects (q : Run W uid r) (leader : Node) : Prop :=
  (∀ n i v, (q.state n).known i = some v → v = uid leader) ∧
  (∀ i, ∃ n, (q.state n).known i = some (uid leader)) ∧
  ∃ k, q.event k = .announce leader ∧ ∀ n i, q.event n = .announce i → n = k ∧ i = leader

private theorem Run.elects_of_nomination (q : Run W uid r)
    (injective : Function.Injective uid) (connected : W.graph.Connected) {leader}
    (valid : ∀ n i v, localNomination W uid r n i = some v → v = uid leader)
    {n i} (hit : localNomination W uid r n i = some (uid leader)) : Elects q leader := by
  obtain ⟨k, seed | ⟨value, old⟩⟩ := q.nomination_learns hit
  all_goals
    have learned : (q.state k).known i = some (uid leader) := by
      first | exact seed | exact (q.consistent valid k).1 i value old ▸ old
    have allLearn := q.all_learn valid connected learned
    obtain ⟨ready, knows⟩ := allLearn leader
    obtain ⟨output, announces⟩ := q.winner_announces knows
    refine ⟨fun j => (q.consistent valid j).1, allLearn, output, announces, ?_⟩
    intro j actor event
    have own := (q.announce_requires event).1
    have same := injective ((q.consistent valid j).1 actor _ own)
    subst actor
    exact ⟨q.announcement_unique_for_node event announces, rfl⟩

private theorem first_halt_transition (run : r.IsExecution (network W.toLinks)) {i : Node}
    (eventual : ∃ k, (r.stateAt k (.inl i)).phase = .halted) :
    ∃ n, (r.stateAt n (.inl i)).phase ≠ .halted ∧
      (r.stateAt (n + 1) (.inl i)).phase = .halted := by
  classical
  have initialPhase : (r.stateAt 0 (.inl i)).phase = .asleep := by
    change (r.start (.inl i)).phase = .asleep
    rw [run.1 (.inl i)]
    rfl
  have nonzero : Nat.find eventual ≠ 0 := by
    intro zero
    have halted := Nat.find_spec eventual
    rw [zero, initialPhase] at halted
    cases halted
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have atHalt := Nat.find_spec eventual
  rw [eq] at atHalt
  exact ⟨n, Nat.find_min eventual (by omega), atHalt⟩

/-- Under the original GHS graph, process and fairness assumptions, the
observable extension elects the larger endpoint of the final logical core.
The same run has actually completed the MST. -/
theorem elects_final_core [Fintype Node] [Nontrivial Node] [Finite Port]
    [Countable Node] [Countable Port] (q : Run W uid r)
    (fair : r.IsFairExecution (tasks W.toLinks))
    (connected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (injective : Function.Injective uid) :
    ∃ k core birth, CompletedJoinGraph W r k = T ∧
      (∀ x, LogicalParticipationCore W r k x core birth) ∧
      Elects q (coreLeader W uid core) := by
  obtain ⟨k, mst, finalCore⟩ :=
    fair_execution_reaches_mst_and_core_leader_global fair connected distinct onePort
      live woken minimum uid injective
  have spans : (CompletedJoinGraph W r k).Preconnected :=
    mst.symm ▸ minimum.1.2.connected.preconnected
  obtain ⟨leader, core, birth, _, _, _, allCore, _⟩ :=
    finalCore (Classical.choice (inferInstance : Nonempty Node))
      (completedLevels_pos_of_preconnected spans _)
  have valid n i v :=
    nomination_matches_spanning_core (uid := uid) fair.1 connected minimum distinct onePort spans (allCore i)
      (n := n) (v := v)
  obtain ⟨k, node, halted⟩ :=
    fair_execution_eventually_halts_global fair connected distinct onePort live woken minimum uid injective
  obtain ⟨n, active, halts⟩ := first_halt_transition fair.1 ⟨k, halted⟩
  obtain ⟨trace⟩ := physical_halt_has_report_parent_epochs fair.1
    (incident_nonempty connected node) active halts
  have peer := report_peer_after_receive (W := W) (uid := uid) trace.received trace.beforeHalt
  rw [W.target_reverse, W.reverse_reverse, trace.owner, W.source_reverse] at peer
  have hit : localNomination W uid r n node =
      some (max (uid node) (uid (W.target trace.parent))) := by
    simp [localNomination, nomination, active, halts, trace.parentAtHalt, peer]
  let value := max (uid node) (uid (W.target trace.parent))
  change localNomination W uid r n node = some value at hit
  rw [valid n node value hit] at hit
  exact ⟨_, core, birth, mst, allCore, q.elects_of_nomination injective connected valid hit⟩

/-- The initialized singleton wakes and announces its own UID. No core edge
or election traffic is needed. -/
theorem elects_singleton [Subsingleton Node] (q : Run W uid r)
    (run : r.IsExecution (network W.toLinks))
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    (i : Node) : Elects q i := by
  have valid n x v (hit : localNomination W uid r n x = some v) : v = uid i := by
    have same : x = i := Subsingleton.elim ..
    subst x
    rw [singleton_nomination] at hit
    split at hit
    · exact (Option.some.inj hit).symm
    · contradiction
  obtain ⟨k, awake⟩ := woken i
  have halted := (singleton_asleep_or_halted run i k).resolve_left awake
  obtain ⟨n, active, halts⟩ := first_halt_transition run ⟨k, halted⟩
  have hit : localNomination W uid r n i = some (uid i) := by
    simp [singleton_nomination, active, halts]
  let _ : Nonempty Node := ⟨i⟩
  have connected : W.graph.Connected := ⟨fun x y => by
    rw [Subsingleton.elim y x]⟩
  exact q.elects_of_nomination (fun {_ _} _ => Subsingleton.elim ..) connected valid hit

/-- The physical election traffic through any prefix has at most one send
per directed port, in addition to the original GHS traffic. -/
theorem Run.extra_sends_le [Fintype Port] (q : Run W uid r) (n : Nat) :
    (Finset.univ.filter (fun k : Fin n => ∃ p, q.event k = .send p)).card ≤
      Fintype.card Port := by
  classical
  let sent := Finset.univ.filter (fun k : Fin n => ∃ p, q.event k = .send p)
  let port (k : sent) : Port := ((Finset.mem_filter.mp k.property).2).choose
  have maps (k : sent) : q.event (k : Fin n) = .send (port k) :=
    ((Finset.mem_filter.mp k.property).2).choose_spec
  have injective : Function.Injective port := by
    intro a b same
    apply Subtype.ext
    apply Fin.ext
    exact q.sends_at_most_once_per_port (maps a) (same ▸ maps b)
  have bound := Fintype.card_le_of_injective port injective
  rwa [Fintype.card_coe] at bound

end DistributedAlgorithms.GHS.Protocol.ObservableElection

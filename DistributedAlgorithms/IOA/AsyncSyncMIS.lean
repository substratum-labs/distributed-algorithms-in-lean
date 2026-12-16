import DistributedAlgorithms.SyncLubyMISProgress
import DistributedAlgorithms.IOA.AsyncLocalSyncCorrectness
import DistributedAlgorithms.IOA.FairExtensionSchedule

namespace DistributedAlgorithms.Synchronizers.LocalSync
open DistributedAlgorithms.IOA

private theorem stop_is_input {n : Nat} {I S M : Type} (p : Synchronous.Protocol n I S M)
    (input : Fin n → I) (i : Fin n) : (network p input).role (.stop i) = .input := by
  classical
  let components := PointToPoint.family (endpoints p input)
  change familyRole components (.stop i) = .input
  have shape (c : PointToPoint.Component (Fin n) (SyncEdge p.edge)) :
      (components c).role (.stop i) = if c = .inl i then .input else .absent := by
    change (PointToPoint.family (endpoints p input) c).role (.stop i) = _
    rw [PointToPoint.family_role]
    simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, eq_comm]
  have noOutput : ¬ ∃ c, (components c).role (.stop i) = .output := by
    rintro ⟨c, h⟩
    rw [shape] at h
    split at h <;> cases h
  have noInternal : ¬ ∃ c, (components c).role (.stop i) = .internal := by
    rintro ⟨c, h⟩
    rw [shape] at h
    split at h <;> cases h
  have hasInput : ∃ c, (components c).role (.stop i) = .input := ⟨.inl i, by simp [shape]⟩
  simp [familyRole, noOutput, noInternal, hasInput]

/-- Every initialized LocalSync network has a stop-free fair execution. -/
theorem exists_stop_free_fair {n : Nat} {I S M : Type}
    (p : Synchronous.Protocol n I S M) (input : Fin n → I) :
    ∃ r : Path (Config p.edge S M) (Act p.edge M),
      r.IsFairExecution (tasks p input) ∧ NoStops r := by
  let A := network p input
  obtain ⟨s, init⟩ := A.initialized
  obtain ⟨r, initial, legal, fair, inputs⟩ := FairExtension.exists_suffix
    (tasks p input) (Word.ofList []) s (fun i _ hit => by simp [Word.ofList] at hit)
  refine ⟨r, ⟨⟨initial ▸ init, legal⟩, fair⟩, ?_⟩
  intro k i t stopped
  let label := fun e : Act p.edge M × Config p.edge S M => some e.1
  have action : r.actions.get? (r.events.count label k) = some (.stop i) :=
    Word.filterMap_at_count r.events label (n := k) (by simp [stopped, label])
  let keep := Option.guard (inputRole A)
  have kept : (r.actions.get? (r.events.count label k)).bind keep = some (.stop i) := by
    simp [action, keep, Option.guard, inputRole, A, stop_is_input]
  have hit := Word.filterMap_at_count r.actions keep kept
  change (r.inputs A).get? _ = _ at hit
  rw [inputs] at hit
  simp [Word.ofList] at hit

open scoped NNReal

theorem common_timed_round {n : Nat} {I S M : Type} (p : Synchronous.Protocol n I S M)
    (input : Fin n → I) {r : Path (Config p.edge S M) (Act p.edge M)}
    {bound : (tasks p input).Task → Option Duration} {time : Nat → ℝ≥0}
    {ell wireD : ℝ≥0} (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (clock : r.Admissible (tasks p input) bound time) (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (R : Nat) : ∃ k, time k ≤ time 0 + (R : ℝ≥0) * (2 * ell + wireD) ∧
      ∀ v, R ≤ (node (r.stateAt k) v).round := by
  classical
  choose cuts hround htime using
    (fun v => localSync_parallel_round_time_bound run noStops clock wire sendCap advCap R v)
  let k := Finset.univ.sup cuts
  refine ⟨k, ?_, fun v => (hround v).trans (localSync_round_mono run v (Finset.le_sup (Finset.mem_univ v)))⟩
  by_cases vertices : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ vertices cuts
    simpa only [k, hk] using htime v
  · have empty : (Finset.univ : Finset (Fin n)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp vertices
    simp [k, empty]

end DistributedAlgorithms.Synchronizers.LocalSync

namespace DistributedAlgorithms.Synchronizers.AsyncSyncMIS

open IOA MeasureTheory
open scoped NNReal
open DistributedAlgorithms.Synchronous
open DistributedAlgorithms.Synchronizers

/-! ## `Synchronous.Protocol` Wrapper for `SyncLubyMIS` on Per-Node Private Tapes -/

/-- A node's realized private priority tape (one priority sample per logical round). -/
abbrev PrivateTape (n : Nat) : Type := Nat → SyncLubyMIS.Priority n

/-- Extract node `v`'s private priority tape from a global synchronous `Tape n`. -/
def privateTape {n : Nat} (tape : SyncLubyMIS.Tape n) (v : Fin n) : PrivateTape n :=
  fun t => tape t v

/-- Wrapper state holding the local logical round, the underlying `SyncLubyMIS.LocalState`,
and the node's immutable private priority tape. -/
structure LubySyncState (n : Nat) where
  round : Nat
  localState : SyncLubyMIS.LocalState n
  tape : PrivateTape n

/-- `Synchronous.Protocol` wrapper around `SyncLubyMIS.protocol`: in round `r`, each node
prepares its underlying local state with `st.tape st.round` for `send` and `update`,
then increments `st.round`. -/
def lubySyncProtocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Synchronous.Protocol n (PrivateTape n) (LubySyncState n) (SyncLubyMIS.Message n) where
  edge := edge
  init v stream :=
    { round := 0
      localState := (SyncLubyMIS.protocol edge).init v ()
      tape := stream }
  send v st u :=
    let prep := (SyncLubyMIS.protocol edge).prepare v st.localState (st.tape st.round)
    (SyncLubyMIS.protocol edge).send v prep u
  update v st inbox :=
    let prep := (SyncLubyMIS.protocol edge).prepare v st.localState (st.tape st.round)
    { round := st.round + 1
      localState := (SyncLubyMIS.protocol edge).update v prep inbox
      tape := st.tape }

/-- Exact simulation of `SyncLubyMIS.exec` by `Synchronous.run (lubySyncProtocol edge)`
for any realized priority tape. -/
theorem lubySyncProtocol_run_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : SyncLubyMIS.Tape n) (t : Nat) (v : Fin n) :
    Synchronous.run (lubySyncProtocol edge) (privateTape tape) t v =
      { round := t
        localState := SyncLubyMIS.exec edge tape t v
        tape := privateTape tape v } := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    change (lubySyncProtocol edge).update v
      (Synchronous.run (lubySyncProtocol edge) (privateTape tape) t v)
      (fun u => Synchronous.delivery (lubySyncProtocol edge)
        (Synchronous.run (lubySyncProtocol edge) (privateTape tape) t) u v) = _
    have hdel :
        (fun u => Synchronous.delivery (lubySyncProtocol edge)
          (Synchronous.run (lubySyncProtocol edge) (privateTape tape) t) u v) =
        (fun u => SynchronousIO.delivery (SyncLubyMIS.protocol edge) (tape t)
          (SyncLubyMIS.exec edge tape t) u v) := by
      funext u
      unfold Synchronous.delivery SynchronousIO.delivery SynchronousIO.prepared
      rw [ih u]
      rfl
    rw [ih v, hdel]
    rfl

theorem lubySyncProtocol_run_localState {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : SyncLubyMIS.Tape n) (t : Nat) (v : Fin n) :
    (Synchronous.run (lubySyncProtocol edge) (privateTape tape) t v).localState =
      SyncLubyMIS.exec edge tape t v := by
  rw [lubySyncProtocol_run_eq]

theorem lubySyncProtocol_run_round {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : SyncLubyMIS.Tape n) (t : Nat) (v : Fin n) :
    (Synchronous.run (lubySyncProtocol edge) (privateTape tape) t v).round = t := by
  rw [lubySyncProtocol_run_eq]

/-! ## FIFO `LocalSync` Instantiation & Local Decision Readout -/

abbrev AsyncConfig {n : Nat} (edge : Fin n → Fin n → Bool) :=
  LocalSync.Config edge (LubySyncState n) (SyncLubyMIS.Message n)

abbrev AsyncAct {n : Nat} (edge : Fin n → Fin n → Bool) :=
  LocalSync.Act edge (SyncLubyMIS.Message n)

abbrev AsyncPath {n : Nat} (edge : Fin n → Fin n → Bool) :=
  Path (AsyncConfig edge) (AsyncAct edge)

/-- Actual FIFO `LocalSync` network running `SyncLubyMIS` on per-node realized private tapes. -/
noncomputable abbrev asyncNetwork {n : Nat} (edge : Fin n → Fin n → Bool) (tape : SyncLubyMIS.Tape n) :=
  LocalSync.network (lubySyncProtocol edge) (privateTape tape)

/-- Weak-fairness task partition of the `LocalSync` Luby MIS network. -/
noncomputable abbrev asyncTasks {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : SyncLubyMIS.Tape n) :=
  LocalSync.tasks (lubySyncProtocol edge) (privateTape tape)

/-- Local logical round of node `v` at an async boundary configuration `s`. -/
def localRound {n : Nat} {edge : Fin n → Fin n → Bool}
    (s : AsyncConfig edge) (v : Fin n) : Nat :=
  (LocalSync.node s v).round

/-- Underlying `SyncLubyMIS.LocalState` of node `v` at an async boundary configuration `s`. -/
def localLubyState {n : Nat} {edge : Fin n → Fin n → Bool}
    (s : AsyncConfig edge) (v : Fin n) : SyncLubyMIS.LocalState n :=
  (LocalSync.node s v).state.localState

/-- Local decision readout of node `v` at any async boundary configuration `s`. -/
def asyncDecision {n : Nat} {edge : Fin n → Fin n → Bool}
    (s : AsyncConfig edge) (v : Fin n) : Option Bool :=
  (SyncLubyMIS.protocol edge).observe v (localLubyState s v)

/-- Boolean MIS selection readout at any async boundary configuration `s`. -/
def asyncSelected {n : Nat} {edge : Fin n → Fin n → Bool}
    (s : AsyncConfig edge) (v : Fin n) : Bool :=
  match asyncDecision s v with
  | some true => true
  | _ => false

theorem asyncSelected_eq_true_iff {n : Nat} {edge : Fin n → Fin n → Bool}
    (s : AsyncConfig edge) (v : Fin n) :
    asyncSelected s v = true ↔ asyncDecision s v = some true := by
  unfold asyncSelected
  cases asyncDecision s v with
  | none => simp
  | some b => cases b <;> simp

/-- Finite maximum of all nodes' local logical rounds at an async configuration `s`. -/
def maxLocalRound {n : Nat} {edge : Fin n → Fin n → Bool}
    (s : AsyncConfig edge) : Nat :=
  Finset.univ.sup (fun v : Fin n => localRound s v)

theorem localRound_le_maxLocalRound {n : Nat} {edge : Fin n → Fin n → Bool}
    (s : AsyncConfig edge) (v : Fin n) :
    localRound s v ≤ maxLocalRound s :=
  Finset.le_sup (f := fun w : Fin n => localRound s w) (Finset.mem_univ v)

/-! ## Safety Under Arbitrary Legal Paths and Mismatched Local Rounds -/

theorem localLubyState_eq_exec {n : Nat} {edge : Fin n → Fin n → Bool}
    {tape : SyncLubyMIS.Tape n} {r : AsyncPath edge}
    (run : r.IsExecution (asyncNetwork edge tape)) (k : Nat) (v : Fin n) :
    localLubyState (r.stateAt k) v =
      SyncLubyMIS.exec edge tape (localRound (r.stateAt k) v) v := by
  unfold localLubyState localRound
  have state := LocalSync.localSync_state_eq_synchronous
    (p := lubySyncProtocol edge) (input := privateTape tape) run k v
  exact (congrArg LubySyncState.localState state).trans (lubySyncProtocol_run_localState edge tape _ v)

theorem asyncDecision_eq_sync {n : Nat} {edge : Fin n → Fin n → Bool}
    {tape : SyncLubyMIS.Tape n} {r : AsyncPath edge}
    (run : r.IsExecution (asyncNetwork edge tape)) (k : Nat) (v : Fin n) :
    asyncDecision (r.stateAt k) v =
      SyncLubyMIS.decision edge tape (localRound (r.stateAt k) v) v := by
  unfold asyncDecision
  rw [localLubyState_eq_exec run k v]
  rfl

/-- Decision persistence along any legal async execution path via round monotonicity. -/
theorem asyncDecision_persistent {n : Nat} {edge : Fin n → Fin n → Bool}
    {tape : SyncLubyMIS.Tape n} {r : AsyncPath edge}
    (run : r.IsExecution (asyncNetwork edge tape))
    {k k' : Nat} (hle : k ≤ k') (v : Fin n) (d : Bool)
    (h : asyncDecision (r.stateAt k) v = some d) :
    asyncDecision (r.stateAt k') v = some d := by
  rw [asyncDecision_eq_sync run k v] at h
  rw [asyncDecision_eq_sync run k' v]
  exact SyncLubyMIS.decision_persistent edge tape
    (LocalSync.localSync_round_mono run v hle) v d h

/-- Every observed decision at boundary `k` (despite arbitrary round skew) is reflected at
the single finite maximum logical round `maxLocalRound (r.stateAt k)`. -/
theorem asyncDecision_reflect_at_maxRound {n : Nat} {edge : Fin n → Fin n → Bool}
    {tape : SyncLubyMIS.Tape n} {r : AsyncPath edge}
    (run : r.IsExecution (asyncNetwork edge tape))
    (k : Nat) (v : Fin n) (d : Bool)
    (h : asyncDecision (r.stateAt k) v = some d) :
    SyncLubyMIS.decision edge tape (maxLocalRound (r.stateAt k)) v = some d := by
  rw [asyncDecision_eq_sync run k v] at h
  exact SyncLubyMIS.decision_persistent edge tape
    (localRound_le_maxLocalRound (r.stateAt k) v) v d h

/-- Independence at every boundary `k` of every legal execution (no fairness or `NoStops`). -/
theorem asyncDecision_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape)) (k : Nat) :
    SyncLubyMIS.IsIndependentSet edge (asyncSelected (r.stateAt k)) := by
  intro u v hu hv
  have hu' := asyncDecision_reflect_at_maxRound run k u true
    ((asyncSelected_eq_true_iff _ u).mp hu)
  have hv' := asyncDecision_reflect_at_maxRound run k v true
    ((asyncSelected_eq_true_iff _ v).mp hv)
  exact SyncLubyMIS.decision_independent hG tape (maxLocalRound (r.stateAt k)) u v
    ((SyncLubyMIS.selectedAt_eq_true_iff _ _ _ _).mpr hu')
    ((SyncLubyMIS.selectedAt_eq_true_iff _ _ _ _).mpr hv')

/-- Domination of any rejected node at an arbitrary async boundary `k`: an adjacent vertex `u`
is selected at `maxLocalRound (r.stateAt k)`, and any decision already visible at `u` must be
`true`. -/
theorem asyncDecision_rejected_dominated_at_maxRound {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape))
    (k : Nat) (v : Fin n) (hrej : asyncDecision (r.stateAt k) v = some false) :
    ∃ u : Fin n, edge v u = true ∧
      SyncLubyMIS.decision edge tape (maxLocalRound (r.stateAt k)) u = some true ∧
      (∀ b : Bool, asyncDecision (r.stateAt k) u = some b → b = true) := by
  have hsync := asyncDecision_reflect_at_maxRound run k v false hrej
  obtain ⟨u, huv, hu⟩ :=
    SyncLubyMIS.decision_rejected_dominated hG tape (maxLocalRound (r.stateAt k)) v hsync
  refine ⟨u, huv, hu, fun b hb => ?_⟩
  have hu' := asyncDecision_reflect_at_maxRound run k u b hb
  rw [hu] at hu'
  exact Option.some.inj hu'.symm

theorem asyncDecision_eq_maxRound_of_all_decided {n : Nat} {edge : Fin n → Fin n → Bool}
    {tape : SyncLubyMIS.Tape n} {r : AsyncPath edge}
    (run : r.IsExecution (asyncNetwork edge tape))
    (k : Nat) (hall : ∀ w : Fin n, asyncDecision (r.stateAt k) w ≠ none) (v : Fin n) :
    asyncDecision (r.stateAt k) v =
      SyncLubyMIS.decision edge tape (maxLocalRound (r.stateAt k)) v := by
  cases h : asyncDecision (r.stateAt k) v with
  | none => exact False.elim (hall v h)
  | some d => exact (asyncDecision_reflect_at_maxRound run k v d h).symm

/-- Once every node has decided at boundary `k`, every rejected node has an adjacent
currently-selected node, and the selected set is a maximal independent set. -/
theorem asyncDecision_rejected_dominated_of_all_decided {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape))
    (k : Nat) (hall : ∀ w : Fin n, asyncDecision (r.stateAt k) w ≠ none)
    (v : Fin n) (hrej : asyncDecision (r.stateAt k) v = some false) :
    ∃ u : Fin n, edge v u = true ∧ asyncDecision (r.stateAt k) u = some true := by
  obtain ⟨u, huv, hu, _⟩ := asyncDecision_rejected_dominated_at_maxRound hG run k v hrej
  exact ⟨u, huv, (asyncDecision_eq_maxRound_of_all_decided run k hall u).trans hu⟩

theorem asyncDecision_maximal_independent_of_all_decided {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape))
    (k : Nat) (hall : ∀ w : Fin n, asyncDecision (r.stateAt k) w ≠ none) :
    SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) := by
  have hsel : asyncSelected (r.stateAt k) =
      SyncLubyMIS.selectedAt edge tape (maxLocalRound (r.stateAt k)) := by
    funext v
    unfold asyncSelected SyncLubyMIS.selectedAt
    rw [asyncDecision_eq_maxRound_of_all_decided run k hall v]
    rfl
  rw [hsel]
  apply SyncLubyMIS.decision_maximal_independent hG tape (maxLocalRound (r.stateAt k))
  intro v
  rw [← asyncDecision_eq_maxRound_of_all_decided run k hall v]
  cases h : asyncDecision (r.stateAt k) v with
  | none => exact False.elim (hall v h)
  | some _ => rfl

/-! ## Weakly Fair Common Physical Cut & Almost-Sure Correctness -/

/-- Every weakly fair nonstopping `LocalSync` execution reaches a finite common physical
cut `K` where every node's local logical round is at least `R`. -/
theorem exists_common_cut {n : Nat} {edge : Fin n → Fin n → Bool}
    {tape : SyncLubyMIS.Tape n} {r : AsyncPath edge}
    (fair : r.IsFairExecution (asyncTasks edge tape))
    (noStops : LocalSync.NoStops r) (R : Nat) :
    ∃ K : Nat, ∀ v : Fin n, R ≤ localRound (r.stateAt K) v := by
  have hsim := LocalSync.localSync_simulates_synchronous fair noStops
  let reach : Fin n → Nat := fun v => Classical.choose (hsim.allRoundsReached R v)
  refine ⟨Finset.univ.sup reach, fun v => ?_⟩
  have hreach : localRound (r.stateAt (reach v)) v = R :=
    Classical.choose_spec (hsim.allRoundsReached R v)
  have hle : reach v ≤ Finset.univ.sup reach :=
    Finset.le_sup (f := reach) (Finset.mem_univ v)
  calc R = localRound (r.stateAt (reach v)) v := hreach.symm
    _ ≤ localRound (r.stateAt (Finset.univ.sup reach)) v := hsim.roundMono v hle

private theorem mis_at_round_cut {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape))
    (T k : Nat) (hdec : ∀ v, SyncLubyMIS.decision edge tape T v ≠ none)
    (hRound : ∀ v, T ≤ localRound (r.stateAt k) v) :
    (∀ v, asyncDecision (r.stateAt k) v = SyncLubyMIS.decision edge tape T v) ∧
    (∀ v, asyncDecision (r.stateAt k) v ≠ none) ∧
    SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) := by
  have hEq : ∀ v : Fin n, asyncDecision (r.stateAt k) v = SyncLubyMIS.decision edge tape T v := by
    intro v
    have hle := hRound v
    rw [asyncDecision_eq_sync run k v]
    cases h : SyncLubyMIS.decision edge tape T v with
    | none => exact False.elim (hdec v h)
    | some d => exact SyncLubyMIS.decision_persistent edge tape hle v d h
  have hne : ∀ v : Fin n, asyncDecision (r.stateAt k) v ≠ none := fun v => by
    rw [hEq v]; exact hdec v
  have hmis : SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) := by
    have hsel : asyncSelected (r.stateAt k) = SyncLubyMIS.selectedAt edge tape T := by
      funext v
      unfold asyncSelected SyncLubyMIS.selectedAt
      rw [hEq v]
      rfl
    rw [hsel]
    apply SyncLubyMIS.decision_maximal_independent hG tape T
    intro v
    cases h : SyncLubyMIS.decision edge tape T v with
    | none => exact False.elim (hdec v h)
    | some _ => rfl
  exact ⟨hEq, hne, hmis⟩

/-- Deterministic transfer for any successful tape: for every weakly fair nonstopping
`LocalSync` schedule, there exists a finite common physical cut `K` from which onward all
nodes agree with the synchronous MIS at round `T`. -/
theorem async_mis_of_sync_success {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (fair : r.IsFairExecution (asyncTasks edge tape))
    (noStops : LocalSync.NoStops r) (T : Nat)
    (hdec : ∀ v : Fin n, SyncLubyMIS.decision edge tape T v ≠ none) :
    ∃ K : Nat, ∀ k ≥ K,
      (∀ v : Fin n, asyncDecision (r.stateAt k) v = SyncLubyMIS.decision edge tape T v) ∧
      (∀ v : Fin n, asyncDecision (r.stateAt k) v ≠ none) ∧
      SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) := by
  obtain ⟨K, hK⟩ := exists_common_cut fair noStops T
  refine ⟨K, fun k hk => ?_⟩
  exact mis_at_round_cut hG fair.1 T k hdec fun v =>
    (hK v).trans (LocalSync.localSync_round_mono fair.1 v hk)

/-- Almost-sure correctness with genuine schedule quantification inside `∀ᵐ`:
for almost every priority tape, every weakly fair nonstopping `LocalSync` schedule reaches
a finite common physical cut `K` from which onward decisions agree with a synchronous MIS
(with no physical-time probability claim). -/
theorem almost_sure_async_maximal_independent_set {n : Nat}
    {edge : Fin n → Fin n → Bool} (hG : SyncLubyMIS.UndirectedLoopless edge) :
    ∀ᵐ tape ∂SyncLubyMIS.uniformPriorityTape n,
      ∀ (r : AsyncPath edge),
        r.IsFairExecution (asyncTasks edge tape) →
        LocalSync.NoStops r →
        ∃ K : Nat, ∀ k ≥ K,
          (∀ v : Fin n, asyncDecision (r.stateAt k) v ≠ none) ∧
          SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) ∧
          ∃ m : Nat, ∀ v : Fin n,
            asyncDecision (r.stateAt k) v = SyncLubyMIS.decision edge tape (3 * m) v :=
  (SyncLubyMIS.almost_sure_maximal_independent_set hG).mono fun tape htape => by
    obtain ⟨m, hdec, _⟩ := htape
    intro r fair noStops
    obtain ⟨K, hK⟩ := async_mis_of_sync_success hG fair noStops (3 * m) hdec
    exact ⟨K, fun k hk => ⟨(hK k hk).2.1, (hK k hk).2.2, ⟨m, (hK k hk).1⟩⟩⟩

/-- A successful logical round yields a common elapsed deadline under bounded
local send and advance times and a FIFO wire delivery cap. -/
theorem async_mis_by_round_deadline {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape))
    (noStops : LocalSync.NoStops r)
    {bound : (asyncTasks edge tape).Task → Option Duration} {time : Nat → ℝ≥0}
    {ell wireD : ℝ≥0}
    (clock : r.Admissible (asyncTasks edge tape) bound time)
    (wire : LocalSync.WireDeliveryCap (p := lubySyncProtocol edge) r time wireD)
    (sendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (T : Nat) (hdec : ∀ v, SyncLubyMIS.decision edge tape T v ≠ none) :
    ∃ k, time k ≤ time 0 + (T : ℝ≥0) * (2 * ell + wireD) ∧
      (∀ v, asyncDecision (r.stateAt k) v = SyncLubyMIS.decision edge tape T v) ∧
      (∀ v, asyncDecision (r.stateAt k) v ≠ none) ∧
      SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) := by
  obtain ⟨k, deadline, rounds⟩ :=
    LocalSync.common_timed_round (lubySyncProtocol edge) (privateTape tape)
      run noStops clock wire sendCap advCap T
  exact ⟨k, deadline, mis_at_round_cut hG run T k hdec rounds⟩

end DistributedAlgorithms.Synchronizers.AsyncSyncMIS

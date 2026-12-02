import DistributedAlgorithms.MutualExclusion.DijkstraMachine
import DistributedAlgorithms.MutualExclusion.DijkstraSingleton
import DistributedAlgorithms.MutualExclusion.ReturningUsers

/-! Lynch, Theorem 10.6. The literal automaton solves mutual exclusion with
peers. The vacuous-loop pseudocode solves it also at one process. Chapter 8
paths include finite and infinite fair executions. The timed theorem uses the separate
process deadline hypotheses in DijkstraTiming. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
open IOA
open SharedMemory.LocalReplay (Op)
variable {n : Nat} [NeZero n] {c : Convention} {U : Collection (signature n)}

abbrev ClosedRun (U : Collection (signature n)) := Path (Config U) (MutualExclusion.Label (signature n))

/-- Retain every clock position, including private user steps. -/
def protocolPath (r : ClosedRun U) : Run n where
  start := observe r.start
  events := {
    get? := fun k => (r.events.get? k).map fun (⟨i,op⟩,t) => ((i,eventOf op), observe t)
    noHoles := by
      intro i j lt
      simpa using r.events.noHoles lt }

omit [NeZero n] in
theorem protocol_state (r : ClosedRun U) (k) : (protocolPath r).stateAt k = observe (r.stateAt k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases he : r.events.get? k with
    | none => simpa [Path.stateAt,protocolPath,he] using ih
    | some x => rcases x with ⟨⟨i,op⟩,t⟩; simp [Path.stateAt,protocolPath,he]

theorem protocol_legal {r : ClosedRun U} (run : r.IsExecution (closed (machine c n) U)) :
    Legal c (protocolPath r) := by
  refine ⟨(initial_alignment run.1).1,?_⟩
  intro k a t he
  change (r.events.get? k).map _ = some _ at he
  obtain ⟨⟨⟨i,op⟩,v⟩,hv,eq⟩ := Option.map_eq_some_iff.mp he
  cases eq
  rw [protocol_state]
  exact (simulate_step (prefix_alignment (reachable_at run k)).1 (run.2 _ _ _ hv)).1

theorem ready_from_move {i o : Fin n} {f p e q v} (m : Move c i o f p e q v)
    (own : e.localTask) : ∃ op, locallyReady (machine c n) (i := i) p op := by
  cases m with
  | user | request | release => exact own.elim
  | raise b => exact ⟨.access _ (.set1 : Access i _),b,rfl⟩
  | mine | other => exact ⟨.access _ (.readTurn : Access i _),rfl⟩
  | free j | busy j => exact ⟨.access _ (.cached j : Access i _),rfl⟩
  | claim => exact ⟨.access _ (.writeTurn : Access i _),rfl⟩
  | announce => exact ⟨.access _ (.set2 : Access i _),rfl⟩
  | collision S j fresh | more S j fresh | last S j fresh =>
    exact ⟨.access _ (.scan j : Access i _),S,rfl,fresh⟩
  | reset => exact ⟨.access _ (.reset : Access i _),rfl⟩
  | grant => exact ⟨.port .output .grant,_,rfl,rfl⟩
  | done => exact ⟨.port .output .done,_,rfl,rfl⟩

omit [NeZero n] in
theorem owned_event {i : Fin n} (op : Op (ports (signature n)) i)
    (h : processOp op = true) : (eventOf op).localTask := by
  cases op with
  | internal a => exact nomatch a
  | user a => cases h
  | port d b => cases d with | input => cases h | output => trivial
  | access x a => cases a <;> trivial

/-- One weakly fair locally controlled task per process on the closed path.
This imposes no scheduling condition on the user's requests or private actions. -/
def ProcessFair (c : Convention) (r : ClosedRun U) :=
  ∀ i k, (∀ l ≥ k, MutualExclusion.Enabled (machine c n) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ a t, Owned i a ∧ r.events.get? l = some (a,t)

theorem processFair_of_partition {P : TaskPartition (closed (machine c n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.Fair P) : ProcessFair c r := by
  intro i k on
  obtain ⟨task,member⟩ := classes.process i
  rcases fair task with acts | off
  · obtain ⟨l,le,a,t,he,mem⟩ := acts k
    exact ⟨l,le,a,t,(member a).mp mem,he⟩
  · obtain ⟨l,le,disabled⟩ := off k
    obtain ⟨a,t,belongs,st⟩ := on l le
    exact (disabled ⟨a,t,(member a).mpr belongs,st⟩).elim

theorem protocol_fair {r : ClosedRun U} (fair : ProcessFair c r) : Fair c (protocolPath r) := by
  intro i k on
  obtain ⟨l,le,⟨j,op⟩,t,⟨rfl,own⟩,he⟩ := fair i k (by
    intro l le
    have en := on l le
    rw [protocol_state] at en
    obtain ⟨e,v,own,m,_⟩ := en
    exact (enabled_iff_local (machine c n) U (r.stateAt l) i).2 (ready_from_move m own))
  exact ⟨l,le,eventOf op,owned_event op own,observe t,by simp [protocolPath,he]⟩

omit [NeZero n] in
theorem output_reflect {r : ClosedRun U} {k b} (h : Emits (protocolPath r) k b) :
    MutualExclusion.Emits r k b := by
  obtain ⟨i,t,ht⟩ := h
  change (r.events.get? k).map _ = some _ at ht
  obtain ⟨⟨⟨j,op⟩,v⟩,hv,eq⟩ := Option.map_eq_some_iff.mp ht
  have label := congrArg (fun x : Label n × State n => x.1.2) eq
  change eventOf op = .output b at label
  cases op with
  | port d a => cases d with
    | input => cases label
    | output => cases label; exact ⟨j,v,hv⟩
  | access x a => cases a <;> cases label
  | user _ => cases label
  | internal a => exact nomatch a

theorem region_protocol {r : ClosedRun U} (run : r.IsExecution (closed (machine c n) U)) (k i) :
    At r k i = (Now (protocolPath r) k i).region := by
  simp only [Now,protocol_state]
  exact (prefix_alignment (reachable_at run k)).1 i |>.2

/-- Exclusion on every reachable closed prefix, for either scan convention. -/
theorem reachable_mutex {s : Config U} (reach : Reachable (machine c n) U s) {i j}
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  obtain ⟨inv,ex⟩ := prefix_alignment reach
  have full (a) (h : regionAt U s a = .critical) : ((observe s).pc a).seen = Finset.univ := by
    rw [(inv a).2] at h
    change (s.1.proc a).seen = _
    cases hp : s.1.proc a <;> simp_all [PC.region,PC.seen]
  by_contra ne
  exact ex i j ne (by simp [full i hi]) (by simp [full j hj])

/-- Both ends of each port action, and region preservation for register and
private steps. The Chapter 9 frame fixes every nonacting user's state. -/
theorem reachable_cyclic {s t : Config U} (reach : Reachable (machine c n) U s) {i op}
    (st : (closed (machine c n) U).step s ⟨i,op⟩ t) :
    Cyclic (regionAt U s i) (eventOf op) (regionAt U t i) := by
  have inv := (prefix_alignment reach).1
  obtain ⟨step,post⟩ := simulate_step inv st
  rw [(inv i).2,(post i).2]
  exact cyclic_step step

/-- The two global obligations on the original Chapter 9 clock. Each witness
is an actual output in that execution. No fairness of the users is required. -/
theorem global_progress (ok : ScanOK c n) {r : ClosedRun U}
    (run : r.IsExecution (closed (machine c n) U)) (fair : ProcessFair c r) (k) :
    ((∃ i, At r k i = .trying) → (∀ j, At r k j ≠ .critical) →
      ∃ l ≥ k, MutualExclusion.Emits r l .grant) ∧
    ((∃ i, At r k i = .exit) → ∃ l ≥ k, MutualExclusion.Emits r l .done) := by
  have legal := protocol_legal run
  have scheduled := protocol_fair fair
  constructor
  · rintro ⟨i,hi⟩ clear
    obtain ⟨l,le,out⟩ := entry_progress legal scheduled ok
      ⟨i,(region_protocol run k i).symm.trans hi⟩
      (fun j h => clear j ((region_protocol run k j).trans h))
    exact ⟨l,le,output_reflect out⟩
  · rintro ⟨i,hi⟩
    obtain ⟨l,le,out⟩ := exit_progress legal scheduled ((region_protocol run k i).symm.trans hi)
    exact ⟨l,le,output_reflect ⟨i,out⟩⟩

theorem solves_of_scanOK (ok : ScanOK c n) : Solves (machine c n) where
  mutex _ _ reach _ _ := reachable_mutex reach
  wellFormed _ _ reach _ _ _ st := (reachable_cyclic reach st).1
  quiescent U s reach i inactive := by
    have inv := (prefix_alignment reach).1
    rintro ⟨⟨j,op⟩,t,⟨rfl,own⟩,st⟩
    have m := (simulate_step inv st).1.1
    have rule {o : Fin n} {f p e q v} (m : Move c j o f p e q v) (own : e.localTask) :
        Active p.region := by cases m <;> simp_all [Event.localTask,PC.region,Active]
    exact inactive ((inv j).2 ▸ rule m (owned_event op own))
  entryProgress _ _ classes _ fair k :=
    (global_progress ok fair.1 (processFair_of_partition classes fair.2) k).1
  exitProgress _ _ classes _ fair k :=
    (global_progress ok fair.1 (processFair_of_partition classes fair.2) k).2

/-- Theorem 10.6 for the literal guarded transitions, with a peer. -/
theorem literal_theorem_10_6 (peers : 2 ≤ n) : Solves (machine .literal n) :=
  solves_of_scanOK (.inl peers)

/-- Theorem 10.6 for the vacuous-scan convention, for every nonempty population. -/
theorem vacuous_theorem_10_6 : Solves (machine .vacuous n) :=
  solves_of_scanOK (.inr rfl)

end DistributedAlgorithms.MutualExclusion.Dijkstra

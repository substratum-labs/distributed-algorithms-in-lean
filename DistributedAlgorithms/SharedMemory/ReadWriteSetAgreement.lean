import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import DistributedAlgorithms.SharedMemory.SetAgreement

/-! The trace contract and schedule semantics for Lynch §12.5 read/write set agreement. -/
namespace DistributedAlgorithms.SharedMemory.ReadWriteSetAgreement

open IOA ReadWriteWaitFree
open SetAgreement (TraceDecisionSafety kAgreementMapping)
open StoppingRMWAgreement (AllInit FFailureTermination UserWellFormed)

variable {n k : Nat} {Addr Val Local V : Type} [DecidableEq Addr]

variable [Inhabited V] in
/-- The observable §12.5 task over read/write registers, with `k`
distinct stopping failures allowed by the termination condition. -/
def Solves (P : Program n Addr Val Local V) (hk : 0 < k) : Prop :=
  (∀ w, IsTrace P.stoppingMachine.system w → UserWellFormed w →
    TraceDecisionSafety (kAgreementMapping k hk n V) w) ∧
  (∀ w, IsFairTrace P.stoppingMachine.tasks w → UserWellFormed w →
    FFailureTermination k w)

open StoppingSchedule.Machine (finiteCuts)

/-- Every scheduled decision, including one by an actor that subsequently
stops, belongs to the same allowed decision vector. For termination only,
bound the number of actors that occur finitely often. These input-first
runs suffice for deriving a contradiction to the observable contract. -/
structure ScheduledSolution (P : Program n Addr Val Local V) (hk : 0 < k) : Prop where
  safety : ∀ (u : Fin n → V) (σ : Schedule n),
    ∃ d, (kAgreementMapping k hk n V).allowed u d ∧
      ∀ r v, P.execDecision u σ r = some v → d (σ r) = v
  progress : ∀ (u : Fin n → V) (σ : Schedule n) (stopped : Finset (Fin n)),
    stopped.card ≤ k → (∀ i, i ∉ stopped → Cofinal σ i) →
    ∀ i, Cofinal σ i → ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v

variable [Inhabited V] in
theorem schedule_contract (P : Program n Addr Val Local V) (hk : 0 < k)
    (solution : Solves P hk) : ScheduledSolution P hk := by
  have run (u : Fin n → V) (σ : Schedule n) :
      (∃ d, (kAgreementMapping k hk n V).allowed u d ∧
        ∀ r v, P.execDecision u σ r = some v → d (σ r) = v) ∧
      (∀ stopped : Finset (Fin n), stopped.card ≤ k →
        (∀ i, i ∉ stopped → Cofinal σ i) →
        ∀ i, Cofinal σ i →
          ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v) := by
    let M := P.stoppingMachine
    let cuts := finiteCuts σ
    let w := M.trace u cuts
    have wellFormed : UserWellFormed w := M.trace_wellFormed u cuts
    have allInit : AllInit w := by
      intro i
      obtain ⟨r, hr⟩ := M.trace_has_input u cuts i
      exact ⟨r, u i, hr⟩
    constructor
    · have safety := solution.1 w (M.trace_isTrace u cuts) wellFormed
      obtain ⟨d, hd, decisionAgreement⟩ := safety.2 allInit u (fun h => (M.trace_input_value u cuts h).symm)
      refine ⟨d, hd, ?_⟩
      intro r v hr
      have step : M.output (M.config u σ r) (σ r) = some v := by
        rw [P.stoppingMachine_config]
        exact hr
      obtain ⟨j, hj⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, step⟩
      exact decisionAgreement hj
    · intro stopped bound cofinal i hi
      have count : StoppingRMWAgreement.stoppedCount w ≤ k := by
        refine (Finset.card_le_card ?_).trans bound
        intro j hj
        by_contra hn
        exact M.cofinal_survives u cuts (cofinal j hn)
          (StoppingRMWAgreement.mem_stoppedPorts.mp hj)
      have term := solution.2 w (M.trace_isFairTrace u cuts) wellFormed
      obtain ⟨j, v, hj⟩ := term allInit count i (M.cofinal_survives u cuts hi)
      obtain ⟨r, hr, hv⟩ := (M.trace_decision_iff u cuts).1 ⟨j, hj⟩
      have step : M.output (M.config u σ r) (σ r) = some v := hr.symm ▸ hv
      rw [P.stoppingMachine_config] at step
      exact ⟨r, hr, v, step⟩
  exact ⟨fun u σ => (run u σ).1, fun u σ => (run u σ).2⟩

private theorem runEvents_eq_of_indistinguishable (P : Program n Addr Val Local V)
    (actors : List (Fin n)) {c d : Config n Addr Val Local}
    (heap : c.heap = d.heap) (locals : ∀ i ∈ actors, c.locals i = d.locals i) :
    P.runEvents c actors = P.runEvents d actors := by
  induction actors generalizing c d with
  | nil => rfl
  | cons i rest ih =>
    have sameLocal := locals i (by simp)
    have sameOp : P.stepOp i (c.locals i) = P.stepOp i (d.locals i) := by rw [sameLocal]
    have first : P.stepEvent c i = P.stepEvent d i := by
      unfold Program.stepEvent
      rw [sameOp, heap]
    have restHeap : (P.stepConfig c i).heap = (P.stepConfig d i).heap := by
      unfold Program.stepConfig
      rw [sameOp, heap]
      cases P.stepOp i (d.locals i) <;> rfl
    have restLocals (j : Fin n) (hj : j ∈ rest) :
        (P.stepConfig c i).locals j = (P.stepConfig d i).locals j := by
      have sameOther := locals j (List.mem_cons_of_mem i hj)
      unfold Program.stepConfig
      rw [sameOp, heap]
      cases P.stepOp i (d.locals i) <;> by_cases eq : j = i <;> simp [eq, sameOther]
    change P.stepEvent c i :: P.runEvents (P.stepConfig c i) rest =
      P.stepEvent d i :: P.runEvents (P.stepConfig d i) rest
    rw [first, ih restHeap restLocals]

/-- Changing the input at a port that never takes a step cannot affect any
event of the prefix. In particular, its initialized local state is private. -/
theorem runEvents_eq_of_inputs_eq_on_actors (P : Program n Addr Val Local V)
    (actors : List (Fin n)) {u v : Fin n → V}
    (same : ∀ i ∈ actors, u i = v i) :
    P.runEvents (P.initConfig u) actors = P.runEvents (P.initConfig v) actors := by
  refine runEvents_eq_of_indistinguishable P actors rfl ?_
  intro i hi
  exact congrArg (P.initState i) (same i hi)

/-- A finite prefix realizes decisions contained in a single allowed decision
vector, with no failure-budget restriction on the prefix or its extension. -/
theorem prefix_decisions (P : Program n Addr Val Local V) (hk : 0 < k)
    (solution : ScheduledSolution P hk) (u : Fin n → V) (actors : List (Fin n)) (i₀ : Fin n) :
    ∃ d, (kAgreementMapping k hk n V).allowed u d ∧
      ∀ i v, Event.decide i v ∈ P.runEvents (P.initConfig u) actors → d i = v := by
  let σ := Schedule.prepend actors (Schedule.const i₀)
  obtain ⟨d, hd, decisions⟩ := solution.safety u σ
  refine ⟨d, hd, ?_⟩
  intro i v h
  have takeEq : Schedule.take σ actors.length = actors := Schedule.take_prepend_length _ _
  obtain ⟨r, _, e⟩ := (P.mem_runEvents_take_iff u σ (.decide i v) actors.length).1
    (takeEq.symm ▸ h)
  have actor : i = σ r :=
    (congrArg Event.actor e).trans (P.execEvent_actor u σ r)
  subst i
  exact decisions r v (congrArg Event.decisionVal? e.symm)

/-- A face can fill every inactive port with any value from the participating
inputs. The replayed decision then has provenance in the face. -/
theorem prefix_decision_from_participant (P : Program n Addr Val Local V) (hk : 0 < k)
    (solution : ScheduledSolution P hk) (u : Fin n → V) (actors : List (Fin n))
    (i₀ : Fin n) (hi₀ : i₀ ∈ actors) {i : Fin n} {v : V}
    (decision : Event.decide i v ∈ P.runEvents (P.initConfig u) actors) :
    ∃ j ∈ actors, v = u j := by
  let x (j : Fin n) := if j ∈ actors then u j else u i₀
  have events : P.runEvents (P.initConfig u) actors = P.runEvents (P.initConfig x) actors :=
    runEvents_eq_of_inputs_eq_on_actors P actors (fun j hj => by simp [x, hj])
  obtain ⟨d, allowed, hdec⟩ := prefix_decisions P hk solution x actors i₀
  have eq := hdec i v (events ▸ decision)
  obtain ⟨j, hj⟩ := allowed.1 i
  by_cases mem : j ∈ actors
  · exact ⟨j, mem, eq.symm.trans (hj.trans (ite_eq_left mem))⟩
  · exact ⟨i₀, hi₀, eq.symm.trans (hj.trans (ite_eq_right mem))⟩

/-- At the minimal population the (k)-failure bound covers every
schedule with a cofinally scheduled actor. -/
theorem minimal_population_progress {P : Program (k + 1) Addr Val Local V}
    (hk : 0 < k) (solution : ScheduledSolution P hk) (u : Fin (k + 1) → V) (σ : Schedule (k + 1))
    (i : Fin (k + 1)) (hi : Cofinal σ i) :
    ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v := by
  let others := (Finset.univ : Finset (Fin (k + 1))).erase i
  have size : others.card ≤ k := by simp [others, Finset.card_erase_of_mem]
  refine solution.progress u σ others size ?_ i hi
  intro j hj
  have eq : j = i := by simpa [others] using hj
  exact eq.symm ▸ hi

end DistributedAlgorithms.SharedMemory.ReadWriteSetAgreement

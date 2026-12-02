import DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous
import DistributedAlgorithms.SharedMemory.WeaklySynchronousObstruction
import DistributedAlgorithms.SharedMemory.WeightedFlagIncidence

namespace DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous

open ReadWriteWaitFree (Schedule Cofinal)
open WeaklySynchronous
open DistributedAlgorithms.SetAgreementDecisions (FaceChains)

variable {n k : Nat} {Local Shared V : Type}

/-- Schedule-facing set agreement contract for an intermediate single-writer
atomic-snapshot program. Safety covers all finite prefixes. Progress is
required for all cofinal actors when at most `k` actors may eventually stop. -/
structure SnapshotSolution (P : SnapshotProgram n V Local Shared V) (k : Nat) : Prop where
  safety : ∀ inputs actors, ∃ values : Finset V, values.card ≤ k ∧
    (∀ v ∈ values, ∃ j, inputs j = v) ∧
    ∀ i v, EmittedDecision.mk i v ∈ (snapshotRun P (SnapshotConfig.init P inputs) actors).decisions →
      v ∈ values
  progress : ∀ (inputs : Fin n → V) (σ : Schedule n) (stopped : Finset (Fin n)),
    stopped.card ≤ k → (∀ i, i ∉ stopped → Cofinal σ i) →
    ∀ i, Cofinal σ i → ∃ r v,
      EmittedDecision.mk i v ∈
        (snapshotRun P (SnapshotConfig.init P inputs) (Schedule.take σ r)).decisions

private theorem snapshotRun_decisions_eq_of_locality (P : SnapshotProgram n V Local Shared V)
    (actors : List (Fin n)) {c d : SnapshotConfig n Local Shared V}
    (memory : c.memory = d.memory) (decisions : c.decisions = d.decisions)
    (locals : ∀ j ∈ actors, c.state j = d.state j) :
    (snapshotRun P c actors).decisions = (snapshotRun P d actors).decisions := by
  induction actors generalizing c d with
  | nil => exact decisions
  | cons i rest ih =>
    have own := locals i (by simp)
    have opEq : P.op i (c.state i) = P.op i (d.state i) := by rw [own]
    rw [snapshotRun_cons, snapshotRun_cons]
    apply ih
    · unfold snapshotStep
      rw [opEq, memory]
      cases P.op i (d.state i) <;> simp [memory]
    · unfold snapshotStep
      rw [opEq, decisions]
      cases P.op i (d.state i) <;> simp [decisions]
    · intro j hj
      have other := locals j (List.mem_cons_of_mem i hj)
      unfold snapshotStep
      rw [opEq, memory]
      cases P.op i (d.state i) <;> by_cases eq : j = i <;> simp [eq, other, own]

private theorem snapshot_decision_from_participant (P : SnapshotProgram n V Local Shared V)
    (hs : SnapshotSolution P k) (inputs : Fin n → V) (actors : List (Fin n))
    {i : Fin n} {v : V}
    (decision : EmittedDecision.mk i v ∈
      (snapshotRun P (SnapshotConfig.init P inputs) actors).decisions) :
    ∃ j ∈ actors, inputs j = v := by
  classical
  have participated : i ∈ actors := by
    have original {state : SnapshotConfig n Local Shared V} (hinit : EmittedDecision.mk i v ∉ state.decisions)
        {steps : List (Fin n)} (h : EmittedDecision.mk i v ∈ (snapshotRun P state steps).decisions) :
        i ∈ steps := by
      induction steps generalizing state with
      | nil => exact (hinit h).elim
      | cons a steps ih =>
        rw [snapshotRun_cons] at h
        by_cases after : EmittedDecision.mk i v ∈ (snapshotStep P state a).decisions
        · cases hop : P.op a (state.state a) with
          | put _ _ => exact (hinit (by simpa [snapshotStep, hop] using after)).elim
          | read _ => exact (hinit (by simpa [snapshotStep, hop] using after)).elim
          | noop => exact (hinit (by simpa [snapshotStep, hop] using after)).elim
          | decide value _ =>
            have hmem : EmittedDecision.mk i v ∈ state.decisions ++ [⟨a, value⟩] := by
              simpa [snapshotStep, hop] using after
            have same := List.mem_singleton.mp ((List.mem_append.mp hmem).resolve_left hinit)
            exact List.mem_cons.mpr (Or.inl (congrArg EmittedDecision.actor same))
        · exact List.mem_cons_of_mem a (ih after h)
    exact original (by simp [SnapshotConfig.init]) decision
  let faceInput (a : Fin n) := if a ∈ actors then inputs a else inputs i
  have replay : (snapshotRun P (SnapshotConfig.init P inputs) actors).decisions =
      (snapshotRun P (SnapshotConfig.init P faceInput) actors).decisions := by
    refine snapshotRun_decisions_eq_of_locality P actors rfl rfl ?_
    intro a ha
    simp [SnapshotConfig.init, faceInput, ha]
  obtain ⟨values, _, proposed, observed⟩ := hs.safety faceInput actors
  obtain ⟨a, eq⟩ := proposed v (observed i v (replay ▸ decision))
  by_cases ha : a ∈ actors
  · exact ⟨a, ha, by simpa [faceInput, ha] using eq⟩
  · exact ⟨i, participated, by simpa [faceInput, ha] using eq⟩

private theorem infBlockPrefix_eq_takePrefix (stream : InfBlockSchedule n) (r : Nat) :
    infBlockPrefix stream r = takePrefix stream r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [infBlockPrefix, takePrefix, ih]

theorem snapshot_minimal_contradiction_of_flags
    (P : SnapshotProgram (k + 1) V Local Shared V) (labels : Fin (k + 1) ↪ V)
    (solution : SnapshotSolution P k)
    (chains : ∀ m : Nat, ∃ K : FaceChains (Fin (k + 1)) (FlagVertex (k + 1)),
      ∀ A C, C ∈ K.cells A → ∃ R : FlagRep A m, R.cell = C) : False := by
  classical
  let start : Config (k + 1) Local (Option Shared) V :=
    Config.init (fun i => P.initState i (labels i))
  refine contradiction_of_flag_chains (toWeaklySynchronous P) start labels ?_ chains
  constructor
  · have waitFree : WaitFreeProgress P := by
      intro inputs σ i hi
      let others := (Finset.univ : Finset (Fin (k + 1))).erase i
      have size : others.card ≤ k := by simp [others, Finset.card_erase_of_mem]
      refine solution.progress inputs σ others size ?_ i hi
      intro j hj
      have eq : j = i := by simpa [others] using hj
      exact eq.symm ▸ hi
    intro stream
    simpa only [start, infConfig, infBlockPrefix_eq_takePrefix] using
      waitFree_public_decision P waitFree labels stream
  · intro blocks i v event
    have decision := (hasDecided_run_iff_linearizeSchedule P labels blocks i v).mp event
    obtain ⟨j, member, value⟩ := snapshot_decision_from_participant P solution labels _ decision
    exact ⟨j, (mem_linearizeSchedule P start blocks j).mp member, value⟩
  · intro blocks
    obtain ⟨values, bound, _, observed⟩ :=
      solution.safety labels (linearizeSchedule P start blocks)
    exact ⟨values, bound, fun i v event => observed i v
      ((hasDecided_run_iff_linearizeSchedule P labels blocks i v).mp event)⟩

/-- At the minimal population, a single-writer snapshot program cannot
solve `k`-agreement with `k` stopping failures. -/
theorem snapshot_minimal_kAgreement_impossible
    (P : SnapshotProgram (k + 1) V Local Shared V) (labels : Fin (k + 1) ↪ V) :
    ¬ SnapshotSolution P k := by
  intro solution
  exact snapshot_minimal_contradiction_of_flags P labels solution
    (exists_weighted_flag_chains (k + 1))

end DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous

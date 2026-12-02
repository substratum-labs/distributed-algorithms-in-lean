import DistributedAlgorithms.ResourceAllocation.LehmannRabinProbability

open DistributedAlgorithms
open DistributedAlgorithms.ResourceAllocation
open DistributedAlgorithms.ResourceAllocation.LehmannRabin
open DistributedAlgorithms.MutualExclusion hiding Solves

-- Every user keeps trying in an initialized, fair three-philosopher run.
example : ∃ r : IOA.Path (Config (dpUsers (sig 3))) (Label (sig 3)),
    r.IsFairExecution (tasks (machine 3) (dpUsers (sig 3))) ∧
    (∀ i, At r 3 i = .trying) ∧ (∀ k i, At r k i ≠ .critical) :=
  example_11_4_1 (by decide)

#check closedProb_flip_unique
#check lemma_11_7_composition
#check ring_scan_wsd_eligible
#check theorem_11_16_from_reachable
#check theorem_11_17

#print axioms closedProb_ordinary_step_iff
#print axioms machineInvariant_of_reachable
#print axioms hasIndependentProgress
#print axioms example_11_4_1
#print axioms stage12_contract
#print axioms stage3_contract
#print axioms stage45_contract
#print axioms coinMeasure_prefixFiber_inter_honorsFlipPair
#print axioms lemma_11_7_composition
#print axioms theorem_11_16
#print axioms theorem_11_16_from_reachable
#print axioms exercise_11_12a_prefix_failure_zero
#print axioms theorem_11_17

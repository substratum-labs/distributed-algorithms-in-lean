import DistributedAlgorithms.ResourceAllocation.WrongDP

open DistributedAlgorithms.ResourceAllocation

#print axioms not_solves_symmetric_dining
#print axioms symmetric_dining_witness
#print axioms WrongDP.wrongDP_progress_deadlock_not_stuck

example : ¬ Solves (needsExclusion (dpNeeds 2)) (WrongDP.protocol.machine 2) :=
  WrongDP.wrongDP_not_solves (by decide)

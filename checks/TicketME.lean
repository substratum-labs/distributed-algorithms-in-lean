import DistributedAlgorithms.MutualExclusion.TicketME

open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.SharedMemory.LocalReplay

example {n : Nat} (positive : 0 < n) :
    Solves (TicketME.machine n positive) ∧
    (∀ U, BoundedBypass (TicketME.machine n positive) U 1) ∧
    Fintype.card (Fin n × Fin n) = n * n :=
  let claim := TicketME.theorem_10_40 positive
  ⟨claim.1, claim.2.1, claim.2.2.1⟩

#print axioms TicketME.lemma_10_45
#print axioms TicketME.lemma_10_46
#print axioms TicketME.liftPath_processFair
#print axioms TicketME.toQueueConfig_step
#print axioms TicketME.ticketME_individualExitService
#print axioms TicketME.wraparound_full_window_one_process
#print axioms TicketME.wraparound_two_process_no_false_match
#print axioms TicketME.theorem_10_40

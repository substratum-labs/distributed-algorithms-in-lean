import DistributedAlgorithms.IOA.AsyncTurnClientDecision

open DistributedAlgorithms.IOA.AsyncTurnClient

/-- A wrong-address reply and a reply of the wrong kind cannot unlock a client. -/
example : takeReply
    (.waiting false (0 : Fin 2) (.read fun _ : Nat => true)) 1 (.value 9) = none := by
  decide

example : takeReply
    (.waiting false (0 : Fin 2) (.read fun _ : Nat => true)) 0 .ack = none := rfl

example : takeReply
    (.waiting false (0 : Fin 2) (.read fun _ : Nat => true)) 0 (.value 9) =
    some (.ready true) := rfl

example : takeReply
    (.stopped : Phase (Fin 2) Nat Bool) 0 (.value 9) = none := rfl

#print axioms Run.blockingReplay
#print axioms Run.registerCallCompletes
#print axioms Run.registerSerialization
#print axioms Run.originalReplay
#print axioms Run.originalObservation
#print axioms Run.originalStopped
#print axioms Run.fairOriginalReplay
#print axioms compile_solves

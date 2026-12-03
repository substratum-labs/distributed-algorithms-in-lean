import DistributedAlgorithms.IOA.FIFODelay

open DistributedAlgorithms.IOA
open FIFODelay FIFOExecutions SerialFIFO Port Message

example : (delayed 3).events.get? 0 = some ((send, one), [one]) ∧
    (delayed 3).events.get? 3 = some ((receive, one), [one, one]) ∧
    (delayed 3).events.get? 6 = none := ⟨rfl, rfl, rfl⟩

example : (delayed 3).IsFairExecution receiveTask :=
  ⟨delayed_execution 3, delayed_fair 3⟩

#print axioms delayed_execution
#print axioms delayed_fair
#print axioms fair_delay_unbounded

import DistributedAlgorithms.IOA.FIFOExecutions

open DistributedAlgorithms.IOA
open SerialFIFO FIFOExecutions
open SerialFIFO.Port FIFOExecutions.Message

namespace FIFOExecutionChecks

example : one ≠ two := by decide

-- Pin the entire words (including the stopping points), and the terminal queues.
example : drained.events = Word.ofList
    [((send, one), [one]), ((receive, one), []), ((send, two), [two]), ((receive, two), [])] ∧
    drained.stateAt 4 = [] := ⟨rfl, rfl⟩

example : pending.events = Word.ofList
    [((send, one), [one]), ((receive, one), []), ((send, two), [two])] ∧
    pending.stateAt 3 = [two] := ⟨rfl, rfl⟩

example : drained.IsFairExecution receiveTask := ⟨drained_execution, drained_fair⟩

example : pending.IsExecution (single Message) ∧ ¬ pending.Fair receiveTask :=
  ⟨pending_execution, pending_unfair⟩

-- Each arbitrary index carries a real send, with exactly one more queued symbol.
example (n : Nat) : sends.stateAt n = List.replicate n one ∧
    sends.events.get? n = some ((send, one), List.replicate (n+1) one) :=
  ⟨sends_stateAt n, rfl⟩

example (n : Nat) : receiveTask.Enabled () (sends.stateAt (n+1)) ∧
    ¬ sends.TaskOccurs receiveTask () n := ⟨sends_enabled n, sends_no_receive n⟩

example : sends.IsExecution (single Message) ∧ ¬ sends.Fair receiveTask :=
  ⟨sends_execution, sends_unfair⟩

#print axioms drained_execution
#print axioms pending_execution
#print axioms sends_execution
#print axioms drained_fair
#print axioms pending_unfair
#print axioms sends_unfair

end FIFOExecutionChecks

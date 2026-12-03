import DistributedAlgorithms.IOA.ReliableFIFO
import DistributedAlgorithms.IOA.FIFOExecutions

open DistributedAlgorithms.IOA
open SerialFIFO FIFOExecutions
open SerialFIFO.Port FIFOExecutions.Message

namespace ReliableFIFOChecks

open ReliableFIFO

local instance : Nonempty Message := ⟨one⟩

/-- Two sends with equal payloads are still two occurrences. -/
def repeated : Path (List Message) (Port × Message) :=
  Path.ofList [] [((send, one), [one]), ((send, one), [one, one]),
    ((receive, one), [one]), ((receive, one), [])]

theorem repeated_execution : repeated.IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | _ | n <;> cases hit <;> repeat constructor

theorem repeated_fair : repeated.Fair (ReliableFIFO.receiveTask Message) := by
  apply (repeated.fair_iff_of_finite (ReliableFIFO.receiveTask Message) rfl).2
  intro () enabled
  exact (receiveTask_enabled_iff _).1 enabled rfl

example : (sent repeated 3).length = 2 ∧ (received repeated 3).length = 1 ∧
    repeated.stateAt 3 = [one] := ⟨rfl, rfl, rfl⟩

example : ∃ t q, 1 < t ∧ repeated.events.get? t = some ((receive, one), q) ∧
    (received repeated t).length = 1 :=
  send_eventually_received repeated_execution repeated_fair
    (show repeated.events.get? 1 = some ((send, one), [one, one]) from rfl)

example : ∃ s < 3, ∃ q, repeated.events.get? s = some ((send, one), q) ∧
    (sent repeated s).length = 1 :=
  receive_has_earlier_send repeated_execution
    (show repeated.events.get? 3 = some ((receive, one), []) from rfl)

example : (received repeated 2).length < (received repeated 3).length :=
  receive_rank_strict (by decide)
    (show repeated.events.get? 2 = some ((receive, one), [one]) from rfl)

#print axioms queue_balance
#print axioms send_eventually_received
#print axioms receive_has_earlier_send
#print axioms send_rank_strict
#print axioms receive_rank_strict

end ReliableFIFOChecks

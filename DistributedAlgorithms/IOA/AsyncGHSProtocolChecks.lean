import DistributedAlgorithms.IOA.AsyncGHSProtocol

namespace DistributedAlgorithms.GHS
open Protocol

private def ports := [0, 1, 2]
private def weights (p : Nat) : Nat := 3 - p

private def active : State Nat :=
  { initial with phase := .searching, level := 1, core := some 10, parent := some 0 }

example : (wake ports weights (initial : State Nat)).outbox = [(2, .connect 0)] := by decide
example : ((wake ports weights (initial : State Nat)).status 2) = .branch := by decide

-- A high-level test must remain available for later service.
example : (handle ports weights {active with inbox := [(1, .test 2 (some 20)), (2, .reject)]}).inbox =
    [(2, .reject), (1, .test 2 (some 20))] := by decide

-- An absorption answers with the existing fragment label and waits for one more report.
example :
    let joined := handle ports weights {active with inbox := [(1, .connect 0)]}
    joined.outbox = [(1, .initiate 1 10 .searching)] ∧
      joined.reportsDue = 1 ∧ joined.status 1 = .branch := by decide

-- Equal-level connects over the previously selected edge establish a fresh core.
example :
    (handle ports weights {active with
      inbox := [(1, .connect 1)]
      status := fun p => if p = 1 then .branch else .basic}).outbox =
      [(1, .initiate 2 2 .searching)] := by decide

-- A child report retains the first hop toward the best outgoing edge.
example :
    let ready := handle ports weights {active with
      inbox := [(1, .report (some 4))]
      reportsDue := 1}
    ready.outbox = [(0, .report (some 4))] ∧ ready.bestHop = some 1 ∧
      ready.phase = .settled := by decide

end DistributedAlgorithms.GHS


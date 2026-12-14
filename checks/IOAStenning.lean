import DistributedAlgorithms.IOA.Stenning

set_option autoImplicit false

open DistributedAlgorithms.IOA.DataLink

example : Take 2 ([1, 2] : List Nat) [1] :=
  .remove [1] []

example : Take 2 ([1, 2] : List Nat) [1, 2] :=
  .retain [1] []

example : ¬ Take 3 ([1, 2] : List Nat) [1, 2] := by
  intro h
  have := h.mem
  simp at this

open Stenning

#print axioms Take.mem
#print axioms Take.subset
#print axioms Step.invariant
#print axioms Run.invariant
#print axioms Step.queue
#print axioms Run.fifo_safety
#print axioms Run.receiveData_origin
#print axioms Run.receiveAck_origin
#print axioms Run.queue_refinement
#print axioms Run.ack_catches_up
#print axioms Run.eventually_accept
#print axioms Run.eventually_deliver
#print axioms Run.reliable_fifo

private def old : Occurrence (Packet Nat) := ⟨2, (1, 5)⟩
private def ack : Occurrence Nat := ⟨4, 1⟩
private def fresh : Occurrence (Packet Nat) := ⟨6, (2, 5)⟩

private def s0 : State Nat := State.empty
private def s1 : State Nat := {s0 with inputs := [5]}
private def s2 : State Nat := {s1 with inputs := [5, 5]}
private def s3 : State Nat := {s2 with dataWire := [old]}
private def s4 : State Nat := {s3 with accepted := [5]}
private def s5 : State Nat := {s4 with ackWire := [ack]}
private def s6 : State Nat := {s5 with acknowledged := 1, ackWire := []}
private def s7 : State Nat := {s6 with dataWire := [fresh, old]}
private def s8 : State Nat := {s7 with accepted := [5, 5], dataWire := [old]}
private def s9 : State Nat := {s8 with outputs := [5]}
private def s10 : State Nat := {s9 with outputs := [5, 5]}

/-- Two equal payloads remain distinct submissions. The newer send can arrive
before a retained copy of the older send. The late copy cannot add an output. -/
example :
    Step 0 s0 (.submit 5) s1 ∧ Step 1 s1 (.submit 5) s2 ∧
    Step 2 s2 (.sendData (1, 5)) s3 ∧ Step 3 s3 (.receiveData old) s4 ∧
    Step 4 s4 (.sendAck 1) s5 ∧ Step 5 s5 (.receiveAck ack) s6 ∧
    Step 6 s6 (.sendData (2, 5)) s7 ∧ Step 7 s7 (.receiveData fresh) s8 ∧
    Step 8 s8 (.receiveData old) s8 ∧ Step 9 s8 (.deliver 5) s9 ∧
    Step 10 s9 (.deliver 5) s10 :=
  ⟨.submit _, .submit _, .sendData _ rfl, .receiveData _ (.retain [] []), .sendAck,
    .receiveAck _ (.remove [] []), .sendData _ rfl, .receiveData _ (.remove [] [old]),
    .receiveData _ (.retain [] []), .deliver _ rfl, .deliver _ rfl⟩

-- A stale acknowledgement can arrive, but cannot advance the sender again.
example : Step 7 {s7 with ackWire := [ack]} (.receiveAck ack) s7 :=
  .receiveAck _ (.remove [] [])

-- Losing the only data occurrence empties the wire without a receiver input.
example : Step 3 s3 .loseData s2 := .loseData [] [] rfl

-- Replaying a single old physical send forever passes a value-based test only.
example : ¬ FairLoss (fun _ => True) (fun _ (p : Occurrence Nat) => p = ⟨0, 7⟩) := by
  intro fair
  obtain ⟨_, p, _, fresh, rfl⟩ := fair (fun t => ⟨t, le_rfl, trivial⟩) 1
  exact Nat.not_succ_le_zero 0 fresh

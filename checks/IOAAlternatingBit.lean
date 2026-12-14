import DistributedAlgorithms.IOA.AlternatingBit

open DistributedAlgorithms.IOA.DataLink
open DistributedAlgorithms.IOA.DataLink.AlternatingBit

namespace AlternatingBitChecks

def first : Occurrence (Packet Nat) := ⟨3, (true, 11)⟩
def retry : Occurrence (Packet Nat) := ⟨4, (true, 11)⟩
def ack : Occurrence Bool := ⟨6, true⟩
def second : Occurrence (Packet Nat) := ⟨8, (false, 22)⟩

def s0 : State Nat := State.empty
def s1 : State Nat := { s0 with inputs := [11] }
def s2 : State Nat := { s1 with inputs := [11, 22] }
def s3 : State Nat := { s2 with inputs := [11, 22, 33] }
def s4 : State Nat := { s3 with dataWire := [first] }
def s5 : State Nat := { s4 with dataWire := [first, retry] }
def s6 : State Nat := { s5 with accepted := [11] }
def s7 : State Nat := { s6 with ackWire := [ack] }
def s8 : State Nat := { s7 with acknowledged := 1 }
def s9 : State Nat := { s8 with dataWire := [first, retry, second] }
def s10 : State Nat := { s9 with accepted := [11, 22], dataWire := [second] }

-- A legal prefix with an original packet and a retry surviving at the point
-- where the receiver selects the second application occurrence.
example :
    Step 0 s0 (.submit 11) s1 ∧ Step 1 s1 (.submit 22) s2 ∧ Step 2 s2 (.submit 33) s3 ∧
    Step 3 s3 (.sendData first.body) s4 ∧ Step 4 s4 (.sendData retry.body) s5 ∧
    Step 5 s5 (.receiveData first) s6 ∧ Step 6 s6 (.sendAck ack.body) s7 ∧
    Step 7 s7 (.receiveAck ack) s8 ∧ Step 8 s8 (.sendData second.body) s9 ∧
    Step 9 s9 (.receiveData second) s10 :=
  ⟨.submit 11, .submit 22, .submit 33, .sendData 11 rfl, .sendData 11 rfl,
    .receiveData first 0 rfl, .sendAck, .receiveAck ack 0 rfl, .sendData 22 rfl,
    .receiveData second 2 rfl⟩

-- Keeping the selected packet for duplication is legal and silent.
example : Step 10 s10 (.receiveData second) s10 := .receiveData second 0 rfl

-- The oldest bit is now expected again, but the stale physical sends have
-- been discarded. The unordered medium would still allow the old retry.
example : retry.body.1 = tag (s10.accepted.length + 1) := rfl

example : Take second s9.dataWire s9.dataWire ∧ Take retry s9.dataWire s9.dataWire :=
  ⟨.retain [first, retry] [], .retain [first] [second]⟩

example (next : State Nat) : ¬ Step 10 s10 (.receiveData retry) next := by
  intro step
  cases step with
  | receiveData _ i atIndex =>
      obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atIndex
      have mem : retry ∈ s10.dataWire := eq ▸ List.getElem_mem bound
      simp [s10, retry, second] at mem

-- A stale copy with the reused bit would supply the wrong application value.
example :
    (s10.accepted ++ [retry.body.2])[2]? ≠ s10.inputs[2]? := by decide

def secondAck : Occurrence Bool := ⟨10, false⟩
def s11 : State Nat := { s10 with ackWire := [ack, secondAck] }
def s12 : State Nat := { s11 with acknowledged := 2, ackWire := [secondAck] }

example :
    Step 10 s10 (.sendAck secondAck.body) s11 ∧
    Step 11 s11 (.receiveAck secondAck) s12 :=
  ⟨.sendAck, .receiveAck secondAck 1 rfl⟩

-- The third frame has not been sent, and replaying the first acknowledgement
-- would wrongly permit the sender to skip it. The ordered return wire forbids it.
example : ack.body = tag (s12.acknowledged + 1) := rfl

example (next : State Nat) : ¬ Step 12 s12 (.receiveAck ack) next := by
  intro step
  cases step with
  | receiveAck _ i atIndex =>
      obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atIndex
      have mem : ack ∈ s12.ackWire := eq ▸ List.getElem_mem bound
      simp [s12, ack, secondAck] at mem

#print axioms tag
#print axioms Step
#print axioms Fair
#print axioms Run.fifo_safety
#print axioms Run.queue_refinement
#print axioms Run.reliable_fifo

end AlternatingBitChecks

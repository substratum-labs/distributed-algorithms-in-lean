import DistributedAlgorithms.HS
open DistributedAlgorithms.HS

example : (receive 2 (initial 0) (.out 1 0 .left 0)).2 = [] := by decide
example : (receive 1 (initial 0) (.out 2 0 .left 0)).2 = [(.right, .reply 2 0 .left)] := by decide
example : (receive 2 (initial 0) (.out 2 0 .left 0)).1.announced = true := by decide
example : (finish 4 { (initial 0) with leftAck := true }).2 = [] := by decide
example : (finish 4 { (initial 0) with leftAck := true, rightAck := true }).2.length = 2 := by decide

-- One vertex: two distinct self-loop sends produce one announcement event.
def oneId (_ : Fin 1) : Nat := 7
example : (start oneId).flight.length = 2 := by decide
example : ((execute oneId 1).nodes ⟨0, by decide⟩).announced = true := by decide
example : ((execute oneId 2).nodes ⟨0, by decide⟩).announced = false := by decide
example : ((execute oneId 2).nodes ⟨0, by decide⟩).elected = true := by decide

-- Two ports coincide geometrically but both sends and replies are retained.
def twoIds (i : Fin 2) : Nat := i.val + 1
example : (start twoIds).flight.length = 4 := by decide
example : (execute twoIds 1).flight.length = 2 := by decide
example : ((execute twoIds 2).nodes ⟨1, by decide⟩).phase = 1 := by decide
example : ((execute twoIds 2).nodes ⟨0, by decide⟩).phase = 0 := by decide
example : ((execute twoIds 4).nodes ⟨1, by decide⟩).announced = true := by decide
example : ((execute twoIds 4).nodes ⟨0, by decide⟩).announced = false := by decide

-- One successful side cannot unlock a phase; a reply travels opposite its side.
example : (receive 1 (initial 0) (.reply 2 0 .left)).2 = [(.right, .reply 2 0 .left)] := by decide
example : (finish 4 ((receive 4 (initial 0) (.reply 4 0 .left)).1)).2 = [] := by decide
example : (receive 1 (initial 0) (.out 2 3 .right 2)).2 = [(.right, .out 2 3 .right 1)] := by decide
example : (receive 1 (initial 0) (.reply 2 3 .right)).2 = [(.left, .reply 2 3 .right)] := by decide
example : route (⟨0, by decide⟩ : Fin 3) .left = ⟨2, by decide⟩ := by decide
example : route (⟨2, by decide⟩ : Fin 3) .right = ⟨0, by decide⟩ := by decide
#print axioms DistributedAlgorithms.HS.smaller_out_discarded
#print axioms DistributedAlgorithms.HS.boundary_compares
#print axioms DistributedAlgorithms.HS.one_ack_does_not_start
#print axioms DistributedAlgorithms.HS.elected_does_not_start

-- Candidate 2 receives one reply but its other probe meets 3.
def threeIds (i : Fin 3) : Nat := if i.val = 0 then 2 else if i.val = 1 then 1 else 3
example : ((execute threeIds 2).nodes ⟨0, by decide⟩).rightAck = true := by decide
example : ((execute threeIds 2).nodes ⟨0, by decide⟩).leftAck = false := by decide
example : ((execute threeIds 2).nodes ⟨0, by decide⟩).phase = 0 := by decide

-- Negative control: the smaller probe must not receive a boundary reply.
/-- error: Tactic `decide` proved that the proposition
  (receive 2 (initial 0) (Packet.out 1 0 Side.left 0)).snd = [(Side.right, Packet.reply 1 0 Side.left)]
is false -/
#guard_msgs in
example : (receive 2 (initial 0) (.out 1 0 .left 0)).2 =
    [(.right, .reply 1 0 .left)] := by decide

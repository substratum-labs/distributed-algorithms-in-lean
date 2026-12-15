import DistributedAlgorithms.SynchronousRandom
import DistributedAlgorithms.NetworkRandomProbability

open DistributedAlgorithms.SynchronousIO

private def sender : Fin 2 := 0
private def receiver : Fin 2 := 1

private def protocol : Protocol 2 Unit Bool (Bool × Option Bool) Bool (Bool × Option Bool) where
  edge := fun u v => u == sender && v == receiver
  init := fun _ _ => (false, none)
  prepare := fun _ state sample => (sample, state.2)
  send := fun _ s _ => some s.1
  update := fun v state inbox => (state.1, inbox (if v == sender then receiver else sender))
  observe := fun _ s => some s

private def tails : Schedule 2 Bool := fun _ _ => false
private def senderHeads : Schedule 2 Bool := fun t v => t == 0 && v == sender
private def receiverHeads : Schedule 2 Bool := fun t v => t == 0 && v == receiver

-- The sample changes the prepared state and can travel on an edge in that same round.
example : (run protocol (fun _ => ()) senderHeads 0 sender).1 = false := by decide
example : (run protocol (fun _ => ()) senderHeads 1 receiver).2 = some true := by decide
example : (run protocol (fun _ => ()) tails 1 receiver).2 = some false := by decide

-- A receiver's current sample changes its own state without changing what the sender sends.
example : (run protocol (fun _ => ()) receiverHeads 1 receiver) = (true, some false) := by decide
example : (run protocol (fun _ => ()) receiverHeads 1 sender).2 = none := by decide

-- The next round uses the next tape slice rather than replaying the first sample.
example : (run protocol (fun _ => ()) senderHeads 2 receiver).2 = some false := by decide

open DistributedAlgorithms.SynchronousRandom

private def firstRound : RoundTrace 2 (Bool × Option Bool) Bool :=
  observeRound protocol (fun _ => ()) senderHeads 0

example : (firstRound.boundary sender).1 = false := by decide
example : (firstRound.sampled sender).1 = true := by decide
example : firstRound.deliveries sender receiver = some true := by decide
example : (firstRound.next receiver).2 = some true := by decide

example :
    (observeRound protocol (fun _ => ()) receiverHeads 0).next sender =
      (observeRound protocol (fun _ => ()) tails 0).next sender := by
  apply next_eq_of_inNeighbors_samples
  · intro k hk
    omega
  · rfl
  · intro u edge
    have closed : protocol.edge u sender = false := by
      simp [protocol, sender, receiver]
    simp [closed] at edge

#print axioms DistributedAlgorithms.SynchronousRandom.observeRound_next
#print axioms DistributedAlgorithms.SynchronousRandom.sampled_eq_of_node_sample
#print axioms DistributedAlgorithms.SynchronousRandom.delivery_eq_of_sender_sample
#print axioms DistributedAlgorithms.SynchronousRandom.observeRound_eq_of_tape_prefix
#print axioms DistributedAlgorithms.SynchronousRandom.next_eq_of_sampled_and_inbox
#print axioms DistributedAlgorithms.SynchronousRandom.next_eq_of_inNeighbors_samples
#print axioms DistributedAlgorithms.SynchronousIO.encode_run
#print axioms DistributedAlgorithms.SynchronousIO.encode_delivery
#print axioms DistributedAlgorithms.NetworkRandomCoordination.disagreement_probability_le

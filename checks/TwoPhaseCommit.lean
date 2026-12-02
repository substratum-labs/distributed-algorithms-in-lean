import DistributedAlgorithms.TwoPhaseCommit

namespace TwoPhaseCommitChecks

open DistributedAlgorithms.TwoPhaseCommit
open DistributedAlgorithms.StoppingRounds (Execution)
open DistributedAlgorithms.StoppingConsensus (emitted live)

-- Participant 0's yes is missing. The abort notification still occupies
-- the link to 0, which has frozen at its initial state.
private def missing : Execution 3 where
  input _ := true
  stop p := if p = 0 then some 0 else none
  fragment _ _ _ := false

example : packet 1 missing 0 0 1 = none ∧ packet 1 missing 0 2 1 = some true ∧
    (run 1 missing 1 1).decision = some false ∧ packet 1 missing 1 1 0 = some false ∧
    (run 1 missing 2 0).decision = none ∧ (run 1 missing 2 2).decision = some false ∧
    messages 1 missing 1 = 1 ∧ messages 1 missing 2 = 3 := by decide

-- Process 2 never stops, so its emission gate to 0 is open. Neither round offers a packet on that port.
example : emitted missing.stop missing.fragment 0 2 0 = true ∧
    packet 1 missing 0 2 0 = none ∧ packet 1 missing 1 2 0 = none := by decide

-- The coordinator stops before its first update. The no voter decides at
-- boundary one, then stops. The remaining yes voter receives no notification.
private def noNotification : Execution 3 where
  input p := p != 0
  stop p := if p = 1 then some 0 else if p = 0 then some 1 else none
  fragment _ _ _ := true

example : packet 1 noNotification 0 0 1 = some false ∧
    packet 1 noNotification 0 2 1 = some true ∧ (run 1 noNotification 1 1).decision = none ∧
    (run 1 noNotification 0 0).decision = none ∧ (run 1 noNotification 1 0).decision = some false ∧
    live noNotification.stop 2 0 = false ∧ (run 1 noNotification 3 0).decision = some false ∧
    (run 1 noNotification 3 2).decision = none ∧ roundMessages 1 noNotification 1 = 0 := by decide

-- Participant 3 releases its yes while crashing. The coordinator's final
-- fragment reaches 0 and the stopped 3 but misses 1. Recipient 0 later stops.
private def splitDelivery : Execution 4 where
  input _ := true
  stop p := (#v[some 2, none, some 1, some 0] : Vector (Option Nat) 4).get p
  fragment _ u v := (u == 3 && v == 2) || (u == 2 && (v == 0 || v == 3))

example : packet 2 splitDelivery 0 3 2 = some true ∧ (run 2 splitDelivery 1 2).decision = some true ∧
    packet 2 splitDelivery 1 2 0 = some true ∧ packet 2 splitDelivery 1 2 1 = none ∧
    packet 2 splitDelivery 1 2 3 = some true ∧
    (run 2 splitDelivery 2 1).decision = none ∧ (run 2 splitDelivery 2 3).decision = none ∧
    live splitDelivery.stop 3 0 = false ∧ (run 2 splitDelivery 3 0).decision = some true ∧
    (run 2 splitDelivery 3 2).decision = some true ∧ messages 2 splitDelivery 1 = 3 ∧
    messages 2 splitDelivery 2 = 5 ∧ messages 2 splitDelivery 3 = 5 ∧
    (∀ u v, packet 2 splitDelivery 2 u v = none) := by decide

-- Opposite hidden votes produce opposite retained decisions. Every surviving
-- peer can compare its own input, all its arrivals, and all its boundary records.
example (t : Nat) : history (0 : Fin 2) (hiddenVoteRun 0 false) t 1 =
    history 0 (hiddenVoteRun 0 true) t 1 ∧
    (run 0 (hiddenVoteRun (0 : Fin 2) false) (t+1) 0).decision = some false ∧
    (run 0 (hiddenVoteRun (0 : Fin 2) true) (t+1) 0).decision = some true :=
  paired_witness 0 1 (by decide) t

example (b : Bool) (t : Nat) : (hiddenVoteRun (0 : Fin 2) b).stop 1 = none ∧
    (hiddenVoteRun (0 : Fin 2) b).input 1 = true ∧
    (run 0 (hiddenVoteRun (0 : Fin 2) b) t 1).decision = none :=
  blocking_peer 0 b 1 (by decide) t

-- On reliable wires a single no changes the decision. Both executions
-- send two votes and two notifications.
example (b : Bool) :
    let e := Execution.initial (n := 3) (fun p => if p = 0 then b else true)
    (run 2 e 1 1).decision = none ∧ packet 2 e 0 0 2 = some b ∧
    (∀ p, (run 2 e 2 p).decision = some b) ∧
    roundMessages 2 e 0 = 2 ∧ roundMessages 2 e 1 = 2 ∧ messages 2 e 2 = 4 := by
  cases b <;> decide

-- In a singleton both possible votes are local and all prefixes have zero traffic.
example (b : Bool) : (run 0 (Execution.initial (n := 1) fun _ => b) 1 0).decision = some b := by
  cases b <;> decide

example (e : Execution 1) (t : Nat) : messages 0 e t = 0 :=
  Nat.eq_zero_of_le_zero (messages_bound 0 e t)

#print axioms DistributedAlgorithms.TwoPhaseCommit.run_zero
#print axioms DistributedAlgorithms.TwoPhaseCommit.frozen
#print axioms DistributedAlgorithms.TwoPhaseCommit.run_succ
#print axioms DistributedAlgorithms.TwoPhaseCommit.vote_immutable
#print axioms DistributedAlgorithms.TwoPhaseCommit.decision_persistent
#print axioms DistributedAlgorithms.TwoPhaseCommit.packet_zero
#print axioms DistributedAlgorithms.TwoPhaseCommit.packet_one
#print axioms DistributedAlgorithms.TwoPhaseCommit.packet_silent
#print axioms DistributedAlgorithms.TwoPhaseCommit.run_after_two
#print axioms DistributedAlgorithms.TwoPhaseCommit.coordinator_one
#print axioms DistributedAlgorithms.TwoPhaseCommit.peer_one
#print axioms DistributedAlgorithms.TwoPhaseCommit.result_yes_iff
#print axioms DistributedAlgorithms.TwoPhaseCommit.abort_of_missing_vote
#print axioms DistributedAlgorithms.TwoPhaseCommit.result_requires_yes
#print axioms DistributedAlgorithms.TwoPhaseCommit.first_agrees
#print axioms DistributedAlgorithms.TwoPhaseCommit.record_agrees
#print axioms DistributedAlgorithms.TwoPhaseCommit.uniform_agreement
#print axioms DistributedAlgorithms.TwoPhaseCommit.commit_only_if_unanimous
#print axioms DistributedAlgorithms.TwoPhaseCommit.result_of_delivery
#print axioms DistributedAlgorithms.TwoPhaseCommit.failure_free_decision
#print axioms DistributedAlgorithms.TwoPhaseCommit.theorem_7_21
#print axioms DistributedAlgorithms.TwoPhaseCommit.sum_single_port
#print axioms DistributedAlgorithms.TwoPhaseCommit.sum_occupied
#print axioms DistributedAlgorithms.TwoPhaseCommit.roundMessages_zero
#print axioms DistributedAlgorithms.TwoPhaseCommit.roundMessages_one
#print axioms DistributedAlgorithms.TwoPhaseCommit.roundMessages_silent
#print axioms DistributedAlgorithms.TwoPhaseCommit.count_peers
#print axioms DistributedAlgorithms.TwoPhaseCommit.roundMessages_bound
#print axioms DistributedAlgorithms.TwoPhaseCommit.messages_after_two
#print axioms DistributedAlgorithms.TwoPhaseCommit.messages_bound
#print axioms DistributedAlgorithms.TwoPhaseCommit.failure_free_messages
#print axioms DistributedAlgorithms.TwoPhaseCommit.coordinator_crash_zero
#print axioms DistributedAlgorithms.TwoPhaseCommit.hidden_coordinator
#print axioms DistributedAlgorithms.TwoPhaseCommit.hidden_peer_packet
#print axioms DistributedAlgorithms.TwoPhaseCommit.blocking_peer
#print axioms DistributedAlgorithms.TwoPhaseCommit.paired_witness

end TwoPhaseCommitChecks

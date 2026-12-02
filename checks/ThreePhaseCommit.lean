import DistributedAlgorithms.ThreePhaseCommit

namespace ThreePhaseCommitChecks

open DistributedAlgorithms ThreePhaseCommit Status
open StoppingRounds (Execution)

/-- Two partial middle broadcasts in successive triples. -/
private def splitReady : Execution 4 where
  input _ := true
  stop p := (#v[some 1, some 4, none, none] : Vector (Option Nat) 4).get p
  fragment _ u v := (u == 0 || u == 1) && v == 2

#guard packet splitReady 1 0 2 == some .announceReady && packet splitReady 1 0 3 == none
#guard packet splitReady 3 2 1 == some (.report ready) && packet splitReady 3 3 1 == some (.report uncertain)
#guard state splitReady 4 1 == ready && packet splitReady 4 1 2 == some .announceReady
#guard state splitReady 8 2 == commit && state splitReady 8 3 == ready
#guard packet splitReady 9 2 3 == some (.report commit)
#guard state splitReady 12 0 == ready && state splitReady 12 1 == ready && state splitReady 12 3 == commit
#guard messages splitReady 9 == 14 && messages splitReady 13 == 21

/-- The initial coordinator freezes after releasing commit to participant 2.
Participant 1 polls that decided peer and can announce commit immediately. -/
private def splitCommit : Execution 3 where
  input _ := true
  stop p := if p = 0 then some 2 else none
  fragment _ _ v := v == 2

#guard packet splitCommit 2 0 1 == none && packet splitCommit 2 0 2 == some .announceCommit
#guard state splitCommit 3 0 == commit && state splitCommit 3 1 == ready && state splitCommit 3 2 == commit
#guard packet splitCommit 3 2 1 == some (.report commit) && state splitCommit 4 1 == commit
#guard packet splitCommit 4 1 0 == some .announceCommit && messages splitCommit 5 == 8

/-- Both ready participants have stopped. The sole live participant can
abort, retain that decision and later report it to a stopped coordinator. -/
private def frozenReady : Execution 3 where
  input _ := true
  stop p := (#v[some 1, none, some 2] : Vector (Option Nat) 3).get p
  fragment _ u v := u == 0 && v == 2

#guard state frozenReady 4 0 == ready && state frozenReady 4 1 == abort && state frozenReady 4 2 == ready
#guard packet frozenReady 6 1 2 == some (.report abort) && messages frozenReady 9 == 6

private def mixed := Execution.initial (n := 3) (fun p => p != 1)
#guard state mixed 1 1 == abort && state mixed 1 2 == uncertain
#guard packet mixed 3 2 1 == some (.report abort) && packet mixed 5 1 2 == none
#guard messages mixed 3 == 4 && messages mixed 9 == 12
#guard messages (Execution.initial (n := 3) fun _ => true) 9 == 18

example (yes : Bool) : decision (state (Execution.initial (n := 1) fun _ => yes) 3 0) = some yes := by
  cases yes <;> decide

example (e : Execution 1) (t : Nat) : messages e t = 0 :=
  Nat.eq_zero_of_le_zero (messages_bound e t)

end ThreePhaseCommitChecks

#print axioms DistributedAlgorithms.ThreePhaseCommit.state_zero
#print axioms DistributedAlgorithms.ThreePhaseCommit.state_succ
#print axioms DistributedAlgorithms.ThreePhaseCommit.run_state
#print axioms DistributedAlgorithms.ThreePhaseCommit.arrival_eq_packet
#print axioms DistributedAlgorithms.ThreePhaseCommit.frozen
#print axioms DistributedAlgorithms.ThreePhaseCommit.decision_persistent
#print axioms DistributedAlgorithms.ThreePhaseCommit.live_before
#print axioms DistributedAlgorithms.ThreePhaseCommit.sender_live
#print axioms DistributedAlgorithms.ThreePhaseCommit.survivor_sends
#print axioms DistributedAlgorithms.ThreePhaseCommit.adopt_self
#print axioms DistributedAlgorithms.ThreePhaseCommit.allows_shrink
#print axioms DistributedAlgorithms.ThreePhaseCommit.allows_adopt
#print axioms DistributedAlgorithms.ThreePhaseCommit.fits_next
#print axioms DistributedAlgorithms.ThreePhaseCommit.report_heard
#print axioms DistributedAlgorithms.ThreePhaseCommit.report_from_survivor
#print axioms DistributedAlgorithms.ThreePhaseCommit.poll_preserves
#print axioms DistributedAlgorithms.ThreePhaseCommit.broadcast_step
#print axioms DistributedAlgorithms.ThreePhaseCommit.broadcast_preserves
#print axioms DistributedAlgorithms.ThreePhaseCommit.tally_requires_yes
#print axioms DistributedAlgorithms.ThreePhaseCommit.votes_step
#print axioms DistributedAlgorithms.ThreePhaseCommit.votes_safe
#print axioms DistributedAlgorithms.ThreePhaseCommit.votes_time
#print axioms DistributedAlgorithms.ThreePhaseCommit.reachable_fits
#print axioms DistributedAlgorithms.ThreePhaseCommit.ready_commit_provenance
#print axioms DistributedAlgorithms.ThreePhaseCommit.abort_excludes
#print axioms DistributedAlgorithms.ThreePhaseCommit.commit_excludes
#print axioms DistributedAlgorithms.ThreePhaseCommit.no_vote_excludes_commit
#print axioms DistributedAlgorithms.ThreePhaseCommit.uniform_agreement
#print axioms DistributedAlgorithms.ThreePhaseCommit.phase_collect
#print axioms DistributedAlgorithms.ThreePhaseCommit.phase_middle
#print axioms DistributedAlgorithms.ThreePhaseCommit.phase_last
#print axioms DistributedAlgorithms.ThreePhaseCommit.coordinator_collected
#print axioms DistributedAlgorithms.ThreePhaseCommit.middle_coordinator
#print axioms DistributedAlgorithms.ThreePhaseCommit.broadcast_peer
#print axioms DistributedAlgorithms.ThreePhaseCommit.decision_of_adopt
#print axioms DistributedAlgorithms.ThreePhaseCommit.completed_triple
#print axioms DistributedAlgorithms.ThreePhaseCommit.first_triple_termination
#print axioms DistributedAlgorithms.ThreePhaseCommit.strong_termination
#print axioms DistributedAlgorithms.ThreePhaseCommit.clean_tally
#print axioms DistributedAlgorithms.ThreePhaseCommit.failure_free_decision
#print axioms DistributedAlgorithms.ThreePhaseCommit.theorem_7_24
#print axioms DistributedAlgorithms.ThreePhaseCommit.round_accounting
#print axioms DistributedAlgorithms.ThreePhaseCommit.cumulative_accounting
#print axioms DistributedAlgorithms.ThreePhaseCommit.collect_count
#print axioms DistributedAlgorithms.ThreePhaseCommit.broadcast_count
#print axioms DistributedAlgorithms.ThreePhaseCommit.phase_halt
#print axioms DistributedAlgorithms.ThreePhaseCommit.packet_silent
#print axioms DistributedAlgorithms.ThreePhaseCommit.halt_count
#print axioms DistributedAlgorithms.ThreePhaseCommit.self_silent
#print axioms DistributedAlgorithms.ThreePhaseCommit.roundMessages_bound
#print axioms DistributedAlgorithms.ThreePhaseCommit.prefix_bound
#print axioms DistributedAlgorithms.ThreePhaseCommit.first_deadline_messages
#print axioms DistributedAlgorithms.ThreePhaseCommit.after_halt
#print axioms DistributedAlgorithms.ThreePhaseCommit.messages_bound
#print axioms DistributedAlgorithms.ThreePhaseCommit.clean_collect_count
#print axioms DistributedAlgorithms.ThreePhaseCommit.clean_broadcast_count
#print axioms DistributedAlgorithms.ThreePhaseCommit.clean_collected
#print axioms DistributedAlgorithms.ThreePhaseCommit.clean_triple_messages
#print axioms DistributedAlgorithms.ThreePhaseCommit.failure_free_first_messages
#print axioms DistributedAlgorithms.ThreePhaseCommit.failure_free_total_messages

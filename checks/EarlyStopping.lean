import DistributedAlgorithms.EarlyStopping

namespace EarlyStoppingChecks

open DistributedAlgorithms.StoppingConsensus (Schedule PartialSends live events run)
open DistributedAlgorithms.EarlyStopping

private def quiet {n} : Schedule n := fun _ => none
private def silent {n} : PartialSends n := fun _ _ _ => false
private def mixed {n} (p : Fin n) : Nat := if p.val = 0 then 1 else 0

private def firstThrough {n} (x : Fin n → Nat) (s : Schedule n) (g : PartialSends n)
    (default f last : Nat) (q : Fin n) : Option Nat :=
  (List.range (last + 1)).find? fun r => (event x s g default f r q).isSome

-- Self has no sender slot. Even a present packet with an empty payload counts
-- as an arrival. Flipping the self slot leaves the measure unchanged.
private def ports (self : Option (List Nat)) (p : Fin 3) : Option (List Nat) :=
  if p = 0 then self else if p = 1 then some [] else none

#guard missingSenders 0 (ports none) == [2]
#guard missingCount 0 (ports (some [7])) == 1
#guard localCandidate 99 4 2 0 [7] (ports none) == none
#guard localCandidate 99 4 3 0 [7] (ports none) == some 7

-- Failure-free executions. A singleton population falls back at 1 with f = 0.
-- With f = 2 every peer arrives and all three processes first decide at 2.
#guard (List.range 3).map (fun r => observe (fun _ : Fin 1 => 7) quiet silent 99 0 r 0) ==
  [none, some 7, some 7]
#guard (List.finRange 3).map (firstThrough mixed quiet silent 99 2 3) == [some 2, some 2, some 2]
#guard (List.range 4).map (fun r => observe mixed quiet silent 99 2 r (1 : Fin 3)) ==
  [none, none, some 99, some 99]
#guard inbox mixed quiet silent 2 (2 : Fin 3) 1 == some [0, 1]

-- The sole holder of 1 crashes in round 0 and sends only to process 1.
-- At boundary 1 process 2 still sees a singleton. The fallback in round 1
-- must use its newly received set even though its old set would select 0.
private def selective (p : Fin 3) : Option Nat := if p = 0 then some 0 else none
private def toOne : PartialSends 3 := fun _ _ q => q == 1

#guard run mixed selective toOne 1 1 == [0, 1] && run mixed selective toOne 1 2 == [0]
#guard missingSenders 1 (inbox mixed selective toOne 0 1) == []
#guard missingSenders 2 (inbox mixed selective toOne 0 2) == [0]
#guard event mixed selective toOne 99 1 1 1 == none && event mixed selective toOne 99 1 1 2 == none
#guard missingCount 2 (inbox mixed selective toOne 1 2) == 1
#guard run mixed selective toOne 2 2 == [0, 1] && event mixed selective toOne 99 1 2 2 == some 99
#guard (List.finRange 3).map (observe mixed selective toOne 99 1 2) == [none, some 99, some 99]

-- Round 0 is clean. Process 0 stops during round 1 and sends only to 1.
-- Process 1 decides at 2, then stops during round 2 and sends only to 2.
-- The three holders first decide at three different completed boundaries.
private def staged (p : Fin 4) : Option Nat :=
  if p = 0 then some 1 else if p = 1 then some 2 else none

private def relays : PartialSends 4 := fun _ p q => (p == 0 && q == 1) || (p == 1 && q == 2)

#guard events staged == [1, 2]
#guard (List.finRange 4).map (firstThrough mixed staged relays 99 3 4) ==
  [none, some 2, some 3, some 4]
#guard missingSenders 1 (inbox mixed staged relays 1 1) == []
#guard missingSenders 2 (inbox mixed staged relays 1 2) == [0]
#guard missingSenders 2 (inbox mixed staged relays 2 2) == [0]
#guard missingSenders 3 (inbox mixed staged relays 2 3) == [0, 1]
#guard (List.finRange 4).map (observe mixed staged relays 99 3 2) == [none, some 99, none, none]
#guard (List.finRange 4).map (observe mixed staged relays 99 3 3) == [none, some 99, some 99, none]
#guard (List.finRange 4).map (observe mixed staged relays 99 3 4) == [none, some 99, some 99, some 99]
#guard inbox mixed staged relays 2 2 1 == some [0, 1] && inbox mixed staged relays 3 2 1 == none
#guard !live staged 4 1 && event mixed staged relays 99 3 4 1 == none
#guard (List.finRange 4).map (observe (fun _ => 7) staged relays 99 3 4) ==
  [none, some 7, some 7, some 7]

example (v : Nat) : v ∈ run mixed staged relays 2 1 ↔ v ∈ run mixed staged relays 4 3 :=
  membership_across_times mixed staged relays (c := 0) (by decide) (by decide) (by decide)
    1 3 (by decide) (by decide) v

-- Two simultaneous crashes count as two processes. A future crash counts
-- toward d even while all of its sender slots are present.
private def simultaneous (p : Fin 4) : Option Nat := if p.val < 2 then some 0 else none
private def future (p : Fin 3) : Option Nat := if p = 0 then some 4 else none

#guard events simultaneous == [0, 0] && missingCount 3 (inbox mixed simultaneous silent 1 3) == 2
#guard (List.finRange 4).map (firstThrough mixed simultaneous silent 99 2 3) ==
  [none, none, some 3, some 3]
#guard observe mixed simultaneous silent 99 2 3 3 == some 0
#guard events future == [4] && missingCount 1 (inbox mixed future silent 1 1) == 0
#guard firstThrough mixed future silent 99 2 3 0 == some 2
#guard inbox mixed future silent 2 1 0 == some [1, 0]

#print axioms event_succ_iff
#print axioms mem_missingSenders
#print axioms missingCount_le_failures
#print axioms earlier_crash_missing
#print axioms clean_before_of_missing
#print axioms after_clean_union
#print axioms membership_across_times
#print axioms event_after_clean
#print axioms event_agreement
#print axioms observation_none_iff
#print axioms first_event_of_observe
#print axioms observation_irrevocable
#print axioms agreement
#print axioms unanimous_validity
#print axioms event_at_deadline
#print axioms termination
#print axioms termination_positive
#print axioms zero_crash_decision
#print axioms early_stopping_consensus

end EarlyStoppingChecks

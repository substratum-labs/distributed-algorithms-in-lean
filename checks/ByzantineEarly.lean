import DistributedAlgorithms.ByzantineEarly

open DistributedAlgorithms.ByzantineEarly

private def silent : Ports n V where
  firstWire := fun _ _ => none
  secondWire := fun _ _ => none
  thirdWire := fun _ _ => ⟨none, none⟩

#guard (List.range 6).map (fun p => (cyclicKing 4 p).val) == [0, 1, 2, 3, 0, 1]

-- Even with nobody faulty, a two-against-two split takes two phases.
private def mixed : Execution 4 Nat where
  input := fun s => if s.val < 2 then 0 else 1
  good := fun _ => true
  fallback := 2
  ports := fun _ => silent

private def splitPhase := phaseAt mixed 1 0
#guard List.ofFn splitPhase.candidate == [none, none, none, none]
#guard List.ofFn splitPhase.vote == [false, false, false, false]
#guard splitPhase.plurality 0 == none && splitPhase.kingMessage 1 == 2
#guard List.ofFn splitPhase.nextValue == [2, 2, 2, 2]
#guard (List.range 7).map (fun t => decision mixed 1 t 0) ==
  [none, none, none, none, none, none, some 2]

-- Sender 0 is the faulty king. Only three equal reports meet the first two
-- thresholds. Its last broadcast has different flags and proposals at 1 and 2
-- and is completely missing at 3.
private def equivocation : Ports 4 Nat where
  firstWire := fun q _ => if q.val < 3 then some (some 0) else some none
  secondWire := fun q _ => if q.val < 3 then some (some 0) else none
  thirdWire := fun q _ =>
    if q.val == 1 then ⟨some true, some 1⟩
    else if q.val == 2 then ⟨some false, some 3⟩ else ⟨none, none⟩

private def faultyKing : Execution 4 Nat where
  input := fun s => if s.val == 3 then 1 else 0
  good := fun s => s.val != 0
  fallback := 2
  ports := fun p => if p == 0 then equivocation else silent

private def first := phaseAt faultyKing 1 0
#guard List.ofFn (first.firstRow 1) == [some 0, some 0, some 0, some 1]
#guard List.ofFn (first.firstRow 3) == [none, some 0, some 0, some 1]
#guard [first.candidate 1, first.candidate 2, first.candidate 3] == [some 0, some 0, none]
#guard List.ofFn (first.secondRow 1) == [some 0, some 0, some 0, none]
#guard List.ofFn (first.secondRow 3) == [none, some 0, some 0, none]
#guard [first.vote 1, first.vote 2, first.vote 3] == [true, true, false]
#guard [first.plurality 1, first.plurality 2, first.plurality 3] == [some 0, some 0, some 0]
#guard first.thirdRow 1 0 == ⟨some true, some 1⟩ && first.thirdRow 2 0 == ⟨some false, some 3⟩
#guard first.thirdRow 3 0 == ⟨none, none⟩
#guard List.ofFn (first.flag 1) == [true, true, true, false]
#guard List.ofFn (first.flag 3) == [false, true, true, false]
#guard [first.flagCount 1, first.flagCount 2, first.flagCount 3] == [3, 2, 2]
#guard [first.kingMessage 1, first.kingMessage 2, first.kingMessage 3] == [1, 3, 2]
#guard [first.nextValue 1, first.nextValue 2, first.nextValue 3] == [0, 0, 0]
#guard [first.event 1, first.event 2, first.event 3] == [some 0, none, none]

-- At the end of round 3 only process 1 has decided. Its contributions in all
-- three rounds of phase 1 let its peers decide at the end of physical round 6.
private def afterFirst := step faultyKing 1 0 (initial faultyKing)
private def second := phase faultyKing 1 1 afterFirst
#guard afterFirst[1] == ⟨0, some 0⟩ && afterFirst[2] == ⟨0, none⟩
#guard [second.flagCount 1, second.flagCount 2, second.flagCount 3] == [3, 3, 3]
#guard second.king == 1 && second.firstRow 2 1 == some 0 && second.secondRow 2 1 == some 0
#guard second.thirdRow 2 1 == ⟨some true, some 0⟩ && second.flagCount 2 == 3
#guard (step faultyKing 1 1 afterFirst)[2] == ⟨0, some 0⟩

/-- Decision registers of good receivers 1, 2 and 3 after `t` physical rounds
in the equivocating-king example. -/
def DistributedAlgorithms.ByzantineEarly.Examples.goodDecisions (t : Nat) : List (Option Nat) :=
  [decision faultyKing 1 t 1, decision faultyKing 1 t 2, decision faultyKing 1 t 3]

#guard (List.range 8).map Examples.goodDecisions ==
  [[none, none, none], [none, none, none], [none, none, none],
   [some 0, none, none], [some 0, none, none], [some 0, none, none],
   [some 0, some 0, some 0], [some 0, some 0, some 0]]

-- A single good true voter forces a common plurality. Exactly two flags are
-- enough to retain it. With one flag even the true voter follows the king.
private def oneVoter : Execution 4 Nat := { faultyKing with
  ports := fun _ => { equivocation with
    firstWire := fun q _ => some (some (if q.val == 3 then 1 else 0))
    secondWire := fun q _ => if q.val == 1 then some (some 0)
      else if q.val == 2 then some (some 1) else none
    thirdWire := fun q _ =>
      if q.val == 2 then ⟨some true, some 1⟩
      else if q.val == 1 then ⟨none, some 1⟩ else ⟨none, none⟩ } }

private def boundary := phaseAt oneVoter 1 0
#guard boundary.firstRow 1 0 == some 0 && boundary.firstRow 3 0 == some 1
#guard [boundary.secondRow 1 0, boundary.secondRow 2 0, boundary.secondRow 3 0] ==
  [some 0, some 1, none]
#guard [boundary.vote 1, boundary.vote 2, boundary.vote 3] == [true, false, false]
#guard [boundary.flagCount 1, boundary.flagCount 2, boundary.flagCount 3] == [1, 2, 1]
#guard [boundary.proposal 1, boundary.proposal 2, boundary.proposal 3] == [0, 0, 0]
#guard [boundary.nextValue 1, boundary.nextValue 2, boundary.nextValue 3] == [1, 0, 2]
#guard [boundary.event 1, boundary.event 2, boundary.event 3] == [none, none, none]

-- The faulty king may also send a flag without a proposal.
private def flagOnly : Phase 4 Nat := { boundary with thirdWire := fun _ _ => ⟨some true, none⟩ }
#guard flagOnly.flag 1 0 && flagOnly.kingMessage 1 == 2 && flagOnly.nextValue 1 == 0

-- In the unmodified run phase 1 has an honest king but no true voters.
-- The unanimous phase 2 reaches the nine-round deadline exactly.
#guard (phaseAt oneVoter 1 1).king == 1 && (phaseAt oneVoter 1 1).honestTrue == 0
#guard [decision oneVoter 1 8 1, decision oneVoter 1 8 2, decision oneVoter 1 8 3] ==
  [none, none, none]
#guard [decision oneVoter 1 9 1, decision oneVoter 1 9 2, decision oneVoter 1 9 3] ==
  [some 0, some 0, some 0]

-- Here d = 1 < f = 2. The honest king sees a different plurality from its
-- peers. A spurious nonking proposal cannot redirect any receiver.
private def spareBudget : Execution 7 Nat where
  input := fun s => if s.val < 3 then 0 else 1
  good := fun s => s.val != 6
  fallback := 2
  ports := fun _ => { silent with
    secondWire := fun q _ => if q.val == 0 then some (some 1)
      else if q.val == 1 then some (some 0) else none
    thirdWire := fun _ _ => ⟨some true, some 8⟩ }

private def spare := phaseAt spareBudget 2 0
#guard faultCount spareBudget.good == 1
#guard [spare.plurality 0, spare.plurality 1, spare.plurality 2] == [some 1, some 0, none]
#guard spare.thirdRow 1 6 == ⟨some true, some 8⟩ && spare.kingMessage 1 == 1
#guard spare.flagCount 1 == 1 && spare.nextValue 1 == 1 && spare.event 1 == none
#guard decision spareBudget 2 6 2 == some 1

-- Two conflicting second-round reports tie. Sender order puts 8 before 7.
private def tied : Execution 7 Nat := { spareBudget with
  good := fun s => s.val < 5
  ports := fun _ => { silent with
    secondWire := fun _ s => some (some (if s.val == 5 then 8 else 7)) } }
private def tie := phaseAt tied 2 0
#guard List.ofFn (tie.secondRow 0) == [none, none, none, none, none, some 8, some 7]
#guard tie.plurality 0 == some 8 && tie.nextValue 1 == 8

-- A null value in the value type is distinguishable from an empty register.
private def singleton : Execution 1 (Option Nat) where
  input := fun _ => none
  good := fun _ => true
  fallback := some 2
  ports := fun _ => silent

example : (phaseAt singleton 0 0).plurality 0 = some none := by decide
example : decision singleton 0 2 0 = none ∧ decision singleton 0 3 0 = some none := by decide

-- Exercise the latch with an arbitrary prior register and a different event.
-- The new estimate still participates in the next phase.
example : (step singleton 0 0 #v[⟨none, some (some 1)⟩])[0] = ⟨none, some (some 1)⟩ := by decide

#print axioms DistributedAlgorithms.QuorumReduction.unanimous_vote_plurality
#print axioms first_kings_distinct
#print axioms first_good_king
#print axioms Phase.broadcast_independent
#print axioms Phase.flag_of_good
#print axioms Phase.kingMessage_of_good
#print axioms Phase.event_eq_some
#print axioms Phase.flagCount_bounds
#print axioms Phase.good_voter_of_flags
#print axioms Phase.strong_flags
#print axioms Phase.honest_king_aligns
#print axioms Phase.event_aligns
#print axioms Phase.unanimous
#print axioms run_estimate_succ
#print axioms run_decision_succ
#print axioms first_event_of_decision
#print axioms decision_permanent
#print axioms estimates_of_decision
#print axioms agreement
#print axioms decided_after_unanimous
#print axioms honest_unanimity
#print axioms validity
#print axioms early_decision
#print axioms positive_fault_bound
#print axioms fault_free_bound

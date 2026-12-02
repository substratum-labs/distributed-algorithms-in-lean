import DistributedAlgorithms.ByzantineLower

open DistributedAlgorithms.ByzantineLower

/- The payload remembers the original input and the actual last self inbox.
All three port positions, both identities, the old state, and the round affect
the next code. Swapped ports, broadcast sends, reset clocks, or an external
self transcript therefore change these computed states. This is a fixture,
not a purported consensus solution. -/
private structure FixtureState where
  input : Bool
  code : Nat
  selfSeen : Option Nat
  deriving DecidableEq, Repr

private def fixture : Protocol 3 FixtureState Nat where
  init p bit := ⟨bit, 10 * p.val + (if bit then 7 else 2), none⟩
  send p q t s :=
    if (p.val + 2 * q.val + t) % 4 = 0 then none
    else some (100 * p.val + 10 * q.val + 3 * t + s.code)
  next p t s inbox :=
    ⟨s.input, s.code + 100 * p.val + 10 * t +
      (inbox 0).getD 1 + 2 * (inbox 1).getD 2 + 3 * (inbox 2).getD 3,
      inbox p⟩
  decide p t s :=
    if (if p = 2 then 2 else if p = 0 then 4 else 3) ≤ t then some s.input else none

-- The explicit six-port routing table, including the six local self slots.
example : (List.finRange 6).map (fun c =>
    ((neighbor c 0).val, (neighbor c 1).val, (neighbor c 2).val)) =
    [(0, 1, 5), (0, 1, 2), (3, 1, 2), (3, 4, 2), (3, 4, 5), (0, 4, 5)] := by decide

-- Literal states were computed independently from the explicit routing table.
example : (List.finRange 6).map (fun c => (cycleState fixture 1 c).code) =
    [908, 377, 1213, 908, 397, 1243] := by decide
example : (List.finRange 6).map (fun c => (cycleState fixture 2 c).code) =
    [7127, 5690, 7662, 7077, 5800, 7822] := by decide
example : (List.finRange 6).map (fun c => (cycleState fixture 4 c).code) =
    [133600, 229974, 133455, 132550, 233814, 135055] := by decide

-- Direct reduction of both actual good states in each of the three runs,
-- at every boundary 0..4; no simulation theorem supplies these equalities.
example : ∀ t : Fin 5,
    state fixture (pairRun fixture .zero) t.val 1 = cycleState fixture t.val 1 ∧
    state fixture (pairRun fixture .zero) t.val 2 = cycleState fixture t.val 2 := by decide
example : ∀ t : Fin 5,
    state fixture (pairRun fixture .one) t.val 0 = cycleState fixture t.val 3 ∧
    state fixture (pairRun fixture .one) t.val 1 = cycleState fixture t.val 4 := by decide
example : ∀ t : Fin 5,
    state fixture (pairRun fixture .seam) t.val 2 = cycleState fixture t.val 2 ∧
    state fixture (pairRun fixture .seam) t.val 0 = cycleState fixture t.val 3 := by decide

-- Check actual states against literal data as well as against the cycle.
example : (List.finRange 3).map (fun p => (state fixture (pairRun fixture .seam) 4 p).code) =
    [132550, 230139, 133455] := by decide

-- Faulty ports equivocate, and can omit a message to just one recipient.
example : (pairRun fixture .zero).faultyWire 0 0 1 = some 12 ∧
    (pairRun fixture .zero).faultyWire 0 0 2 = none := by decide
example : (pairRun fixture .seam).faultyWire 2 1 0 = some 5906 ∧
    (pairRun fixture .seam).faultyWire 2 1 2 = some 5816 := by decide

-- A local self send must ignore even an adversarial self transcript.
private def poisonedSelf : Run 3 Nat where
  input := fun _ => false
  good := fun _ => false
  faultyWire := fun _ _ _ => some 999999

example : inbox fixture poisonedSelf 0 (state fixture poisonedSelf 0) 1 1 = some 122 ∧
    inbox fixture poisonedSelf 0 (state fixture poisonedSelf 0) 1 0 = some 999999 := by decide
example : inbox fixture poisonedSelf 0 (state fixture poisonedSelf 0) 0 0 = none := by decide
example : (cycleState fixture 1 1).selfSeen = some 122 ∧
    (cycleState fixture 2 1).selfSeen = none := by decide

-- Actual decisions occur at unequal times: C0 at 2, A1 at 4. They transfer
-- to the seam at precisely those times, including their earlier absences.
example : observe fixture (pairRun fixture .zero) 1 2 = none ∧
    observe fixture (pairRun fixture .zero) 2 2 = some false ∧
    observe fixture (pairRun fixture .one) 3 0 = none ∧
    observe fixture (pairRun fixture .one) 4 0 = some true := by decide
example : observe fixture (pairRun fixture .seam) 1 2 = none ∧
    observe fixture (pairRun fixture .seam) 2 2 = some false ∧
    observe fixture (pairRun fixture .seam) 3 0 = none ∧
    observe fixture (pairRun fixture .seam) 4 0 = some true := by decide

-- Universally quantified result: no finite-state or message restriction.
example {S : Type u} {M : Type v} (P : Protocol 3 S M) : ¬ Solves P 1 :=
  no_three_process_protocol P

#print axioms local_neighbor_simulation
#print axioms pair_state
#print axioms pair_observe
#print axioms no_three_process_protocol

import DistributedAlgorithms.SourceSignedEIG

/-!
# Finite source-signed EIG executions

Lynch, *Distributed Algorithms* (Morgan Kaufmann, 1996), §§6.2.3–4, printed
pp. 115–116, Exercise 6.16. Chapter 6 ·
[English](../docs/chapter-06.en.md#section-6-5).

The numeric fixtures use domain 16. Labels in the examples read from the root
towards the physical port.

-/

namespace DistributedAlgorithms.SourceSignedEIG.Examples

/-- Construct a candidate with a chronological wire label. -/
def record {n : Nat} (v : Nat) (label : List (Fin n)) (domain : Nat := 16) : Report n Nat :=
  ⟨⟨domain, v⟩, label.reverse⟩

/-- Rows for comparing the exact ordered labels and values in a layer or send. -/
def rows {n : Nat} (xs : List (Report n Nat)) : List (List Nat × Nat) :=
  xs.map fun c => (c.label.map Fin.val, c.source.value)

/-- Every stock has sole value 7. Port 0 sends only to 1 in round one,
then only to 2 in round two, enclosing an authentic round-one signature. -/
def unanimous : Execution 3 Nat where
  domain := 16
  f := 1
  default := 0
  good := fun p => p != 0
  input := fun _ => 7
  faultyStock := fun _ => [7, 7]
  traffic := fun round p q =>
    if round = 1 ∧ p = 0 ∧ q = 1 then [none, some (record 7 [0]), some (record 7 [0])]
    else if round = 2 ∧ p = 0 ∧ q = 2 then [some (record 7 [1, 0])]
    else []
  faultyObserve := fun t _ => if t = 0 then some 99 else none

/-- The last authentic record includes the receiver's own earlier signature.
Other entries test order, timing, source evidence and unforgeability. -/
def replayBundle : Bundle 4 Nat :=
  [none, some (record 9 [0, 1, 1]), some (record 13 [0, 1]),
   some (record 11 [0, 2, 1]), some (record 9 [0, 2, 1] 17),
   some (record 9 [0, 2, 1]), some (record 9 [0, 2, 1])]

/-- Two of four processes are honest. Both start at 7 and all stocks contain 7.
Port 0 equivocates between receivers and includes conflicting candidates for
one label. The value 13 reaches only receiver 2 on the all-faulty path [0,1].
By then both optimized senders have already selected their first conflict. -/
def equivocation : Execution 4 Nat where
  domain := 16
  f := 2
  default := 0
  good := fun p => 2 ≤ p.val
  input := fun _ => 7
  faultyStock := fun p => if p = 0 then [7, 9, 11, 13, 15] else [7]
  traffic := fun round p q =>
    if round = 1 ∧ p = 0 ∧ q = 2 then
      [none, some (record 19 [0]), some (record 9 [0]), some (record 11 [0]), some (record 9 [0])]
    else if round = 1 ∧ p = 0 ∧ q = 3 then [some (record 11 [0])]
    else if round = 1 ∧ p = 1 ∧ q = 2 then [some (record 15 [1])]
    else if round = 2 ∧ p = 1 ∧ q = 2 then [some (record 13 [0, 1])]
    else if round = 3 ∧ p = 0 ∧ q = 2 then [some (record 9 [1, 2, 0])]
    else if round = 3 ∧ p = 1 ∧ q = 2 then replayBundle
    else []

/-- Three of five processes are faulty. A second path for 7 in round two
leaves the optimized send available. Only 3 sees 9 in round three. Process 4
first sees 9 at the deadline. The two all-faulty paths tie in value, and
the first path in port 2's bundle supplies the selected child. -/
def lateRelease : Execution 5 Nat where
  domain := 16
  f := 3
  default := 0
  good := fun p => 3 ≤ p.val
  input := fun _ => 7
  faultyStock := fun p => if p = 0 then [7, 9] else []
  traffic := fun round p q =>
    if round = 1 ∧ p = 0 ∧ q = 3 then [some (record 7 [0])]
    else if round = 2 ∧ p = 1 ∧ q = 3 then [some (record 7 [0, 1])]
    else if round = 3 ∧ p = 2 ∧ q = 3 then [some (record 9 [1, 0, 2]), some (record 9 [0, 1, 2])]
    else []

/-- At f=n−1 the single honest participant still has a meaningful last
broadcast. An older honest root can also return through both faulty signers. -/
def oneHonest : Execution 3 Nat where
  domain := 16
  f := 2
  default := 0
  good := fun p => p == 2
  input := fun _ => 7
  faultyStock := fun p => if p = 1 then [9] else []
  traffic := fun round p q =>
    if round = 2 ∧ p = 0 ∧ q = 2 then [some (record 9 [1, 0])]
    else if round = 3 ∧ p = 0 ∧ q = 2 then [some (record 7 [2, 1, 0])]
    else []

/-- The two differing honest roots arrive at the round-one deadline. -/
def noFaults : Execution 2 Nat where
  domain := 16
  f := 0
  default := 0
  good := fun _ => true
  input := fun p => if p = 0 then 7 else 9
  faultyStock := fun _ => []
  traffic := fun _ _ _ => []

/-- The intersection of f=0 and f=n−1 has just the local self-delivery. -/
def solo : Execution 1 Nat where
  domain := 16
  f := 0
  default := 0
  good := fun _ => true
  input := fun _ => 7
  faultyStock := fun _ => []
  traffic := fun _ _ _ => []

end DistributedAlgorithms.SourceSignedEIG.Examples

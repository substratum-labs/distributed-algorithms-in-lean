import DistributedAlgorithms.StoppingRounds

open DistributedAlgorithms.StoppingRounds
open DistributedAlgorithms.StoppingConsensus (Schedule PartialSends live)

namespace StoppingRoundsTrace

def probe (n : Nat) : Program n Nat Nat where
  init p bit := 3 * p.val + (if bit then 7 else 2)
  send t p q x :=
    if (x + p.val + 2*q.val + t) % 5 = 0 then none
    else some ((x + 3*p.val + q.val + 2*t) % 29)
  next t q x inbox :=
    let weight (p : Fin n) := match inbox p with
      | some m => (p.val + 1) * (m + 1)
      | none => 0
    (3*x + q.val + t + ((List.finRange n).map weight).sum) % 97
  decide t q x := if (x + t + q.val) % 4 = 0 then some (x % 3 == 0) else none

def stops (n c : Nat) (p : Fin n) : Option Nat :=
  match c with
  | 1 | 2 | 3 => if p.val = 0 then some 0 else none
  | 4 | 6 | 7 => if p.val = 0 then some 0 else if p.val = 1 then some 1 else none
  | 5 => if p.val + 1 = n then some 1 else none
  | 8 => if p.val < 2 then some 0 else none
  | 9 => if p.val = 0 then some 2 else none
  | _ => none

/-- Only evaluated by the gate for the sender's actual stopping transition. -/
def masks {n : Nat} (c : Nat) : PartialSends n := fun _ p q =>
  match c with
  | 2 => true
  | 3 => q.val == 1
  | 4 => if p.val = 0 then q.val == 1 else q.val == 2
  | 5 => q.val % 2 == 0
  | 7 => p.val == 0 && q.val == 1
  | 8 => if p.val = 0 then q.val == 2 else q.val % 2 == 0
  | _ => false

def rows (n seed c : Nat) : IO Unit := do
  let e : Execution n := ⟨fun q => seed.testBit q.val, stops n c, masks c⟩
  for t in List.range 4 do
    let boundary := run (probe n) e t
    for q in List.finRange n do
      let storage := boundary q
      let alive := (live e.stop t q).toNat
      let seen := match storage.seen with
        | none => 0
        | some false => 1
        | some true => 2
      IO.println s!"{n},{seed},{c},{t},{q.val},{alive},{storage.state},{seen}"

end StoppingRoundsTrace

def main : IO Unit := do
  for n in [2, 3, 4] do
    for seed in [0, 1, 2, 5, 15] do
      for c in List.range 10 do
        StoppingRoundsTrace.rows n seed c

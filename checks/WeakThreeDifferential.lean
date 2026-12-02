import DistributedAlgorithms.WeakThree

open DistributedAlgorithms.ByzantineLower (Protocol state)
open DistributedAlgorithms.WeakThree

private def fixture : Protocol 3 Nat Nat where
  init p b := 2*p.val + b.toNat
  send p q t old := if (p.val + 2*q.val + t + old) % 5 = 0 then none
    else some ((2*old + 3*p.val + q.val + t) % 11)
  next p t old received :=
    let weighted := ((List.finRange 3).map fun q =>
      (q.val + 1) * ((received q).map Nat.succ).getD 0).sum
    (3*old + 2*p.val + t + weighted) % 17
  decide p t old := if (t + p.val) % 3 = 1 then some (decide ((old + p.val) % 2 = 1)) else none

private def encode : Option Bool → Int
  | none => -1
  | some b => b.toNat

def main : IO Unit := do
  for k in [1, 2, 3] do
    let a := ringInput k
    for t in [:5] do
      for i in [:6*k] do
        let x : Int := i
        let r := pairRun fixture a x
        let row : List Int := [k, t, i, Int.ofNat (cycleState fixture a t x),
          Int.ofNat (cycleState fixture a t (x+1)),
          encode (cycleObserve fixture a t x), encode (cycleObserve fixture a t (x+1)),
          Int.ofNat (state fixture r t (role x)), Int.ofNat (state fixture r t (role (x+1)))]
        IO.println row

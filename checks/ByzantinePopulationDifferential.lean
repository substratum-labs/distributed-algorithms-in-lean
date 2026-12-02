import DistributedAlgorithms.ByzantinePopulation
open DistributedAlgorithms.ByzantineLower DistributedAlgorithms.ByzantinePopulation

private def fixture (n seed : Nat) : Protocol n Nat Nat where
  init p bit := 10*p.val + if bit then 7 else 2
  send p q t old := if (p.val+2*q.val+t+seed)%4=0 then none
    else some (100*p.val+10*q.val+3*t+old)
  next p t old received :=
    (3*old+11*p.val+7*t+
      ((List.finRange n).map fun q => (q.val+1)*(received q).getD (q.val+1)).sum)%997
  decide p t old := if p.val%3+1≤t then some (old%2==0) else none

private def scenario (n seed bad : Nat) : Run 3 (Matrix n Nat) where
  input b := seed.testBit b.val
  good b := b.val != bad
  faultyWire t b c := if (t+b.val+2*c.val+seed)%5=0 then none else
    some fun p q => if (3*t+b.val+c.val+p.val+q.val+seed)%3=0 then none
      else some (10000+100*t+10*p.val+q.val+seed)

private def bitMask {n : Nat} (bits : Fin n → Bool) : Nat :=
  ((List.finRange n).map fun p => if bits p then 2 ^ p.val else 0).sum

private def decisionCode : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def weakBoundaries : IO Unit := do
  for n in [3, 4, 5, 6, 7] do
    if hn : 3 ≤ n then
      for seed in [:8] do
        for bad in [:4] do
          let P := fixture n seed
          let r := scenario n seed bad
          let lifted := liftRun r
          let premises := [bitMask lifted.good, bitMask lifted.input, faultCount lifted,
            ((List.finRange n).all lifted.good).toNat,
            ((List.finRange n).all fun p => !lifted.input p).toNat,
            ((List.finRange n).all lifted.input).toNat]
          for t in [:4] do
            let original := (List.finRange 3).map fun b =>
              decisionCode (observe P lifted t (representative hn b))
            let compiled := (List.finRange 3).map fun b =>
              decisionCode (observe (compile P hn) r t b)
            let fields := [n, seed, bad, t] ++ premises ++ original ++ compiled
            IO.println (String.intercalate "," (fields.map toString))

def main (args : List String) : IO Unit := do
  if args == ["--weak"] then
    return ← weakBoundaries
  for n in [3,4,5,7] do
    if hn : 3≤n then
      for seed in [:4] do
        for bad in [:4] do
          let P := fixture n seed
          let r := scenario n seed bad
          for t in [:4] do
            let original := (List.finRange n).map (state P (liftRun r) t)
            let compiled := (List.finRange n).map fun p =>
              state (compile P hn) r t (block p) p
            IO.println (String.intercalate "," (([n,seed,bad,t]++original++compiled).map toString))

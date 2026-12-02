import DistributedAlgorithms.PathTransmission
open DistributedAlgorithms.PathTransmission

private def mixed : Config 5 1 :=
  ⟨0,4,(fun p q => decide (p≠q)),fun i =>
    if i=0 then [0,4] else if i=1 then [0,1,4] else [0,2,3,4]⟩
private def brokenEdge : Config 5 1 :=
  { mixed with edge := fun p q => decide (p≠q ∧ ¬(p=1 ∧ q=4)) }
private def equalPaths : Config 5 1 :=
  ⟨0,4,(fun p q => decide (p≠q)),fun i =>
    if i=0 then [0,1,4] else if i=1 then [0,2,4] else [0,3,4]⟩
private def shared : Config 5 1 :=
  ⟨0,4,(fun p q => decide (p≠q)),fun i =>
    if i=0 then [0,1,4] else if i=1 then [0,1,2,4] else [0,3,4]⟩
private def chain : Config 4 0 := ⟨0,3,(fun p q => decide (p≠q)),fun _ => [0,1,2,3]⟩
private def cyclic : Config 4 0 := ⟨0,3,(fun p q => decide (p≠q)),fun _ => [0,1,2,1,3]⟩
private def repeatedDirect : Config 2 1 := ⟨0,1,(fun p q => decide (p≠q)),fun _ => [0,1]⟩

private def adversary (n f bad seed : Nat) : Environment n Nat where
  good p := p.val != bad
  faulty r p q := [⟨2*f+7,100+seed⟩] ++ (List.range (2*f+2)).flatMap fun tag =>
    if (seed+3*r+5*p.val+7*q.val+tag)%4<2 then
      let value := (seed+r+tag+q.val)%11
      [⟨tag,value⟩,⟨tag,30+value⟩]
    else []

private def encode : Option Nat → Nat
  | none => 0
  | some x => x+1

private def sample {n f : Nat} (id : Nat) (c : Config n f) (bads : List Nat) : IO Unit := do
  let flags := [(decide (Valid c)).toNat,(decide (InternallyDisjoint c)).toNat,
    (decide (InjectivePaths c)).toNat]
  for seed in [:4] do
    for bad in bads do
      let e := adversary n f bad seed
      for inputCode in [0,1,8] do
        let input := if inputCode=0 then none else some (inputCode-1)
        for t in [:n+2] do
          let s := run c e input t
          let old := run c e input (t-1)
          let actual := (events c e t old).length
          let physical := ((List.finRange n).map fun p =>
            if e.good p then ((List.finRange n).map fun q =>
              if p≠q then (port c e t old p q).length else 0).sum else 0).sum
          let slots := (List.finRange n).flatMap fun p =>
            (List.finRange (2*f+1)).map fun i => encode (s p i)
          let result := [id,n,f,seed,bad,inputCode,t]++flags++
            [actual,physical,messages c e input t,encode (decode f (s c.destination))]++slots
          IO.println (String.intercalate "," (result.map toString))

def main : IO Unit := do
  sample 0 mixed [5,1,2]
  sample 1 equalPaths [5,1,2]
  sample 2 shared [5,1,2]
  sample 3 chain [4,1]
  sample 4 cyclic [4,1]
  sample 5 repeatedDirect [2,0]
  sample 6 brokenEdge [5,1,2]

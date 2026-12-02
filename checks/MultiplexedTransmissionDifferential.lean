import DistributedAlgorithms.MultiplexedTransmission
open DistributedAlgorithms MultiplexedTransmission

private def config (kind n f : Nat) : Config n f where
  edge p q :=
    if kind = 3 then p.val + 1 == q.val || q.val + 1 == p.val
    else if kind = 9 then (p.val + 1) % n == q.val
    else !(kind == 8 && p.val == 0 && q.val == 1)
  paths s d i :=
    if s = d then [s]
    else if kind = 3 then
      if s.val < d.val then (List.finRange n).filter fun v => decide (s.val ≤ v.val ∧ v.val ≤ d.val)
      else ((List.finRange n).filter fun v => decide (d.val ≤ v.val ∧ v.val ≤ s.val)).reverse
    else if kind = 9 then
      let around := (List.finRange n).drop s.val ++ (List.finRange n).take s.val
      around.takeWhile (fun v => v != d) ++ [d]
    else if f = 0 ∨ i.val = 0 then [s,d]
    else
      let others := (List.finRange n).filter fun v => v != s && v != d
      if i.val = 1 ∨ kind = 6 then [s,others.getD 0 s,d]
      else if kind = 7 then [s,others.getD 0 s,others.getD 1 s,others.getD 0 s,d]
      else [s] ++ others.drop 1 ++ [d]

private def input (seed mode : Nat) (s d : Fin n) : Option Nat :=
  if mode = 0 ∨ (mode = 1 ∧ (seed+7*s.val+11*d.val)%4=0) then none
  else some ((13*s.val+5*d.val+seed)%17)

private def badPackets (n f seed r p q : Nat) : List (Packet Nat) :=
  if seed = 0 then [] else
  [⟨n+1,n+2,2*f+4,999⟩] ++
    (List.range (n+1)).flatMap fun s => (List.range (n+1)).flatMap fun d =>
      (List.range (2*f+2)).flatMap fun i =>
        if (seed+2*r+3*p+5*q+7*s+11*d+13*i)%5<2 then
          let value := (seed+r+p+3*q+5*s+7*d+i)%23
          [⟨s,d,i,value⟩,⟨s,d,i,value+100⟩]
        else []

private def environment (n f seed bad : Nat) : Environment n Nat where
  good p := decide (p.val ≠ bad)
  faulty r p q := badPackets n f seed r p.val q.val

private def encode : Option Nat → Nat | none => 0 | some v => v+1

def main : IO Unit := do
  let shapes := [(0,0),(1,0),(2,0),(3,0),(4,1),(5,1),(4,1),(4,1),(4,1),(3,0)]
  for kind in [:shapes.length] do
    let (n,f) := shapes[kind]!
    let c := config kind n f
    for seed in [0,1] do
      for bad in (if n<2 then [n] else [n,1]) do
        for mode in [0,1,2] do
          let e := environment n f seed bad
          let source := input seed mode
          let mut cumulative := 0
          for r in [:n+3] do
            let old := run c e source (r-1)
            let current := run c e source r
            let counts := (List.finRange n).flatMap fun p => (List.finRange n).map fun q =>
              if e.good p then (port c e r old p q).length else 0
            let sent := counts.sum
            cumulative := cumulative + sent
            let slots := (List.finRange n).flatMap fun v => (List.finRange n).flatMap fun s =>
              (List.finRange n).flatMap fun d => (List.finRange (2*f+1)).map fun i => encode (current v s d i)
            let decoded := (List.finRange n).flatMap fun s => (List.finRange n).map fun d =>
              encode (PathTransmission.decode f (current d s d))
            IO.println (String.intercalate "," (([kind,n,f,seed,bad,mode,r,sent,cumulative] ++ slots ++ counts ++ decoded ++ [roundMessages c e r old, messages c e source r]).map toString))

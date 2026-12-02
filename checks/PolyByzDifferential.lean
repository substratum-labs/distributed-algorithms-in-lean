import DistributedAlgorithms.PolyByzEvaluation

open DistributedAlgorithms PolyByz ConsistentBroadcast

private def sampleNet (n m bits seed : Nat) : Network n where
  good p := decide (m ≤ p.val)
  input p := decide (m ≤ p.val) && bits.testBit (p.val-m)
  faulty t a q :=
    let init : List (Packet n Unit) := if t%2=1 ∧ (seed+3*q.val+5*a.val+7*t)%11<5
      then [.init ⟨a,t,()⟩] else []
    let echoes := (List.range t).flatMap fun r =>
      if r%2=1 then (List.finRange n).filterMap fun p =>
        if (seed+5*t+7*r+2*p.val+3*a.val+q.val)%13<6 then some (.echo ⟨p,r,()⟩) else none
      else []
    init ++ echoes

private def mask {n : Nat} (value : Fin n → Bool) :=
  (List.finRange n).foldl (fun z p => z + (if value p then 2^p.val else 0)) 0

private def sample (n f m bits seed : Nat) : IO Unit := do
  let w := sampleNet n m bits seed
  let ss := fastStages w f (f+1)
  let D := 2*(f+1)
  let honest := (List.finRange n).filter w.good
  for t in [1:D+1] do
    let table := fastKnowsTable w f ss t
    let out := mask fun p => ss.any (fun s => 2*s.1+1==t && s.2 p)
    let sources := honest.map (fun q => mask (lookup (lookup table q)))
    let cost := (ss.map (fun s => ((List.finRange n).map (fun p => fastTagCost (instanceFor w s p) f t)).sum)).sum
    let obs := honest.map (fun q => if t<D then 9 else
      (decide (2*f+1 ≤ count (lookup (lookup table q)))).toNat)
    IO.println (String.intercalate "," (([n,f,m,bits,seed,t,out,cost]++sources++obs).map toString))

def main (args : List String) : IO Unit := do
  let broad := args.contains "full"
  for (n,f,m) in [(1,0,0),(4,1,0),(4,1,1),(7,2,2)] do
    for b in [:2^(n-m)] do
      for seed in [:32] do
        if broad || (b+3*seed)%79==0 || (n==4 && m==1 && b==1 && seed==12) then sample n f m b seed

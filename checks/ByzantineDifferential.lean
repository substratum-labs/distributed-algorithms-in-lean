import DistributedAlgorithms.ByzantineWhole

open DistributedAlgorithms.ByzantineTree

-- Compare defaulted decisions to an independently parsed key list. The
-- reference checks length and multiplicity of each expected key.
private def referenceLookup {n : Nat} (h : Nat) (p : Fin n)
    (msg : Option (List (List (Fin n) × Option Nat))) (key : List (Fin n)) : Nat :=
  let keys := (DistributedAlgorithms.StoppingTree.paths n h).filter (fun k => p ∉ k)
  match msg with
  | none => 9
  | some entries =>
    if entries.length = keys.length ∧ ∀ k ∈ keys, (entries.filter (fun e => e.1 = k)).length = 1 then
      ((entries.lookup key).join).getD 9
    else 9
private def packet {n : Nat} (seed h : Nat) (q p : Fin n) : Option (List (List (Fin n) × Option Nat)) :=
  let keys := (DistributedAlgorithms.StoppingTree.paths n h).filter (fun k => p ∉ k)
  let entries := keys.map fun k => (k, if (seed + q.val + k.length) % 3 = 0 then none else some ((seed + p.val + q.val) % 3))
  match (seed + h + q.val + p.val) % 6 with
  | 0 => none
  | 1 => some entries.reverse
  | 2 => some (entries.drop 1)
  | 3 => some (entries ++ entries.take 1)
  | 4 => some (entries ++ [([p], some 2)])
  | _ => some entries
private def early (n faults seed : Nat) : Execution n Nat where
  input p := (seed + p.val * 2) % 3
  good p := p.val < n - faults
  fallback := 9
  faultyWire t q p l := [some (referenceLookup t p (packet seed t q p) l)]
private def compareRun (n f faults seed : Nat) : Bool :=
  (List.finRange (n-faults)).all fun i =>
    let q : Fin n := ⟨i.val, by omega⟩
    let x := fun p : Fin n => (seed + p.val * 2) % 3
    let good := fun p : Fin n => decide (p.val < n-faults)
    decide (wholeDecision 9 f x good (packet seed) q = decision (early n faults seed) f q)
#eval do
  for (n,f,faults) in [(4,1,0),(4,1,1),(7,2,2)] do
    for seed in List.range (if n = 7 then 1 else 48) do
      unless compareRun n f faults seed do
        throw (IO.userError s!"whole-packet differential mismatch: {n}, {f}, {faults}, {seed}")
  IO.println "97 Lean whole-packet schedule comparisons passed"

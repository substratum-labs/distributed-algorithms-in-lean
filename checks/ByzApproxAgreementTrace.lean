import DistributedAlgorithms.ByzApproxAgreement
import Lean.Data.Json

open DistributedAlgorithms.ByzApproxAgreement

private def payload (code : Nat) : List (Option Int) :=
  match code % 6 with
  | 0 => []
  | 1 => [none]
  | 2 => [some 90, some 90]
  | 3 => [some (-90)]
  | 4 => [some 90]
  | _ => [some 25]

private def scenario (n faults seed : Nat) : Execution n Int where
  input i := if seed < 2 then (10 : Int) * i.val else ((i.val + seed) % 3 : Nat)
  good p := (p.val + (if seed < 2 then 0 else seed)) % n < n - faults
  fallback := -40
  faultyInitial origin q :=
    if seed = 0 then [some 25]
    else if seed = 1 then [some (if q.val % 2 = 0 then -90 else 90)]
    else payload (seed + origin.val + q.val)
  faultyWire origin t q p stem :=
    payload (seed + origin.val + t + 2*q.val + p.val + (stem.map Fin.val).sum)

private def trace (n f faults seed : Nat) : IO Unit := do
  let e := scenario n faults seed
  for q in List.finRange n do
    if e.good q then
      let initial := (List.finRange n).map fun origin => initialValue e origin q
      let resolved := (List.finRange n).map fun origin => slotDecision e f origin q
      let seen := (List.range (f+4)).map fun t => observe e f t q
      IO.println (Lean.Json.mkObj [("case", Lean.toJson [n,f,faults,seed]),
        ("q", Lean.toJson q.val), ("initial", Lean.toJson initial),
        ("resolved", Lean.toJson resolved), ("decision", Lean.toJson (decision e f q)),
        ("observe", Lean.toJson seen)]).compress

def main : IO Unit := do
  for (n,f,faults) in [(1,0,0), (2,0,0), (3,0,0), (4,1,0), (4,1,1),
      (5,1,1), (6,1,1)] do
    for seed in List.range 8 do trace n f faults seed

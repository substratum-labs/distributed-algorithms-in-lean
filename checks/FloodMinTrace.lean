import DistributedAlgorithms.FloodMin
import Lean.Data.Json

/-! Each input line is [values, stops, fragments, f, k]. Each output line
contains every boundary through decision, including frozen local minima. -/
namespace FloodMinTrace

open Lean (Json toJson fromJson?)
open DistributedAlgorithms.FloodMin
open DistributedAlgorithms.StoppingConsensus (Schedule PartialSends live)

def rows (values : Array Nat) (s : Schedule values.size) (g : PartialSends values.size)
    (f k : Nat) : List Json :=
  let x := fun p : Fin values.size => values[p]
  let R := rounds f k
  let processes := List.finRange values.size
  (List.range (R+1)).map fun t =>
    let mask := ((processes.filter (live s t)).map fun p => 2^p.val).sum
    Json.arr #[toJson (run x s g R t).toArray, toJson mask, toJson (messages x s g R t),
      toJson (processes.map (decision x s g R t))]

def trace (line : String) : Except String Json := do
  let .arr #[xs, ss, gs, fs, ks] ← Json.parse line
    | throw "expected [values, stops, fragments, f, k]"
  let values : Array Nat ← fromJson? xs
  let stops : Array (Option Nat) ← fromJson? ss
  let fragments : Array Nat ← fromJson? gs
  let f : Nat ← fromJson? fs
  let k : Nat ← fromJson? ks
  if k = 0 then throw "k must be positive"
  if stops.size != values.size then throw "expected one stop time per process"
  if fragments.size != rounds f k then throw "expected one fragment mask per round"
  let s : Schedule values.size := fun p => stops[p.val]?.join
  let g : PartialSends values.size := fun t u v =>
    (fragments[t]?.getD 0).testBit (u.val * values.size + v.val)
  return toJson (rows values s g f k)

end FloodMinTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match FloodMinTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)

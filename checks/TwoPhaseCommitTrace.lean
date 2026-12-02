import DistributedAlgorithms.TwoPhaseCommit
import Lean.Data.Json

/-! Stream one execution per line. Each row contains the decisions already
recorded, the next transition's row-major packet matrix, and the sends so far. -/

namespace DistributedAlgorithms.TwoPhaseCommit.Trace

open Lean (Json fromJson? toJson)
open StoppingRounds (Execution)

private def execution (n yesMask crashCodes fragmentMask : Nat) : Execution n where
  input p := yesMask.testBit p.val
  stop p := match crashCodes / 4^p.val % 4 with
    | 0 => none
    | k+1 => some k
  fragment _ u v := fragmentMask.testBit (u.val * n + v.val)

private def code : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def row {n : Nat} (c : Fin n) (e : Execution n) (t : Nat) : Json :=
  let nodes := List.finRange n
  let states := nodes.map fun p => code (run c e t p).decision
  let packets := nodes.flatMap fun u => nodes.map fun v => code (packet c e t u v)
  Json.arr #[toJson states, toJson packets, toJson (messages c e t)]

def trace (line : String) : Except String Json := do
  let fields : List Nat ← fromJson? (← Json.parse line)
  let [n, coordinator, yesMask, crashCodes, fragmentMask] := fields
    | throw "expected five natural numbers"
  if n > 4 then throw "expected a network of at most four participants"
  if hc : coordinator < n then
    let e := execution n yesMask crashCodes fragmentMask
    return toJson ((List.range 4).map (row ⟨coordinator, hc⟩ e))
  else
    throw "coordinator outside the network"

end DistributedAlgorithms.TwoPhaseCommit.Trace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match DistributedAlgorithms.TwoPhaseCommit.Trace.trace line with
    | .ok rows => output.putStrLn rows.compress
    | .error reason => throw (IO.userError reason)

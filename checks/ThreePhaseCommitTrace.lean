import DistributedAlgorithms.ThreePhaseCommit
import Lean.Data.Json

/-! Stream [n, yesMask, crashCodes, fragmentMask]. Each boundary records
the current statuses, the next directed packets in sender-major order and
the cumulative number of nonempty slots strictly before this boundary. -/

namespace DistributedAlgorithms.ThreePhaseCommit.Trace

open Lean (Json fromJson? toJson)
open StoppingRounds (Execution)

def statusCode : Status → Nat
  | .uncertain => 0
  | .ready => 1
  | .abort => 2
  | .commit => 3

def wireCode : Option Message → Nat
  | none => 0
  | some (.vote false) => 1
  | some (.vote true) => 2
  | some (.report s) => 3 + statusCode s
  | some .announceReady => 7
  | some .announceAbort => 8
  | some .announceCommit => 9

def execution (n yesMask : Nat) (crashes : Vector Nat n) (fragmentMask : Nat) : Execution n where
  input p := yesMask.testBit p.val
  stop p := match crashes.get p with
    | 0 => none
    | k+1 => some k
  fragment _ u v := fragmentMask.testBit (u.val*n + v.val)

def row {n : Nat} (e : Execution n) (t : Nat) : Json :=
  let nodes := List.finRange n
  let states := nodes.map fun p => statusCode (state e t p)
  let packets := nodes.flatMap fun u => nodes.map fun v => wireCode (packet e t u v)
  Json.arr #[toJson states, toJson packets, toJson (messages e t)]

def trace (line : String) : Except String Json := do
  let .arr #[size, yes, stops, fragments] ← Json.parse line
    | throw "expected [n, yesMask, crashes, fragmentMask]"
  let n : Nat ← fromJson? size
  unless 1 ≤ n && n ≤ 4 do throw "expected one to four participants"
  let crashes : Array Nat ← fromJson? stops
  if h : crashes.size = n then
    let e := execution n (← fromJson? yes) ⟨crashes, h⟩ (← fromJson? fragments)
    return toJson ((List.range (3*n+2)).map (row e))
  else throw "expected one crash code per participant"

end DistributedAlgorithms.ThreePhaseCommit.Trace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match DistributedAlgorithms.ThreePhaseCommit.Trace.trace line with
    | .ok rows => output.putStrLn rows.compress
    | .error reason => throw (IO.userError reason)

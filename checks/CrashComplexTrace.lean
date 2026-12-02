import DistributedAlgorithms.CrashComplexCodes
import Mathlib.Data.Finset.Sort
import Lean.Data.Json

/-! Each input line is [n,presentMask,budget]. The old label at a present
identity is the identity itself, so the identity mask encodes the labeled inbox.
A zero mask marks a missing row. Every live receiver hears itself. -/
namespace CrashComplexTrace
open Lean (Json fromJson? toJson)
open DistributedAlgorithms.CrashComplexFillings

def masks {n} (c : Code n) : Array Nat := Array.ofFn fun p =>
  ((c p).getD ∅).sum fun u => 2 ^ u.val

def trace (line : String) : Except String Json := do
  let .arr #[jn, jp, jb] ← Json.parse line | throw "expected [n,presentMask,budget]"
  let n : Nat ← fromJson? jn
  let present : Nat ← fromJson? jp
  let budget : Nat ← fromJson? jb
  let P := Finset.univ.filter fun u : Fin n => present.testBit u.val
  return toJson (((codes P budget).image (fun c => (masks c).toList)).sort)

end CrashComplexTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match CrashComplexTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)

import DistributedAlgorithms.SetAgreementDecisions
import Lean.Data.Json

/-! One JSON array per line: [inputs, stops, fragment masks]. Rows include
both endpoints of the prefix. Each live result is [state, event, first event]. -/
namespace SetAgreementDecisionsTrace

open DistributedAlgorithms.GraphStopping (Protocol Execution)
open DistributedAlgorithms.SetAgreementDecisions
open Lean (Json fromJson? toJson)

def protocol (n : Nat) : Protocol n Nat Nat Nat where
  init _ x := x
  send u q t s := if (s + u.val + 2*q.val + t) % 4 = 0 then none
    else some ((s + 3*u.val + 5*q.val + t) % 17)
  next q t old inbox :=
    let incoming := (List.finRange n).map fun u =>
      (inbox u).elim 0 (fun msg => (u.val + 1) * (msg + 1))
    (2*old + q.val + t + incoming.sum) % 23
  decide q t s := if (q.val + t) % 3 = 0 then some ((s+t) % 7) else none

def row {n : Nat} (e : Execution n Nat) (t : Nat) :=
  Array.ofFn fun q => (histories e t q).map fun h =>
    #[some (decodeState (protocol n) t q h), decodeEvent (protocol n) t q h,
      decodeSeen (protocol n) t q h]

def trace (line : String) : Except String Json := do
  let .arr #[xs, ys, zs] ← Json.parse line | throw "expected [inputs, stops, fragments]"
  let inputs : Array Nat ← fromJson? xs
  let stops : Array (Option Nat) ← fromJson? ys
  let fragments : Array Nat ← fromJson? zs
  if h : stops.size = inputs.size then
    let e : Execution inputs.size Nat := {
      input := fun q => inputs[q]
      stop := fun q => stops[q.val]'(by rw [h]; exact q.isLt)
      fragment := fun t u q => (fragments[t]?.getD 0).testBit (u.val * inputs.size + q.val) }
    return toJson ((List.range (fragments.size + 1)).map (row e))
  else throw "expected one stop per input"

end SetAgreementDecisionsTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match SetAgreementDecisionsTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)

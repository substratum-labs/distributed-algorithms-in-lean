import DistributedAlgorithms.SetAgreementLowerBound
import Mathlib.Data.Finset.Sort
import Lean.Data.Json

/-! Export the multiset boundary of a chain and the full named views of one timed execution. -/
namespace SetAgreementLowerBoundTrace

open DistributedAlgorithms.GraphStopping (Execution)
open DistributedAlgorithms.SetAgreementDecisions
open Lean (Json fromJson? toJson)

def encode {n : Nat} : (t : Nat) → History n Nat t → Json
  | 0, a => toJson (α := Nat) a
  | t+1, (own, inbox) =>
    Json.arr #[encode t own, toJson (Array.ofFn fun p => (inbox p).map (encode t))]

/-- Reconstruct one schedule from successive outcomes using the proof's clock. -/
def reconstructed {n : Nat} (e : Execution n Nat) (depth : Nat) : Execution n Nat :=
  (List.range depth).foldl (fun prior t =>
    DistributedAlgorithms.SetAgreementLowerBound.appendOutcome prior t (histories e (t+1)))
    (DistributedAlgorithms.SetAgreementRounds.faultFree e.input)

def endpoint {n : Nat} (e : Execution n Nat) (t : Nat) :=
  toJson (Array.ofFn fun q => (histories e t q).map (encode t))

def trace (line : String) : Except String Json := do
  match ← Json.parse line with
  | .arr #[cells] =>
    let raw : List (List Nat) ← fromJson? cells
    let chain := (raw.map List.toFinset).toFinset
    let facets := boundary chain
    let basis := (raw.flatMap fun c => c.map fun v => c.toFinset.erase v).eraseDups
    return toJson (basis.map fun d => (d.sort, facets.count d))
  | .arr #[xs, ys, zs] =>
    let inputs : Array Nat ← fromJson? xs
    let stops : Array (Option Nat) ← fromJson? ys
    let fragments : Array Nat ← fromJson? zs
    if h : stops.size = inputs.size then
      let e : Execution inputs.size Nat := {
        input := fun q => inputs[q]
        stop := fun q => stops[q.val]'(by rw [h]; exact q.isLt)
        fragment := fun t u q => (fragments[t]?.getD 0).testBit (u.val * inputs.size + q.val) }
      let r := fragments.size
      let rebuilt := reconstructed e r
      let cutoff := stops.map fun atTime => atTime.bind (fun t => if t < r then some t else none)
      unless Array.ofFn rebuilt.stop == cutoff do throw "reconstructed stop times differ"
      let restored := endpoint rebuilt r
      unless restored == endpoint e r do throw "reconstructed histories differ"
      return restored
    else throw "expected one stop per process"
  | _ => throw "expected a chain or an execution"

-- The one-step image theorem realizes its step at local time 1.
-- Reusing that schedule at absolute time 0 gives process 1 a spurious packet.
private def partialRun : Execution 3 Nat where
  input p := p.val + 1
  stop p := if p = 2 then some 0 else none
  fragment _ u q := u == 2 && q == 0

private def wrongClock : Execution 3 Nat := {
  input := partialRun.input
  stop := DistributedAlgorithms.SetAgreementRounds.roundSchedule (histories partialRun 0)
    (fun p => (histories partialRun 1 p).isSome)
  fragment := DistributedAlgorithms.SetAgreementRounds.viewFragment (histories partialRun 1) }

private def receivedAtOne (e : Execution 3 Nat) : Option Nat :=
  (histories e 1 1).bind (fun h => h.2 2)

#guard receivedAtOne partialRun == none
#guard receivedAtOne wrongClock == some 3

end SetAgreementLowerBoundTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match SetAgreementLowerBoundTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)

import DistributedAlgorithms.SetAgreementRounds
import Lean.Data.Json

/-! Newline-delimited JSON. Each input is [old, afterMask, fragments].
The result is indexed first by receiver and then, in a live row, by sender. -/
namespace SetAgreementRoundsTrace

open Lean (Json toJson fromJson?)
open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.StoppingConsensus (PartialSends)

/-- The table drops the separate copy of each survivor's own prior state.
That label already occupies the diagonal of every reachable view. -/
def rows {n : Nat} (Q : Output n Nat) : Array (Option (Array (Option Nat))) :=
  Array.ofFn fun p => (Q p).map fun row => Array.ofFn row.2

theorem rows_at {n : Nat} (Q : Output n Nat) (p : Fin n) :
    (rows Q)[p.val]? = some ((Q p).map fun row => Array.ofFn row.2) := by
  simp [rows]

theorem row_at {n : Nat} (W : Simplex n Nat) (u : Fin n) :
    (Array.ofFn W)[u.val]? = some (W u) := by simp

theorem diagonal {n ℓ : Nat} {S : Simplex n Nat} {Q : Output n Nat}
    (run : Reachable ℓ S Q) (p : Fin n) (a : Nat) (W : Simplex n Nat)
    (hp : Q p = some (a, W)) : W p = some a :=
  ((image_of_reachable run).views p a W hp).1 p a (by simp [survivors, hp])

def trace (line : String) : Except String Json := do
  let .arr #[xs, ys, zs] ← Json.parse line | throw "expected [old, afterMask, fragments]"
  let old : Array (Option Nat) ← fromJson? xs
  let afterMask : Nat ← fromJson? ys
  let fragments : Nat ← fromJson? zs
  let S : Simplex old.size Nat := fun u => old[u]
  let after := fun p : Fin old.size => afterMask.testBit p.val
  let g : PartialSends old.size := fun _ u p => fragments.testBit (u.val * old.size + p.val)
  return toJson (rows (step S (roundSchedule S after) g 1))

end SetAgreementRoundsTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match SetAgreementRoundsTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)

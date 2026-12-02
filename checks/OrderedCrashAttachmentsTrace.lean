import DistributedAlgorithms.OrderedCrashAttachments
import Mathlib.Data.Finset.Sort
import Lean.Data.Json

/-! Each input line is [labels,budget,A,B]. Zero marks an absent process
or receiver. A positive inbox is a mask with sender 0 in the low bit.
The result gives both keys and all eligible codes, sorted by their masks. -/
namespace OrderedCrashAttachmentsTrace

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings
open DistributedAlgorithms.OrderedCrashAttachments
open Lean (Json fromJson? toJson)

private def readCode (n : Nat) (digits : Array Nat) : Except String (Code n) := do
  if width : digits.size = n then
    unless digits.all (· < 2 ^ n) do throw "sender mask exceeds process count"
    return fun p =>
      let mask := digits[p.val]'(width ▸ p.isLt)
      if mask = 0 then none else some (Finset.univ.filter fun u => mask.testBit u.val)
  else throw "expected one mask per receiver"

private def masks {n : Nat} (c : Code n) : List Nat :=
  List.ofFn fun p => ((c p).getD ∅).sum fun u => 2 ^ u.val

private def components (key : Nat ×ₗ Nat ×ₗ Nat) : List Nat :=
  let (crashes, rest) := ofLex key
  let (indices, omitted) := ofLex rest
  [crashes, indices, omitted]

def trace (line : String) : Except String Json := do
  let .arr #[jl, jk, ja, jb] ← Json.parse line | throw "expected [labels,budget,A,B]"
  let labels : Array Nat ← fromJson? jl
  unless 1 ≤ labels.size && labels.size ≤ 4 do throw "expected one to four named processes"
  let budget : Nat ← fromJson? jk
  let a ← readCode labels.size (← fromJson? ja)
  let b ← readCode labels.size (← fromJson? jb)
  let S : Simplex labels.size Nat := fun p => if labels[p] = 0 then none else some labels[p]
  let legal := codes (ids S) budget
  unless a ∈ legal ∧ b ∈ legal do throw "both outcomes must be legal for this parent and budget"
  let key := attachmentKey (ids S)
  let candidates := earlierNeighbors S budget a b
  return .arr #[toJson (components (key a)), toJson (components (key b)),
    toJson ((candidates.image masks).sort)]

-- A zero-budget round must retain both live receivers and all their sends.
#guard (trace "[[1,1],0,[1,0],[3,3]]").toOption.isNone
#guard (trace "[[1,1],0,[3,3],[1,0]]").toOption.isNone

end OrderedCrashAttachmentsTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match OrderedCrashAttachmentsTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)

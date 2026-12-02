import DistributedAlgorithms.IteratedCrashOverlap
import Mathlib.Data.Finset.Sort
import Lean.Data.Json

/-! Each input line is `[budgets,parents]`. A parent has one slot per
process, with 0 for absence and 1 or 2 for an old label. The response is
`[common,residual]`. The common faces come from independent whole paths for
each parent. The residual computation always uses natural subtraction. -/

namespace IteratedCrashOverlapTrace

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.IteratedCrashOverlap
open Lean (Json toJson fromJson?)

private def parent (digits : Array Nat) : Simplex digits.size Nat := fun p =>
  let d := digits[p]
  if d = 0 then none else some d

/-- Each inbox has one slot per sender, including absent senders. -/
private def historyJson {n : Nat} : (bs : List Nat) → {V : Type} →
    (V → Json) → History n bs V → Json
  | [], _, encode, a => encode a
  | _ :: tail, V, encode, a =>
    historyJson tail (V := V × Simplex n V) (fun (own, inbox) =>
      .arr #[encode own, .arr (Array.ofFn fun p => (inbox p).elim .null encode)]) a

-- The fragments are complete JSON values. Sorting their strings gives a
-- deterministic array order even for labels with function-valued inboxes.
private def jsonArray (items : Finset String) : String :=
  "[" ++ String.intercalate "," items.sort ++ "]"

private def render {n : Nat} (bs : List Nat) (C : Finset (Finset (Fin n × History n bs Nat))) :
    String :=
  jsonArray (C.image fun D => jsonArray (D.image fun (p, h) =>
    (Json.arr #[toJson p.val, historyJson (n := n) bs toJson h]).compress))

private def images {n m : Nat} (b : Nat) (tail : List Nat) (S : Fin (m+1) → Simplex n Nat) :
    String :=
  let bs := b :: tail
  let first := observedFaces bs (S 0)
  let common := (List.finRange m).foldl (fun acc i => acc ∩ observedFaces bs (S i.succ)) first
  let remaining := (b - codimension S 0) :: tail
  let residual := observedFaces remaining (intersection S 0)
  "[" ++ render bs common ++ "," ++ render remaining residual ++ "]"

def trace (line : String) : Except String String := do
  let .arr #[jb, jp] ← Json.parse line | throw "expected [budgets,parents]"
  let budgets : List Nat ← fromJson? jb
  let b :: tail := budgets | throw "expected one to three budgets"
  unless tail.length ≤ 2 do throw "expected one to three budgets"
  let parents : List (Array Nat) ← fromJson? jp
  let first :: rest := parents | throw "expected at least one parent"
  unless 1 ≤ first.size && first.size ≤ 3 do throw "expected one to three receiver slots"
  unless (first :: rest).all (fun p => p.all (· ≤ 2)) do throw "expected old labels in {0,1,2}"
  if width : ∀ p ∈ rest, p.size = first.size then
    let S := Fin.cases (parent first) fun i : Fin rest.length =>
      width rest[i] (List.getElem_mem ..) ▸ parent rest[i]
    return images b tail S
  else throw "expected equal parent widths"

-- Both singleton faces name receiver 0. Only the history in inbox slot 1
-- distinguishes them. Changing sender 2's label excludes the second face.
private def nestedExample : Except String Bool := do
  let .arr #[.arr left, _] ← Json.parse (← trace "[[1,0],[[1,1,1]]]") | throw "expected faces"
  let .arr #[.arr common, _] ← Json.parse (← trace "[[1,0],[[1,1,1],[1,1,2]]]") | throw "expected faces"
  let own := json% [1,[1,1,null]]
  let other := json% [1,[1,1,1]]
  let shared := json% [[0,[$(own),[$(own),$(own),null]]]]
  let exclusive := json% [[0,[$(own),[$(own),$(other),null]]]]
  return left.contains shared && left.contains exclusive &&
    common.contains shared && !common.contains exclusive

#guard nestedExample.toOption == some true

end IteratedCrashOverlapTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match IteratedCrashOverlapTrace.trace line with
    | .ok result => output.putStrLn result
    | .error message => throw (IO.userError message)

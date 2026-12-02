import DistributedAlgorithms.CrashComplexCodes
import Mathlib.Data.Finset.Sort
import Lean.Data.Json

/-! Each input line is `[budget,parents]`. Zero marks an absent old process,
and 1 and 2 are labels. A vertex consists of a named receiver and its labeled
inbox, with the receiver's own label in its self slot. -/

namespace CrashImageGluingTrace

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings
open Lean (Json fromJson? toJson)

abbrev Faces := Finset (Finset Nat)

def parent {n : Nat} (digits : Array Nat) : Simplex n Nat := fun q =>
  let d := digits[q.val]!
  if d = 0 then none else some d

def outcome {n : Nat} (Q : Output n Nat) : Finset Nat :=
  Finset.univ.biUnion fun q : Fin n =>
    match Q q with
    | none => ∅
    | some (_, W) => {q.val * 3^n + ∑ j : Fin n, (W j).getD 0 * 3^j.val}

/-- Each facet comes from an interpreted legal code (`reachable_iff_code`).
Take subfaces only after enumerating the whole receiver assignment. -/
def faces {n : Nat} (budget : Nat) (S : Simplex n Nat) : Faces :=
  (codes (ids S) budget).biUnion fun c => (outcome (interpret S c)).powerset

structure Images where
  common : Faces
  union : Faces
  residual : Faces

def images {n m : Nat} (budget : Nat) (S : Fin (m+1) → Simplex n Nat) : Images :=
  let first := faces budget (S 0)
  let rest := List.ofFn fun i : Fin m => faces budget (S i.succ)
  ⟨rest.foldl (· ∩ ·) first, rest.foldl (· ∪ ·) first,
    faces (budget - codimension S 0) (intersection S 0)⟩

private def sorted (collection : Faces) : List (List Nat) :=
  (collection.image fun f => f.sort).sort

def trace (line : String) : Except String Json := do
  let .arr #[jb, jp] ← Json.parse line | throw "expected [budget,parents]"
  let budget : Nat ← fromJson? jb
  let parents : List (Array Nat) ← fromJson? jp
  let first :: rest := parents | throw "expected at least one parent"
  let n := first.size
  unless 1 ≤ n && n ≤ 4 do throw "expected between one and four receiver slots"
  unless (first :: rest).all (fun p => p.size == n && p.all (· ≤ 2)) do
    throw "expected equal widths and old labels in {0,1,2}"
  let S := Fin.cases (parent (n := n) first) fun i : Fin rest.length => parent rest[i.val]
  let result := images budget S
  return toJson [sorted result.common, sorted result.union, sorted result.residual]

section Examples

private def pair (i : Fin 2) : Simplex 3 Nat :=
  parent #[1, 1, if i = 0 then 1 else 2]

-- Receiver 0 with inbox 110 (little-endian digits) is 4. Receiver 1
-- hearing all senders is 40 or 49, depending on the label of sender 2.
-- If receiver 1 hears only the survivors, its common row is 31.
#guard
  let left := faces 1 (pair 0)
  let right := faces 1 (pair 1)
  let result := images 1 pair
  let shared : Finset Nat := {4,31}
  result.common == shared.powerset && result.common == result.residual &&
    {4,40} ∈ left && {40} ∉ right && {4,49} ∈ right && {49} ∉ left &&
    {40,49} ∉ result.union

-- Gaussian elimination on binary columns. Each stored column has zeroes
-- at all earlier pivots. XOR decreases a column exactly when it clears the
-- leading bit of the pivot column.
private def binaryRank (columns : List Nat) : Nat :=
  let basis := columns.foldl (init := []) fun basis col =>
    let r := basis.foldl (fun x p => min x (x ^^^ p)) col
    if r = 0 then basis else basis ++ [r]
  basis.length

-- Rows have cardinality s-1. Deleting the sole vertex of a singleton
-- selects the empty row, so this includes the augmentation.
private def boundaryRank (C : Faces) (s : Nat) : Nat :=
  let rows := ((C.filter (fun D => D.card = s-1)).image fun D => D.sort).sort
  let columns := ((C.filter (fun D => D.card = s)).image fun D => D.sort).sort
  binaryRank (columns.map fun D =>
    D.foldl (fun bits v => bits ||| 2 ^ rows.idxOf (D.erase v)) 0)

-- At zero budget the two clean triangles are disjoint. The even vertex
-- cycles have dimension five, while edge boundaries have rank four.
#guard
  let result := images 0 pair
  let shared : Finset Nat := {4,31}
  result.common == {∅} && result.residual == shared.powerset &&
    (result.union.filter (fun D => D.card = 1)).card == 6 &&
    boundaryRank result.union 1 == 1 && boundaryRank result.union 2 == 4

-- At budget one the two edges through 4 fill the mixed pair {40}+{49}.
-- Edge boundaries span all fifteen independent even vertex chains.
#guard
  let C := (images 1 pair).union
  (C.filter (fun D => D.card = 1)).card == 16 &&
    boundaryRank C 1 == 1 && boundaryRank C 2 == 15

-- In homological degree one, every edge cycle in this four-receiver union
-- bounds a triangle chain. The two parents disagree only at sender 3.
#guard
  let result := images 1 (fun i : Fin 2 => parent (n := 4) #[1,1,1,i.val+1])
  let C := result.union
  let edges := (C.filter (fun D => D.card = 2)).card
  let triangles := boundaryRank C 3
  result.common == result.residual && triangles > 0 && boundaryRank C 2 + triangles == edges

-- Three different parents, including one of smaller size. With two
-- crashes the common parent on {0,1,2} still has one crash to spend.
private def triple (i : Fin 3) : Simplex 4 Nat :=
  parent #[2, 1, 2, i.val]

#guard
  let result := images 2 triple
  codimension triple 0 == 1 && result.common == result.residual &&
    result.residual == faces 1 (triple 0) && result.residual != faces 0 (triple 0)

-- A nonempty family can have no participating processes.
#guard
  let result := images 0 (fun _ : Fin 1 => parent (n := 1) #[0])
  result.common == {∅} && result.union == {∅} && result.residual == {∅}

end Examples

end CrashImageGluingTrace

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match CrashImageGluingTrace.trace line with
    | .ok value => output.putStrLn value.compress
    | .error reason => throw (IO.userError reason)

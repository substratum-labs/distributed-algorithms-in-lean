import DistributedAlgorithms.IteratedCrashOverlap
import Mathlib.Data.Fin.VecNotation

/-! Small full-history comparisons for iterated crash rounds. -/

namespace IteratedCrashOverlapChecks

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings
open DistributedAlgorithms.IteratedCrashOverlap

/-- Enumerate directed sends by the crashing processes. Each choice runs
the wire-level step and recurses from its entire output. -/
private def deliveryFaces {n : Nat} : (bs : List Nat) → {V : Type} → [DecidableEq V] →
    Simplex n V → Finset (Finset (Fin n × History n bs V))
  | [], _, _, S => (namedRows S).powerset
  | b :: tail, _, _, S =>
    let P := ids S
    (P.powerset.filter (fun F => P.card - F.card ≤ b)).biUnion fun F =>
      (((P \ F) ×ˢ F).powerset).biUnion fun edges =>
        let schedule := roundSchedule S (fun p => decide (p ∈ F))
        let sends := fun (_ : Nat) (u p : Fin n) => decide ((u,p) ∈ edges)
        deliveryFaces tail (step S schedule sends 1)

private def pair (b : Bool) : Simplex 3 Nat :=
  ![some 1, some 1, some (if b then 2 else 1)]

private def two {V : Type} (a b : V) : Simplex 3 V := ![some a, some b, none]

-- Both first-round survivors have the same old label. Receiver 0 always
-- hears just 0 and 1. Receiver 1 may also hear 2 before it crashes.
private def atZero (heardByOne : Simplex 3 Nat) : Fin 3 × History 3 [1,0] Nat :=
  let own := (1, two 1 1)
  (0, own, two own (1, heardByOne))

#guard
  let left := observedFaces [1,0] (pair false)
  let right := observedFaces [1,0] (pair true)
  let common := left ∩ right
  let h := (atZero (two 1 1)).2
  left == deliveryFaces [1,0] (pair false) && right == deliveryFaces [1,0] (pair true) &&
    common == (namedRows (two h h)).powerset && common == observedFaces [0,0] (two 1 1) &&
    {atZero (pair false)} ∈ left && {atZero (pair false)} ∉ right &&
    {atZero (pair true)} ∈ right && {atZero (pair true)} ∉ left

-- The two first outcomes disagree at receiver 1. The tail can hide that
-- row by crashing 1 before it sends. An extra unit of initial budget also
-- permits a different history in which 0 heard only itself in round one.
#guard
  let own := (1, two 1 1)
  let U := fun b => two own (1, pair b)
  let J := intersection U false
  let last (a : Nat × Simplex 3 Nat) : Fin 3 × History 3 [1,1] Nat :=
    (0, a, ![some a, none, none])
  let late := {last own}
  let early := {last (1, ![some 1, none, none])}
  let I := intersection pair false
  let Faces := Finset (Finset (Fin 3 × History 3 [1,1] Nat))
  let fromJ : Faces := observedFaces [0] J
  let image (b k : Nat) (S : Simplex 3 Nat) : Faces := observedFaces [b,k] S
  let common (b : Nat) := image b 1 (pair false) ∩ image b 1 (pair true)
  let atOne := common 1
  let atTwo := common 2
  (ids J).card == 1 && codimension U false == 1 &&
    late ∈ fromJ && late ∉ image 0 0 I &&
    atOne == image 0 1 I && late ∈ atOne && early ∉ atOne &&
    atTwo == image 1 1 I && early ∈ atTwo

-- Both parents can actually reach the empty endpoint. Their clean first
-- rounds already disagree in every inbox, so only the empty face is common.
theorem empty_endpoint_and_overlap :
    (∀ i, Path [0,3] (pair i) (fun _ => none)) ∧
      (∀ D, (∀ i, PathSupported [0,3] (pair i) D) ↔ D = ∅) := by
  constructor
  · intro i
    let S := pair i
    let Q := interpret S (cleanCode (ids S))
    have kill : Legal (ids Q) 3 (fun _ => none) := by
      cases i <;> exact ⟨by decide, by decide, by decide⟩
    exact ⟨Q, reachable_interpret (legal_clean (ids S) 0), _, reachable_interpret kill, rfl⟩
  · exact fun _ => common_pathSupported_iff_empty pair false (by decide : 0 < codimension pair false)

#guard
  let left := deliveryFaces [0,3] (pair false)
  let right := deliveryFaces [0,3] (pair true)
  let shared := left ∩ right
  left == observedFaces [0,3] (pair false) && right == observedFaces [0,3] (pair true) &&
    shared == {∅} && {atZero (two 1 1)} ∈ observedFaces [0,3] (intersection pair false)

private def alone {V : Type} (a : V) : Simplex 2 V := ![some a, none]

private def echo {V : Type} (a : V) := (a, alone a)

-- At depth three the only final receiver may be 0 in both cases. The
-- innermost view still records whether the first round could lose sender 1.
#guard
  let S : Simplex 2 Nat := fun _ => some 1
  let early := observedFaces [1,0,0] S
  let late := observedFaces [0,1,0] S
  let silent : Fin 2 × History 2 [1,0,0] Nat := (0, echo (echo (echo 1)))
  let heard : Fin 2 × History 2 [0,1,0] Nat := (0, echo (echo (1,S)))
  early == deliveryFaces [1,0,0] S && late == deliveryFaces [0,1,0] S &&
    {silent} ∈ early && {silent} ∉ late && {heard} ∈ late &&
    {heard} ∉ observedFaces [0,0,0] S

-- A size-two replacement differs from both the size-two and size-three
-- original parent. A survivor retains its three nested one-sender views.
private def mixed (b : Bool) : Simplex 3 Nat :=
  if b then ![some 1, some 2, some 2] else ![some 1, none, some 1]

private def solo {V : Type} (a : V) : V × Simplex 3 V := (a, ![some a, none, none])

theorem replacement_example :
    PathSupported [2,0,1] (two 1 1) {(0, solo (solo (solo 1)))} := by
  have sub : Face (intersection mixed false) (two 1 1) := by
    intro p a h
    fin_cases p <;> simp_all [intersection, mixed, two, Bool.forall_bool]
  apply transport_pathSupported mixed false sub (by decide)
  apply (common_pathSupported_iff mixed false (by decide : codimension mixed false ≤ 2)).mpr
  have paid : 2 - codimension mixed false = 0 := by decide
  rw [paid]
  exact (mem_observedFaces [0,0,1] (intersection mixed false) {(0, solo (solo (solo 1)))}).mp
    (by decide)

end IteratedCrashOverlapChecks

open DistributedAlgorithms in
section
#print axioms CrashImageGluing.simultaneous_completion_of_witness
#print axioms IteratedCrashOverlap.Path.initial_row
#print axioms IteratedCrashOverlap.pathSupported_extend
#print axioms IteratedCrashOverlap.common_pathSupported_iff
#print axioms IteratedCrashOverlap.common_pathSupported_iff_empty
#print axioms IteratedCrashOverlap.transport_pathSupported
#print axioms IteratedCrashOverlap.mem_observedFaces
end

#print axioms IteratedCrashOverlapChecks.empty_endpoint_and_overlap
#print axioms IteratedCrashOverlapChecks.replacement_example

import DistributedAlgorithms.IteratedCrashFillings
import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.VecNotation

namespace IteratedCrashFillingsChecks

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings
open DistributedAlgorithms.IteratedCrashOverlap
open DistributedAlgorithms.IteratedCrashFillings

private def full (n : Nat) : Simplex n Nat := fun _ => some 1

-- Cardinality zero is the augmented empty cell. In each case a singleton
-- is supported by a whole path from the given predecessor.
theorem augmented_one_round :
    Fills (PathSupported [1] (full 2)) 0 ∧ ∃ v, PathSupported [1] (full 2) {v} :=
  ⟨fills_pathSupported (by decide) (by simp), pathSupported_vertex _ (by decide)⟩

theorem augmented_three_rounds :
    Fills (PathSupported [1,0,1] (full 3)) 0 ∧ ∃ v, PathSupported [1,0,1] (full 3) {v} :=
  ⟨fills_pathSupported (by decide) (by simp), pathSupported_vertex _ (by decide)⟩

-- The clean first round leaves every old row (1, full 3). Process 2
-- then crashes. Its final send to receiver 0 is optional in round two.
private def first := interpret (full 3) (cleanCode (ids (full 3)))
private def pair : Finset (Fin 3) := {0,1}
private def second (sent : Bool) : Code 3 :=
  ![some (if sent then Finset.univ else pair), some pair, none]

private def endpoint (sent : Bool) : Fin 3 × History 3 [0,1] Nat :=
  let own := (1, full 3)
  (0, own, if sent then first else ![some own, some own, none])

private theorem endpoint_supported (sent : Bool) : PathSupported [0,1] (full 3) {endpoint sent} := by
  have legal : Legal (ids first) 1 (second sent) := by
    cases sent <;> exact ⟨by decide, by decide, by decide⟩
  refine pathSupported_cons.mpr ⟨first, reachable_interpret (legal_clean _ 0),
    pathSupported_singleton.mpr ⟨_, reachable_interpret legal, Finset.singleton_subset_iff.mpr ?_⟩⟩
  apply mem_rows.mpr
  cases sent <;> decide

#guard endpoint false != endpoint true

-- The two endpoints have the same process name and different inboxes.
-- The filling consists of supported two-vertex cells with this boundary.
theorem two_round_endpoints :
    ∃ w : Chain (Fin 3 × History 3 [0,1] Nat),
      On w (fun D => D.card = 2 ∧ PathSupported [0,1] (full 3) D) ∧
      boundary w = cell {endpoint false} + cell {endpoint true} := by
  apply fills_pathSupported (S := full 3) (h := 0) (tail := [1]) (s := 1) (by decide) (by simp)
  · exact (on_cell _ ⟨Finset.card_singleton _, endpoint_supported false⟩).add
      (on_cell _ ⟨Finset.card_singleton _, endpoint_supported true⟩)
  · simp

-- Three rounds of budget two, with room for cardinality two (degree one).
-- Every supported edge cycle therefore bounds a chain of triangles.
theorem three_round_edge_cycles : Fills (PathSupported [2,2,2] (full 9)) 2 :=
  fills_pathSupported_replicate (r := 3) (k := 2) (by decide) (by decide) (by decide)

-- A cut with an observed vertex on each side and no crossing edge
-- separates their two-vertex augmented cycle over ℤ/2.
private def separates {U : Type*} (faces : Finset (Finset U)) (inside : U → Bool) : Bool :=
  let vertices := faces.filter (fun D => D.card = 1)
  let edges := faces.filter (fun D => D.card = 2)
  decide ((∃ D ∈ vertices, ∃ v ∈ D, inside v = true) ∧
    (∃ D ∈ vertices, ∃ v ∈ D, inside v = false) ∧
    ∀ D ∈ edges, (∀ v ∈ D, inside v = true) ∨ (∀ v ∈ D, inside v = false))

-- Equality in the population bound: two processes, one crash, s = 1.
#guard separates (observedFaces [1] (full 2)) (fun v => v.2.2 == full 2)

-- Strict room holds here, but the last budget is zero. Each final inbox
-- identifies the whole first outcome. Cut out the clean first outcome.
#guard separates (observedFaces [1,0] (full 3)) (fun v => v.2.2 == first)

end IteratedCrashFillingsChecks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let audit := fun (name : Name) => do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  let mod := `DistributedAlgorithms.IteratedCrashFillings
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == mod do continue
    if info matches .axiomInfo _ then throwError "unexpected axiom {name}"
    if info matches .thmInfo _ then
      audit name
      count := count + 1
  if count == 0 then throwError "no theorems in {mod}"
  IO.println s!"Audited {count} theorem declarations in {mod}."
  for name in [``IteratedCrashFillingsChecks.augmented_one_round,
      ``IteratedCrashFillingsChecks.augmented_three_rounds,
      ``IteratedCrashFillingsChecks.two_round_endpoints,
      ``IteratedCrashFillingsChecks.three_round_edge_cycles] do
    audit name

open DistributedAlgorithms.IteratedCrashFillings in
section
#print axioms pathSupported_vertex
#print axioms fills_pathSupported
#print axioms fills_pathSupported_replicate
end

import DistributedAlgorithms.InputCarrierFillings
import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.VecNotation

namespace InputCarrierFillingsChecks

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings
open DistributedAlgorithms.IteratedCrashOverlap
open DistributedAlgorithms.InputCarrierFillings

-- Take a union only after enumerating the faces of each complete assignment.
def paletteFaces {n : Nat} {V : Type*} [DecidableEq V] (bs : List Nat) (A : Finset V) :
    Finset (Finset (Fin n × History n bs V)) :=
  (Fintype.piFinset fun _ : Fin n => A).biUnion fun x =>
    observedFaces bs (fun p => some (x p))

theorem mem_paletteFaces {n : Nat} {V : Type*} [DecidableEq V] (bs : List Nat) (A : Finset V) (D) :
    D ∈ paletteFaces (n := n) bs A ↔ paletteCarrier bs A D := by
  simp [paletteFaces, paletteCarrier, mem_observedFaces, Fintype.mem_piFinset]

private def both : Finset Bool := {false, true}
private def mixed : Fin 3 → Bool := ![false, true, false]
private def parent : Simplex 3 Bool := fun p => some (mixed p)
private def clean := interpret parent (cleanCode (ids parent))
private def mixedFace : Finset (Fin 3 × History 3 [0] Bool) := namedRows clean

-- Three co-occurring rows, including two different initial labels.
theorem mixed_full_face : paletteCarrier [0] both mixedFace := by
  refine ⟨mixed, by decide, pathSupported_singleton.mpr
    ⟨clean, reachable_interpret (legal_clean _ _), ?_⟩⟩
  exact (namedRows_eq (V := History 3 [0] Bool) clean).le

theorem singleton_in_pair {n : Nat} {bs : List Nat} {D} (a : Bool) :
    paletteCarrier (n := n) bs {a} D → paletteCarrier bs both D :=
  paletteCarrier_mono (by cases a <;> decide)

#guard mixedFace.card == 3
#guard decide (mixedFace ∉ paletteFaces [0] {false})
#guard decide (mixedFace ∉ paletteFaces [0] {true})

-- Fill the actual augmented generator in a failure-free round.
theorem augmented_empty_cell :
    ∃ w : Chain (Fin 3 × History 3 [0] Bool),
      On w (fun D => D.card = 1 ∧ paletteCarrier [0] both D) ∧ boundary w = cell ∅ := by
  apply fills_palette both (by decide) (b := 0) (tail := []) (s := 0)
    (by decide) (by simp) (by decide)
  · exact on_cell _ ⟨rfl, mixed, by decide, pathSupported_empty _ _⟩
  · simp

-- With one possible crash, every augmented vertex cycle bounds in the
-- union over all eight assignments to the three processes.
theorem three_process_vertex_cycles : Fills (paletteCarrier (n := 3) [1] both) 1 :=
  fills_palette both (by decide) (by decide) (by simp) (by decide)

theorem two_round_vertex_cycles : Fills (paletteCarrier (n := 4) [1,1] both) 1 :=
  fills_palette_replicate both (r := 2) (k := 1) (by decide) (by decide) (by decide) (by decide)

-- Without a first-round crash every inbox identifies the complete input.
-- Exactly eight vertex-disjoint triangles give reduced H₀ of rank seven.
private def separated_clean_assignments : Bool :=
  let faces := paletteFaces (n := 3) [0] both
  let triangles := faces.filter (fun D => D.card = 3)
  decide (triangles.card = 8 ∧ faces = triangles.biUnion Finset.powerset ∧
    ∀ F ∈ triangles, ∀ G ∈ triangles, F ≠ G → Disjoint F G)

#guard separated_clean_assignments

end InputCarrierFillingsChecks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mod := `DistributedAlgorithms.InputCarrierFillings
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == mod do continue
    if info matches .axiomInfo _ then throwError "unexpected axiom {name}"
    if info matches .thmInfo _ then
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
      count := count + 1
  if count == 0 then throwError "no theorems in {mod}"
  IO.println s!"Audited {count} theorem declarations in {mod}."

open DistributedAlgorithms.InputCarrierFillings in
section
#print axioms paletteCarrier_mono
#print axioms fills_palette
#print axioms fills_palette_replicate
#print axioms fills_palette_floor
end

#print axioms InputCarrierFillingsChecks.mem_paletteFaces
#print axioms InputCarrierFillingsChecks.mixed_full_face
#print axioms InputCarrierFillingsChecks.singleton_in_pair
#print axioms InputCarrierFillingsChecks.augmented_empty_cell
#print axioms InputCarrierFillingsChecks.three_process_vertex_cycles
#print axioms InputCarrierFillingsChecks.two_round_vertex_cycles

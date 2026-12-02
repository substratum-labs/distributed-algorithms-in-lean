import DistributedAlgorithms.CrashComplexFillings
import Lean

#check DistributedAlgorithms.CrashComplexFillings.fill_cycle
#check DistributedAlgorithms.CrashComplexFillings.fill_cycle_degree
#check DistributedAlgorithms.CrashComplexFillings.reachable_iff_code

namespace CrashComplexChecks
open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings

private def old (n : Nat) : Simplex n (Fin n) := some
private theorem present (n : Nat) : ids (old n) = Finset.univ := by ext; simp [ids, old]

private def vertex {n : Nat} (p : Fin n) (W : Finset (Fin n)) : Vertex n (Fin n) :=
  (p, p, restrictView (old n) W)

private theorem vertex_row {n : Nat} (c : Code n) (p : Fin n) (W : Finset (Fin n))
    (row : c p = some W) : vertex p W ∈ facet (old n) c := by
  apply mem_rows.mpr
  simp [interpret, old, row]

private theorem supported_in {n ℓ : Nat} {c : Code n} {D}
    (hc : Legal Finset.univ ℓ c) (sub : D ⊆ facet (old n) c) : Supported ℓ (old n) D :=
  ⟨_, reachable_interpret (by simpa [present] using hc), sub⟩

-- The zero-budget triangle contains three receiver rows of inbox width four.
private def triangle : Finset (Vertex 4 (Fin 4)) :=
  {vertex 0 Finset.univ, vertex 1 Finset.univ, vertex 2 Finset.univ}

example : triangle.card = 3 ∧ Supported 0 (old 4) triangle := by
  refine ⟨by decide, supported_in (legal_clean Finset.univ 0) ?_⟩
  have row (p : Fin 4) := vertex_row (cleanCode Finset.univ) p Finset.univ (by simp [cleanCode])
  exact Finset.insert_subset (row 0) (Finset.insert_subset (row 1)
    (Finset.singleton_subset_iff.mpr (row 2)))

-- Receiver 3 has a nonfull row in B and no row in A.
private def earlierRows : Code 4 := fun p => if p = 3 then none else some Finset.univ
private def laterRows : Code 4 := fun p =>
  if p = 0 then some Finset.univ else if p = 3 then some {0,3} else none
private def enlargedRow : Code 4 := Function.update laterRows 3 (some Finset.univ)

example : Legal Finset.univ 2 earlierRows ∧ Legal Finset.univ 2 laterRows ∧
    Legal Finset.univ 2 enlargedRow ∧ rank Finset.univ earlierRows < rank Finset.univ laterRows ∧
    rank Finset.univ enlargedRow < rank Finset.univ laterRows := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

-- Restoring sender 1 would require receiver 3 to have heard it.
example : ¬ Legal Finset.univ 2 (Function.update laterRows 1 (some Finset.univ)) := by
  intro h
  have := (h.view 3 {0,3} (by decide)).1 (show 1 ∈ ids _ from by decide)
  exact (by decide : (1 : Fin 4) ∉ ({0,3} : Finset _)) this

-- On three processes and one crash, 2 can send to either subset of {0,1}.
-- These two maximal edges share the nonfull vertex at receiver 1.
private def fragment (sendToZero : Bool) : Code 3 := fun p =>
  if p = 2 then none else if p = 0 && sendToZero then some Finset.univ else some {0,1}

#guard (codes (Finset.univ : Finset (Fin 3)) 1).card == 13

private theorem fragment_legal (b : Bool) : Legal Finset.univ 1 (fragment b) := by
  cases b <;> exact ⟨by decide, by decide, by decide⟩

private def left := vertex (0 : Fin 3) Finset.univ
private def joint := vertex (1 : Fin 3) {0,1}
private def right := vertex (0 : Fin 3) {0,1}

private theorem arms : Supported 1 (old 3) {left,joint} ∧ Supported 1 (old 3) {joint,right} := by
  constructor
  · apply supported_in (fragment_legal true)
    exact Finset.insert_subset (vertex_row _ _ _ (by decide))
      (Finset.singleton_subset_iff.mpr (vertex_row _ _ _ (by decide)))
  · apply supported_in (fragment_legal false)
    exact Finset.insert_subset (vertex_row _ _ _ (by decide))
      (Finset.singleton_subset_iff.mpr (vertex_row _ _ _ (by decide)))

-- In any outcome containing the common row, the survivor set is a subset
-- of its two-sender inbox. Thus either supported two-row arm is maximal.
private theorem small_at_joint {D} (h : Supported 1 (old 3) D) (hj : joint ∈ D) : D.card ≤ 2 := by
  obtain ⟨Q,run,sub⟩ := h
  have row := mem_rows.mp (sub hj)
  have lo := ((image_of_reachable run).views _ _ _ row).1.ids_subset
  have eq : ids (survivors Q) = ids Q := by
    ext p
    cases h : Q p <;> simp [survivors, ids, h]
  rw [eq] at lo
  exact (Finset.card_le_card sub).trans ((card_rows Q).le.trans ((Finset.card_le_card lo).trans
    (show (ids (restrictView (old 3) {0,1})).card ≤ 2 from by decide)))

example {D} (supported : Supported 1 (old 3) D) :
    ({left,joint} ⊆ D → D = {left,joint}) ∧ ({joint,right} ⊆ D → D = {joint,right}) := by
  constructor <;> intro sub <;> symm <;> apply Finset.eq_of_subset_of_card_le sub
  · exact (small_at_joint supported (sub (by simp))).trans (by decide)
  · exact (small_at_joint supported (sub (by simp))).trans (by decide)

private theorem edge_bd {U : Type*} [DecidableEq U] (a b : U) (ne : a ≠ b) :
    boundary (cell {a,b}) = cell {b} + cell {a} := by
  simp [Finset.sum_insert, ne, Finset.erase_insert_of_ne]

private noncomputable def path : Chain (Vertex 3 (Fin 3)) :=
  cell {left,joint} + cell {joint,right}

private noncomputable def endpoints : Chain (Vertex 3 (Fin 3)) := cell {left} + cell {right}

example : On path (fun D => D.card = 2 ∧ Supported 1 (old 3) D) ∧
    boundary path = endpoints ∧ boundary endpoints = 0 := by
  refine ⟨(on_cell _ ⟨by decide, arms.1⟩).add (on_cell _ ⟨by decide, arms.2⟩), ?_, ?_⟩
  · have lj : left ≠ joint := by decide
    have jr : joint ≠ right := by decide
    rw [path, map_add, edge_bd _ _ lj, edge_bd _ _ jr, endpoints]
    calc _ = (cell {joint} + cell {joint}) + (cell {left} + cell {right}) := by ac_rfl
         _ = _ := by simp
  · simp [endpoints]

example : ({left,joint} : Finset _ ) ∩ {joint,right} = {joint} := by decide

-- Sharp failure at one guaranteed survivor. The singleton-inbox vertex of
-- receiver 0 belongs to no edge, so its coefficient vanishes in every
-- supported edge boundary.
private def lonely (p : Fin 2) := vertex p {p}
private noncomputable def isolatedPair : Chain (Vertex 2 (Fin 2)) :=
  cell {lonely 0} + cell {lonely 1}

private theorem lonely_supported (p : Fin 2) : Supported 1 (old 2) {lonely p} := by
  let c : Code 2 := fun q => if q = p then some {p} else none
  apply supported_in (c := c)
  · fin_cases p <;> exact ⟨by decide, by decide, by decide⟩
  · exact Finset.singleton_subset_iff.mpr (vertex_row _ _ _ (by simp [c]))

theorem single_survivor_counterexample :
    On isolatedPair (fun D => D.card = 1 ∧ Supported 1 (old 2) D) ∧
    boundary isolatedPair = 0 ∧
    ¬ ∃ w : Chain (Vertex 2 (Fin 2)), On w (fun D => D.card = 2 ∧ Supported 1 (old 2) D) ∧
      boundary w = isolatedPair := by
  refine ⟨(on_cell _ ⟨by decide, lonely_supported 0⟩).add
    (on_cell _ ⟨by decide, lonely_supported 1⟩), by simp [isolatedPair], ?_⟩
  rintro ⟨w,hw,eq⟩
  have isolated (D) (hd : D ∈ w.support) : lonely 0 ∉ D := by
    intro hv
    obtain ⟨size, Q,run,sub⟩ := hw D hd
    have row := mem_rows.mp (sub hv)
    have lower := ((image_of_reachable run).views _ _ _ row).1.ids_subset
    have dom : ids (survivors Q) = ids Q := by
      ext p
      cases h : Q p <;> simp [ids, survivors, h]
    rw [dom] at lower
    have width : (ids (restrictView (old 2) {0})).card = 1 := by decide
    have bound := (Finset.card_le_card sub).trans ((card_rows Q).le.trans (Finset.card_le_card lower))
    change D.card ≤ (ids (restrictView (old 2) {0})).card at bound
    omega
  have avoids : On (boundary w) (fun D => lonely 0 ∉ D) :=
    on_boundary _ fun D hd _ _ h => isolated D hd (Finset.mem_erase.mp h).2
  rw [eq] at avoids
  have present : {lonely 0} ∈ isolatedPair.support := by
    rw [Finsupp.mem_support_iff]
    simp [isolatedPair, cell, show lonely 1 ≠ lonely 0 by decide]
  exact avoids _ present (Finset.mem_singleton_self _)

end CrashComplexChecks

/- Audit the theorem bodies in each source module, including private lemmas.
The sharpness example has its own check because it lives in this file. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let audit := fun (name : Name) => do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"
  for mod in [`DistributedAlgorithms.CrashComplexCodes, `DistributedAlgorithms.CrashComplexOrder,
      `DistributedAlgorithms.CrashComplexChains, `DistributedAlgorithms.CrashComplexAttachment,
      `DistributedAlgorithms.CrashComplexFillings] do
    let mut count := 0
    for (name, info) in env.constants.toList do
      unless info matches .thmInfo _ do continue
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx.toNat]! == mod do continue
      audit name
      count := count + 1
    if count == 0 then throwError "no theorems in {mod}"
    IO.println s!"Audited {count} theorem declarations in {mod}."
  audit ``CrashComplexChecks.single_survivor_counterexample

#print axioms DistributedAlgorithms.CrashComplexFillings.reachable_iff_code
#print axioms DistributedAlgorithms.CrashComplexFillings.earlier_output
#print axioms DistributedAlgorithms.CrashComplexFillings.vertex_cycle_iff_even
#print axioms DistributedAlgorithms.CrashComplexFillings.cone_identity
#print axioms DistributedAlgorithms.CrashComplexFillings.boundary_boundary
#print axioms DistributedAlgorithms.CrashComplexFillings.attach_simplex
#print axioms DistributedAlgorithms.CrashComplexFillings.fill_cycle
#print axioms DistributedAlgorithms.CrashComplexFillings.fill_cycle_degree
#print axioms DistributedAlgorithms.CrashComplexFillings.supported_vertex
#print axioms CrashComplexChecks.single_survivor_counterexample

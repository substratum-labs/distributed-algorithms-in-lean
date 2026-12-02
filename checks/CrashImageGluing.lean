import DistributedAlgorithms.CrashImageGluing

/-! Two size-three parents have the same old label at 0 and 1. Sender 2
changes label. The observed receiver 0 sees {0,1}; an omitted receiver row
at 1 can hear all three senders, or just the two survivors. -/

namespace CrashImageGluingChecks

open DistributedAlgorithms.SetAgreementRounds
open DistributedAlgorithms.CrashComplexFillings
open DistributedAlgorithms.CrashImageGluing

def parents (b : Bool) : Simplex 3 Bool := fun p => some (if p = 2 then b else false)

private def both : Finset (Fin 3) := {0,1}

private def fragment (deliver : Bool) : Code 3 := fun p =>
  if p = 2 then none else if p = 1 && deliver then some Finset.univ else some both

private theorem legal (b deliver : Bool) : Legal (ids (parents b)) 1 (fragment deliver) := by
  cases b <;> cases deliver <;> exact ⟨by decide, by decide, by decide⟩

private def seen : Vertex 3 Bool := (0, false, restrictView (parents false) both)
private def tip (b : Bool) : Vertex 3 Bool := (1, false, parents b)

/-- The same observed row fits two different witnesses. Replacing the hidden
row by the two-survivor view gives a single reachable completion. -/
theorem hidden_row_completion :
    (∀ b, Reachable 1 (parents b) (interpret (parents b) (fragment true)) ∧
      (interpret (parents b) (fragment true)) 0 = some seen.2 ∧
      (interpret (parents b) (fragment true)) 1 = some (tip b).2) ∧
    (interpret (parents false) (fragment true)) 1 ≠ (interpret (parents true) (fragment true)) 1 ∧
    (∃ Q, seen ∈ rows Q ∧ ∀ b, Reachable 1 (parents b) Q) := by
  refine ⟨fun b => ⟨reachable_interpret (legal b true), ?_⟩, by decide, ?_⟩
  · cases b <;> decide
  · let Q := interpret (parents false) (fragment false)
    refine ⟨Q, mem_rows.mpr (by decide), fun b => ?_⟩
    have eq : interpret (parents b) (fragment false) = Q := by cases b <;> decide
    exact eq ▸ reachable_interpret (legal b false)

private theorem codim_one : codimension parents false = 1 := by decide

/-- With zero budget the common face is empty, although natural subtraction
still gives a residual image containing the named vertex at 0. -/
theorem missing_overlap :
    (∀ D, (∀ b, Supported 0 (parents b) D) ↔ D = ∅) ∧
    Supported (0 - codimension parents false) (intersection parents false) {seen} := by
  refine ⟨fun _ => common_supported_iff_empty parents false (by rw [codim_one]; decide), ?_⟩
  let I := intersection parents false
  refine ⟨_, reachable_interpret (legal_clean (ids I) _), Finset.singleton_subset_iff.mpr ?_⟩
  exact mem_rows.mpr (by decide)

private theorem arm (b : Bool) : Supported 1 (parents b) {seen, tip b} := by
  refine ⟨_, reachable_interpret (legal b true), Finset.insert_subset (mem_rows.mpr ?_)
    (Finset.singleton_subset_iff.mpr (mem_rows.mpr ?_))⟩ <;> cases b <;> decide

private theorem exclusive (b : Bool) : ¬ Supported 1 (parents (!b)) {tip b} := by
  rintro ⟨Q,run,sub⟩
  have row : Q 1 = some (false, parents b) := mem_rows.mp (sub (Finset.mem_singleton_self _))
  have clash := ((image_of_reachable run).views _ _ _ row).2 2 b (by simp [parents])
  cases b <;> simp [parents] at clash

noncomputable def endpoints : Chain (Vertex 3 Bool) := cell {tip false} + cell {tip true}
noncomputable def path : Chain (Vertex 3 Bool) := cell {seen, tip false} + cell {seen, tip true}

private theorem edge_boundary {U : Type*} [DecidableEq U] (a b : U) (ne : a ≠ b) :
    boundary (cell {a,b}) = cell {b} + cell {a} := by
  simp [Finset.sum_insert, ne, Finset.erase_insert_of_ne]

/-- An even pair of vertices in homological degree zero. Each endpoint is
exclusive to one parent. The two-edge path through receiver 0 fills the
pair inside the union. -/
theorem mixed_parent_cycle :
    On endpoints (fun D => D.card = 1 ∧ ∃ b, Supported 1 (parents b) D) ∧
    boundary endpoints = 0 ∧ (∀ b, ¬ On endpoints (Supported 1 (parents b))) ∧
    On path (fun D => D.card = 2 ∧ ∃ b, Supported 1 (parents b) D) ∧
    boundary path = endpoints := by
  have point (b) : Supported 1 (parents b) {tip b} := supported_down (by simp) (arm b)
  refine ⟨(on_cell _ ⟨by decide, false, point false⟩).add (on_cell _ ⟨by decide, true, point true⟩),
    by simp [endpoints], ?_, (on_cell _ ⟨by decide, false, arm false⟩).add
      (on_cell _ ⟨by decide, true, arm true⟩), ?_⟩
  · intro b h
    have member : {tip (!b)} ∈ endpoints.support := by
      rw [Finsupp.mem_support_iff]
      cases b <;> simp [endpoints, cell, show tip false ≠ tip true by decide,
        show tip true ≠ tip false by decide]
    exact exclusive (!b) (by simpa using h _ member)
  · rw [path, map_add, edge_boundary _ _ (by decide), edge_boundary _ _ (by decide),
      add_add_add_comm, chain_add_self, add_zero, endpoints]

/-- Apply the finite-cover theorem to genuine parents satisfying its size
and codimension bounds, including the intersection of the two images. -/
theorem three_process_union_fills :
    Fills (coverUnion Finset.univ (fun b => Supported 1 (parents b))) 1 :=
  fills_crash_union Finset.univ parents (by decide) (by decide) (by decide)

end CrashImageGluingChecks

open DistributedAlgorithms.CrashImageGluing in
section
#print axioms simultaneous_completion
#print axioms common_supported_iff
#print axioms common_supported_iff_empty
#print axioms fills_zero_of_vertex
#print axioms fills_union
#print axioms fills_finite_union
#print axioms residual_survivor_count
#print axioms fills_supported
#print axioms fills_crash_union
end

#print axioms CrashImageGluingChecks.hidden_row_completion
#print axioms CrashImageGluingChecks.missing_overlap
#print axioms CrashImageGluingChecks.mixed_parent_cycle
#print axioms CrashImageGluingChecks.three_process_union_fills

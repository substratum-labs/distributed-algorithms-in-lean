import DistributedAlgorithms.SyncMSTJoin
import Mathlib.Basic.Real.Basic

open DistributedAlgorithms
open scoped Sym2

namespace FragmentJoinChecks

def triangle : SimpleGraph (Fin 3) := ⊤

instance : DecidableRel triangle.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

-- The internal link costs 1. The child's crossing edge costs 2 and
-- the root's own crossing edge costs 5.
def weight (e : Sym2 (Fin 3)) : Nat :=
  if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else 5

def label (v : Fin 3) : Fin 3 := if v = 1 then 0 else v

def parent (v : Fin 3) : Option (Fin 3) := if v = 1 then some 0 else none

def depth (v : Fin 3) : Nat := if v = 1 then 1 else 0

open SyncMSTMinimum SyncMSTJoin


def twoFragments : Forest 3 := ⟨parent, label, depth⟩

theorem valid : ValidForest triangle 1 twoFragments := by
  constructor
  · intro v
    fin_cases v <;> decide
  · intro v
    fin_cases v <;> decide
  · intro v p hp
    fin_cases v <;> fin_cases p <;> first | contradiction | decide
  · intro v p hp
    fin_cases v <;> fin_cases p <;> first | contradiction | decide
  · intro v p hp
    fin_cases v <;> fin_cases p <;> first | contradiction | decide

theorem triangleConnected : triangle.Connected := by
  refine ⟨?_⟩
  intro u v
  by_cases h : u = v
  · subst v
    rfl
  · exact SimpleGraph.Adj.reachable h

theorem picked : selected triangle 1 twoFragments weight 0 = some ⟨1, 2, 2⟩ := by
  decide

theorem twoToOne : selected triangle 1 twoFragments weight 2 = some ⟨2, 1, 2⟩ := by
  decide

theorem crosses : (selectedGraph triangle 1 twoFragments weight).Adj 1 2 :=
  (selectedGraph_adj valid weight).mpr ⟨0, _, by decide, picked, rfl⟩

-- Following the actual parent edge is equivalent to being in the original fragment.
theorem oldLink : (parentGraph valid).Reachable 0 1 :=
  (parentGraph_reachable_iff valid).mpr (by decide)

example : ¬ (parentGraph valid).Reachable 0 2 :=
  fun h => (by decide : label 0 ≠ label 2) ((parentGraph_reachable_iff valid).mp h)

theorem newLink : (joinedGraph (parentGraph valid) triangle 1 twoFragments weight).Reachable 0 2 :=
  (oldLink.mono' le_sup_left).trans (crosses.reachable.mono' le_sup_right)

example : joinedComponent (parentGraph valid) triangle 1 twoFragments weight 0 = Finset.univ := by
  ext x
  rw [mem_componentFinset]
  simp only [Finset.mem_univ, iff_true]
  fin_cases x
  · exact SimpleGraph.Reachable.refl 0
  · exact oldLink.mono' le_sup_left
  · exact newLink

example : 2 ≤ (joinedComponent (parentGraph valid) triangle 1 twoFragments weight 0).card := by
  change 2 * 1 ≤ _
  apply parentGraph_joinedComponent_card_ge_twice valid weight triangleConnected
  · intro u
    fin_cases u <;> decide
  · exact ⟨2, by decide⟩

example : ¬ (joinedGraph (parentGraph valid) triangle 1 twoFragments weight).Adj 0 2 := by
  intro h
  rcases (SimpleGraph.sup_adj _ _ 0 2).mp h with hOld | hSelected
  · exact (by decide : ¬(parent 0 = some 2 ∨ parent 2 = some 0)) hOld
  · rcases (selectedGraph_adj valid weight).mp hSelected with ⟨r, c, hr, hc, he⟩
    fin_cases r
    · change selected triangle 1 twoFragments weight 0 = some c at hc
      rw [picked] at hc
      cases hc
      exact (by decide : s((0 : Fin 3), 2) ≠ s((1 : Fin 3), 2)) he
    · exact (by decide : label 1 ≠ 1) hr
    · change selected triangle 1 twoFragments weight 2 = some c at hc
      rw [twoToOne] at hc
      cases hc
      exact (by decide : s((0 : Fin 3), 2) ≠ s((2 : Fin 3), 1)) he

-- Cut certification and the exact minimum-tree specification also use real weights.
example {G : SimpleGraph (Fin 3)} [DecidableRel G.Adj] {D : Nat} {F : Forest 3}
    (w : Sym2 (Fin 3) → ℝ) (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F) (certified : GHS.HasLightestCuts G w (parentGraph hF)) :
    (joinedGraph (parentGraph hF) G D F w).IsAcyclic ∧
      ((joinedGraph (parentGraph hF) G D F w).Connected →
        GHS.IsMinimumTree G w (joinedGraph (parentGraph hF) G D F w)) :=
  (parentGraph_joined_forest_and_minimum connected distinct hF certified).2

end FragmentJoinChecks

open DistributedAlgorithms

#print axioms SyncMSTJoin.parentGraph_le
#print axioms SyncMSTJoin.parentGraph_reachable_iff
#print axioms SyncMSTJoin.parentGraph_joined_reachable_iff
#print axioms SyncMSTJoin.oldFragment_subset_joinedComponent
#print axioms SyncMSTJoin.proper_fragment_has_selected_edge
#print axioms SyncMSTJoin.joinedComponent_card_ge_add_other
#print axioms SyncMSTJoin.joinedComponent_card_gt_oldFragment
#print axioms SyncMSTJoin.all_joinedComponents_card_ge_twice
#print axioms SyncMSTJoin.parentGraph_joinedComponent_card_ge_twice
#print axioms SyncMSTJoin.joined_forest_and_minimum
#print axioms SyncMSTJoin.joined_isMinimumTree_of_spanning_component
#print axioms SyncMSTJoin.phase_iteration_step

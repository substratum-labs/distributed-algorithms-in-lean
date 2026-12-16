import DistributedAlgorithms.SyncMSTMinimum
import Mathlib.Basic.Real.Basic

open DistributedAlgorithms
open scoped Sym2

namespace FragmentMinimumChecks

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

def pathParent (v : Fin 3) : Option (Fin 3) :=
  if v = 0 then none else if v = 1 then some 0 else some 1

def pathDepth (v : Fin 3) : Nat := v.val

open SyncMSTMinimum

def twoFragments : Forest 3 := ⟨parent, label, depth⟩

def oneFragment : Forest 3 := ⟨pathParent, fun _ => 0, pathDepth⟩

example : (runPhase triangle 1 twoFragments weight 1 0).best = some ⟨0, 2, 5⟩ := by decide
example : selected triangle 1 twoFragments weight 0 = some ⟨1, 2, 2⟩ := by decide
example : selected triangle 1 twoFragments weight 2 = some ⟨2, 1, 2⟩ := by decide
example : selected triangle 2 oneFragment weight 0 = none := by decide

example : Synchronous.messages (protocol (edgeMask triangle) 1)
    (forestInput twoFragments weight) 2 = 7 := by decide

-- A child with no crossing candidate still occupies its parent port once.
example : Synchronous.delivery (protocol (edgeMask triangle) 2)
    (runPhase triangle 2 oneFragment weight 1) 2 1 = some (.report none) := by decide

-- The same protocol and cut result work with real weights and real tree sums.
example {G prior : SimpleGraph (Fin 3)} [DecidableRel G.Adj]
    (w : Sym2 (Fin 3) → ℝ) (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) (valid : ValidForest G 1 twoFragments)
    (certified : GHS.HasLightestCuts G w prior) :
    (prior ⊔ selectedGraph G 1 twoFragments w).IsAcyclic ∧
      ((prior ⊔ selectedGraph G 1 twoFragments w).Connected →
        GHS.IsMinimumTree G w (prior ⊔ selectedGraph G 1 twoFragments w)) :=
  phase_preserves_mst connected distinct valid certified

end FragmentMinimumChecks

open DistributedAlgorithms

#print axioms SyncMSTMinimum.delivery_zero
#print axioms SyncMSTMinimum.delivery_succ
#print axioms SyncMSTMinimum.subtree_best
#print axioms SyncMSTMinimum.selected_none_iff
#print axioms SyncMSTMinimum.selected_none_iff_spanning
#print axioms SyncMSTMinimum.selected_sound
#print axioms SyncMSTMinimum.selectedGraph_hasLightestCuts
#print axioms SyncMSTMinimum.phase_preserves_cuts
#print axioms SyncMSTMinimum.phase_preserves_mst
#print axioms SyncMSTMinimum.messages_phase

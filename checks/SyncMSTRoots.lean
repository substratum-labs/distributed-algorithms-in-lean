import DistributedAlgorithms.SyncMSTRoots
import Mathlib.Basic.Real.Basic

open DistributedAlgorithms SyncMSTMinimum SyncMSTJoin SyncMSTRoots
open scoped Sym2

namespace FragmentRootChecks

def network : SimpleGraph (Fin 5) := ⊤

instance : DecidableRel network.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def singletons : Forest 5 := ⟨fun _ => none, id, fun _ => 0⟩

def weight (e : Sym2 (Fin 5)) : Nat :=
  if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(3, 4) then 3
  else if e = s(0, 2) then 4 else if e = s(0, 3) then 5 else if e = s(0, 4) then 6
  else if e = s(1, 3) then 7 else if e = s(1, 4) then 8 else if e = s(2, 3) then 9 else 10

theorem valid : ValidForest network 0 singletons := by
  constructor
  · simp [singletons]
  · simp [singletons]
  · simp [singletons]
  · simp [singletons]
  · simp [singletons]

theorem connected : network.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst v
    rfl
  · exact SimpleGraph.Adj.reachable h

theorem pickZero : selected network 0 singletons weight 0 = some ⟨0, 1, 1⟩ := by decide
theorem pickOne : selected network 0 singletons weight 1 = some ⟨1, 0, 1⟩ := by decide
theorem pickTwo : selected network 0 singletons weight 2 = some ⟨2, 1, 2⟩ := by decide
theorem pickThree : selected network 0 singletons weight 3 = some ⟨3, 4, 3⟩ := by decide
theorem pickFour : selected network 0 singletons weight 4 = some ⟨4, 3, 3⟩ := by decide

theorem twoReachesOne :
    (joinedGraph (parentGraph valid) network 0 singletons weight).Reachable 2 1 := by
  exact (SimpleGraph.Adj.reachable
    ((selectedGraph_adj valid weight).mpr ⟨2, _, rfl, pickTwo, rfl⟩)).mono' le_sup_right

-- One-way selection 2 → 1 reaches the mutual edge 0–1.
theorem mutualZeroOne : Mutual network 0 singletons weight 0 1 :=
  ⟨⟨0, 1, 1⟩, ⟨1, 0, 1⟩, pickZero, pickOne, rfl, rfl, rfl, rfl⟩

example : ComponentMutualEdge valid weight 2 s(0, 1) :=
  (componentMutualEdge_mk_iff valid weight).2
    ⟨twoReachesOne.trans (mutualZeroOne.symm.reachable_joined valid), mutualZeroOne⟩

-- A second mutual edge 3–4 seeds a different joined fragment.
example : isSeedBool network 0 singletons weight 0 = false := by decide
example : isSeedBool network 0 singletons weight 1 = true := by decide
example : isSeedBool network 0 singletons weight 2 = false := by decide
example : isSeedBool network 0 singletons weight 3 = false := by decide
example : isSeedBool network 0 singletons weight 4 = true := by decide
example : isSeedReport (W := Nat) (1 : Fin 5) (some ⟨1, 0, 1⟩) none = false := by decide

-- Process 1 receives its fragment's report from the old root at process 2.
-- The lowest crossing edge is 0–1, and the endpoint with higher UID is process 1.
def oldPair : Forest 5 :=
  ⟨fun v => if v = 1 then some 2 else none,
   fun v => if v = 1 then 2 else v,
   fun v => if v = 1 then 1 else 0⟩

example : ValidForest network 1 oldPair := by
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

example : selected network 1 oldPair weight 2 = some ⟨1, 0, 1⟩ := by decide
example : isSeedBool network 1 oldPair weight 1 = true := by decide
example : isSeedBool network 1 oldPair weight 2 = false := by decide

-- The end-to-end seed theorem only requires an order on the weight domain.
example {n D : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {F : Forest n}
    (hF : ValidForest G D F) (w : Sym2 (Fin n) → ℝ) (hG : G.Connected)
    (hProper : ∃ x y, F.label x ≠ F.label y) (hDistinct : Set.InjOn w G.edgeSet) (v : Fin n) :
    ∃! x, (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧
      isSeedBool G D F w x = true :=
  existsUnique_seedBool hF w hG hProper hDistinct v

end FragmentRootChecks

#print axioms SyncMSTRoots.isSeedReport_eq_true_iff
#print axioms SyncMSTRoots.isSeedBool_eq_true_iff
#print axioms SyncMSTRoots.mutualEdge_mk_iff
#print axioms SyncMSTRoots.componentMutualEdge_mk_iff
#print axioms SyncMSTRoots.existsUnique_mutualEdge
#print axioms SyncMSTRoots.seed_iff
#print axioms SyncMSTRoots.existsUnique_seed
#print axioms SyncMSTRoots.existsUnique_seedBool

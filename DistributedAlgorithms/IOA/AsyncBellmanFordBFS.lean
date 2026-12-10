import DistributedAlgorithms.IOA.AsyncBellmanFordOptimality

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} {G : Wiring Node Edge} {root : Node}

def unitWeights (G : Wiring Node Edge) : Weights G :=
  ⟨fun _ => 1,fun _ => rfl⟩

/-- A rooted walk with an explicit hop count. -/
inductive HopWalk (G : Wiring Node Edge) (root : Node) : Node → Nat → Prop
  | zero : HopWalk G root root 0
  | extend {e : Edge} {count : Nat} :
      HopWalk G root (G.source e) count → HopWalk G root (G.target e) (count+1)

theorem HopWalk.unit_cost {i : Node} {n : Nat} (walk : HopWalk G root i n) :
    WalkCost G (unitWeights G) root i (n : ℝ≥0) := by
  induction walk with
  | zero => simpa only [Nat.cast_zero] using (WalkCost.zero (G := G) (w := unitWeights G) (source := root))
  | @extend e n _ ih =>
    rw [Nat.cast_add,Nat.cast_one]
    exact WalkCost.extend (e := e) ih

private theorem WalkCost.hop_count {i : Node} {c : ℝ≥0} (walk : WalkCost G (unitWeights G) root i c) :
    ∃ n, HopWalk G root i n ∧ c = (n : ℝ≥0) := by
  induction walk with
  | zero => exact ⟨0,.zero,Nat.cast_zero.symm⟩
  | @extend e m _ ih =>
    obtain ⟨n,walk,eq⟩ := ih
    exact ⟨n+1,HopWalk.extend (e := e) walk,by rw [eq,Nat.cast_add,Nat.cast_one]; rfl⟩

variable [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge]
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- Asynchronous unit-weight relaxation converges to the minimum hop count
on every root-reachable node, with a common stable boundary. -/
theorem fair_converges_to_minimum_hops
    (fair : r.IsFairExecution (tasks G root (unitWeights G))) (live : NoStops r) :
    ∃ cut, ∀ i, (∃ n, HopWalk G root i n) →
      ∃ shortest, HopWalk G root i shortest ∧
        (∀ n, HopWalk G root i n → shortest ≤ n) ∧
        ∀ j ≥ cut, (node (r.stateAt j) i).distance = some (shortest : ℝ≥0) := by
  obtain ⟨cut,correct⟩ := fair_converges_to_shortest fair live
  obtain ⟨stableCut,stable⟩ := eventually_stable_distances fair.1
  let bound := max cut stableCut
  refine ⟨bound,?_⟩
  rintro i ⟨n,path⟩
  have known := correct bound (le_max_left _ _) i
  cases value : (node (r.stateAt bound) i).distance with
  | none => exact (known.1.mp value ⟨_,path.unit_cost⟩).elim
  | some d =>
    obtain ⟨walk,least⟩ := known.2 d value
    obtain ⟨shortest,witness,eq⟩ := walk.hop_count
    refine ⟨shortest,witness,?_,?_⟩
    · intro n path
      have below := least _ path.unit_cost
      rw [eq] at below
      exact_mod_cast below
    · intro j later
      rw [stable j ((le_max_right cut stableCut).trans later) i, ← stable bound (le_max_right _ _) i, value, eq]

end DistributedAlgorithms.AsyncBellmanFord

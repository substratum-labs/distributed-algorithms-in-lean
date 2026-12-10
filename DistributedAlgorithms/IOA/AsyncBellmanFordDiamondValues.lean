import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

namespace DistributedAlgorithms.AsyncBellmanFord.Diamond

/-- Descending list of candidates at one frontier, spaced by the
weight of the smallest branch used so far. -/
def values (stride : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (n*stride) :: values stride n

/-- Each previous advertisement can be delivered on the expensive direct
edge first, then on the zero-weight two-hop route. -/
def expand (weight : Nat) (old : List Nat) : List Nat :=
  old.flatMap (fun m => [m+weight,m])

theorem expand_values (weight n : Nat) :
    expand weight (values (2*weight) n) = values weight (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [values,expand,List.flatMap_cons,List.cons_append,List.nil_append]
    change (n*(2*weight)+weight) :: n*(2*weight) :: expand weight (values (2*weight) n) =
      (2*n+1)*weight :: (2*n)*weight :: values weight (2*n)
    rw [ih,show n*(2*weight) = (2*n)*weight by ring,show (2*n)*weight+weight = (2*n+1)*weight by ring]

theorem values_length (stride n : Nat) : (values stride n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [values,ih]

theorem values_strict (stride n : Nat) (positive : 0 < stride) :
    (values stride n).Pairwise (· > ·) := by
  have bound (n : Nat) : ∀ value ∈ values stride n, value < n*stride := by
    intro value held
    induction n with
    | zero => contradiction
    | succ n ih =>
      rcases List.mem_cons.mp held with same | earlier
      · subst value
        rw [Nat.succ_mul]
        omega
      · exact (ih earlier).trans_le (Nat.mul_le_mul_right _ (Nat.le_succ n))
  induction n with
  | zero => exact .nil
  | succ n ih =>
    exact List.pairwise_cons.mpr ⟨fun v held => bound n v held,ih⟩

/-- A single layer doubles the number of distinct decreasing candidates
when the previous spacing is twice the direct-edge weight. -/
theorem one_layer_doubles (weight n : Nat) (positive : 0 < weight) :
    (expand weight (values (2*weight) n)).length = 2*n ∧
      (expand weight (values (2*weight) n)).Pairwise (· > ·) := by
  rw [expand_values]
  exact ⟨values_length _ _,values_strict _ _ positive⟩

end DistributedAlgorithms.AsyncBellmanFord.Diamond

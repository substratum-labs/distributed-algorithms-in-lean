import DistributedAlgorithms.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-! A cyclic phase contraction for Peterson's unidirectional protocol.
The finite cycle indexes the active nodes of one abstract phase. -/
namespace DistributedAlgorithms.PetersonPhase

open Ring

variable {n : Nat} [NeZero n]

/-- The previous active position in the phase's cyclic order. -/
def predecessor : Fin n ≃ Fin n where
  toFun := prev
  invFun := fun i => advance i 1
  left_inv i := by
    have pos := Nat.pos_of_ne_zero (NeZero.ne n)
    change advance (prev i) 1 = i
    rw [prev,advance_add,show n-1+1 = n by omega,advance_lap]
  right_inv i := by
    change prev (advance i 1) = i
    simp

theorem predecessor_ne (two : 2 ≤ n) (i : Fin n) : predecessor i ≠ i :=
  before_lap_ne i (k := n-1) (by omega) (by omega)

variable (value : Fin n → Nat)

/-- The receiver keeps the first predecessor's value if it exceeds the
receiver's old value and the value from the second predecessor. -/
def keeps (i : Fin n) : Prop :=
  value i < value (predecessor i) ∧ value (predecessor (predecessor i)) < value (predecessor i)

def survivors : Finset (Fin n) :=
  Finset.univ.filter (fun i => value i < value (predecessor i) ∧
    value (predecessor (predecessor i)) < value (predecessor i))

theorem mem_survivors (i : Fin n) : i ∈ survivors value ↔ keeps value i := by
  simp [survivors,keeps]

theorem no_adjacent {i : Fin n} (kept : keeps value i) : ¬ keeps value (predecessor i) := by
  intro prior
  exact (Nat.not_lt_of_ge (Nat.le_of_lt kept.2)) prior.1

/-- Each surviving position has a distinct dropped predecessor. -/
theorem survivors_halve : 2 * (survivors value).card ≤ n := by
  let prevs := (survivors value).map (predecessor : Fin n ≃ Fin n).toEmbedding
  have disjoint : Disjoint (survivors value) prevs := by
    apply Finset.disjoint_left.mpr
    intro i first second
    obtain ⟨j, inSurvivors, rfl⟩ := Finset.mem_map.mp second
    exact no_adjacent value ((mem_survivors value j).1 inSurvivors)
      ((mem_survivors value (predecessor j)).1 first)
  have area := Finset.card_le_univ ((survivors value) ∪ prevs)
  rw [Finset.card_union_of_disjoint disjoint] at area
  simp only [prevs, Finset.card_map, Fintype.card_fin] at area
  omega

/-- Distinct values remain distinct when surviving positions adopt their
predecessor's value. -/
theorem adopted_injective (unique : Function.Injective value) :
    Function.Injective (fun i : {i // i ∈ survivors value} => value (predecessor i.val)) := by
  intro i j same
  exact Subtype.ext (predecessor.injective (unique same))

/-- The greatest value always survives contraction, at the next active
position in the previous cycle. -/
theorem maximum_survives (two : 2 ≤ n) (unique : Function.Injective value)
    {top : Fin n} (maximal : ∀ i, value i ≤ value top) :
    ∃ i ∈ survivors value, value (predecessor i) = value top := by
  let i := (predecessor : Fin n ≃ Fin n).symm top
  have atTop : predecessor i = top := (predecessor : Fin n ≃ Fin n).apply_symm_apply top
  have ne : i ≠ top := by
    intro eq
    exact predecessor_ne two top (by simpa [eq] using atTop)
  have strict (j : Fin n) (different : j ≠ top) : value j < value top :=
    lt_of_le_of_ne (maximal j) (fun equal => different (unique equal))
  refine ⟨i,(mem_survivors value i).2 ?_,congrArg value atTop⟩
  unfold keeps
  rw [atTop]
  exact ⟨strict i ne,strict (predecessor top) (predecessor_ne two top)⟩

/-- Matching one's own candidate against its predecessor detects exactly
the one-active-position case of a phase with distinct values. -/
theorem detects_singleton (unique : Function.Injective value) (i : Fin n) :
    value (predecessor i) = value i ↔ n = 1 := by
  constructor
  · intro returned
    have fixed := unique returned
    by_contra! notOne
    have two : 2 ≤ n := by have := NeZero.ne n; omega
    exact predecessor_ne two i fixed
  · intro one
    subst n
    rw [Subsingleton.elim (predecessor i) i]

end DistributedAlgorithms.PetersonPhase

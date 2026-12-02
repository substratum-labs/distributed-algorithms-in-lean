import DistributedAlgorithms.Ring

namespace DistributedAlgorithms.Anonymous
open Ring

/-- An arbitrary common deterministic update, with distinct clockwise and counterclockwise
ports. Reading neighbor states subsumes messages computed from those states. -/
def run {n : Nat} [NeZero n] {S : Type} (update : S → S → S → S)
    (initial : Fin n → S) : Nat → Fin n → S
  | 0 => initial
  | t+1 => fun i => update (run update initial t (prev i)) (run update initial t i)
      (run update initial t (advance i 1))

theorem uniform {n : Nat} [NeZero n] {S : Type} (update : S → S → S → S)
    (initial : Fin n → S) (same : ∀ i j, initial i = initial j) (t : Nat) :
    ∀ i j, run update initial t i = run update initial t j := by
  induction t with
  | zero => exact same
  | succ t ih =>
    intro i j
    simp only [run]
    rw [ih (prev i) (prev j), ih i j, ih (advance i 1) (advance j 1)]

theorem no_unique_leader {n : Nat} [NeZero n] (hn : 2 ≤ n) {S : Type}
    (update : S → S → S → S) (initial : Fin n → S)
    (same : ∀ i j, initial i = initial j) (leader : S → Prop) (t : Nat) :
    ¬ ∃ i, leader (run update initial t i) ∧
      ∀ j, leader (run update initial t j) → j = i := by
  rintro ⟨i, elected, unique⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have every (j : Fin n) : leader (run update initial t j) :=
    uniform update initial same t i j ▸ elected
  have eq := (unique a (every a)).trans (unique b (every b)).symm
  have impossible : (0 : Nat) = 1 := congrArg Fin.val eq
  contradiction

end DistributedAlgorithms.Anonymous

import Std

namespace DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n]

/-- Positions are available to the network semantics. Protocol messages carry only IDs. -/
def advance (i : Fin n) (k : Nat) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

@[simp] theorem advance_zero (i : Fin n) : advance i 0 = i := by
  apply Fin.ext
  simp [advance, Nat.mod_eq_of_lt i.isLt]

theorem advance_add (i : Fin n) (a b : Nat) :
    advance (advance i a) b = advance i (a + b) := by
  apply Fin.ext
  simp [advance, Nat.mod_add_mod, Nat.add_assoc]

@[simp] theorem advance_lap (i : Fin n) : advance i n = i := by
  apply Fin.ext
  simp [advance, Nat.mod_eq_of_lt i.isLt]

def prev (i : Fin n) := advance i (n - 1)

@[simp] theorem prev_forward (i : Fin n) (t : Nat) :
    prev (advance i (t+1)) = advance i t := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [prev, advance_add, show t + 1 + (n - 1) = t + n by omega, ← advance_add, advance_lap]

theorem advance_onto (j : Fin n) (t : Nat) : ∃ i, advance i t = j := by
  induction t generalizing j with
  | zero => exact ⟨j, advance_zero _⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := ih (prev j)
    refine ⟨i, ?_⟩
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [← advance_add, hi, prev, advance_add, show n - 1 + 1 = n by omega, advance_lap]

theorem before_lap_ne (i : Fin n) {k : Nat} (hk : 0 < k) (hlt : k < n) :
    advance i k ≠ i := by
  intro eq
  have h := congrArg Fin.val eq
  change (i.val + k) % n = i.val at h
  by_cases hs : i.val + k < n
  · rw [Nat.mod_eq_of_lt hs] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := i.isLt; omega)] at h
    omega

theorem reaches_before_lap (i j : Fin n) (hne : j ≠ i) :
    ∃ k, 0 < k ∧ k < n ∧ advance i k = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hval : j.val ≠ i.val := fun h => hne (Fin.ext h)
  by_cases h : i.val < j.val
  · refine ⟨j.val - i.val, by omega, by omega, Fin.ext ?_⟩
    simp [advance, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · refine ⟨n - i.val + j.val, by omega, by omega, Fin.ext ?_⟩
    simp [advance, show i.val + (n - i.val + j.val) = j.val + n by omega, Nat.mod_eq_of_lt hj]

end DistributedAlgorithms.Ring

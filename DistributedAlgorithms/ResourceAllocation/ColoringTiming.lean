import DistributedAlgorithms.ResourceAllocation.Coloring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Timing and Progress for Coloring

Lynch, *Distributed Algorithms* (1996), §11.3.3, Lemma 11.5 and Theorem 11.6.
The proof recurses on the remaining colors and on the number of predecessors
in a FIFO queue. Timing uses the same cyclic users and process-task deadlines
as the resource-allocation specification.
-/

namespace DistributedAlgorithms.ResourceAllocation.Coloring

open IOA
open SharedMemory.LocalReplay hiding closed
open MutualExclusion (Region Request Reply ports Label Machine Collection Config
  regionAt interaction closed processOp Owned Active Enabled locallyReady
  enabled_iff_local Reachable At RequestAt ReplyAt FirstFrom ProcessTiming
  TimedReturns TimedService TryingTimeBound ExitTimeBound LockoutFree
  IndividualService ProcessTasks reachable_at eventually_active_step_of_enabled
  fair_process_clock_of_service individual_service_of_timed)
open scoped NNReal

set_option allowUnsafeReducibility true in
attribute [local reducible] MutualExclusion.ports RestrictedSignature.toSignature

/-! ### Geometric Cost Recurrence and Asymptotic Bounds -/

/-- The successive costs of one further color, measured in predecessor windows. -/
def geometricCost (m : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => m * (geometricCost m d + 1)

theorem geometricCost_eq_sum (m k : Nat) :
    geometricCost m k = ∑ j ∈ Finset.range k, m ^ (j + 1) := by
  induction k with
  | zero => simp [geometricCost]
  | succ k ih =>
    rw [geometricCost, ih, Nat.mul_add, Nat.mul_one, Finset.mul_sum,
      Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (pow_succ' m (j + 1)).symm

theorem geometricCost_add_two_le (m k : Nat) (hm : 2 ≤ m) :
    geometricCost m k + 2 ≤ 2 * m ^ k := by
  induction k with
  | zero => simp [geometricCost]
  | succ k ih =>
    calc
      geometricCost m (k + 1) + 2 ≤ m * (geometricCost m k + 1) + m :=
        Nat.add_le_add_left hm _
      _ = m * (geometricCost m k + 2) := by rw [Nat.mul_succ m (geometricCost m k + 1)]
      _ ≤ m * (2 * m ^ k) := Nat.mul_le_mul_left m ih
      _ = 2 * m ^ (k + 1) := by rw [pow_succ, Nat.mul_comm m, Nat.mul_assoc]

theorem geometricCost_le_two_mul_pow (m k : Nat) (hm : 2 ≤ m) :
    geometricCost m k ≤ 2 * m ^ k :=
  Nat.le_trans (Nat.le_add_right _ 2) (geometricCost_add_two_le m k hm)

theorem one_le_geometricCost {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    1 ≤ geometricCost m k := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [geometricCost]
    have h1 : 1 ≤ geometricCost m k' + 1 := Nat.succ_le_succ (Nat.zero_le _)
    simpa using Nat.mul_le_mul hm h1

/-- Base window cost for one incumbent head: `c + (k + 2) * ℓ`. -/
def windowCost (k : Nat) (ℓ c : Duration) : ℝ≥0 :=
  c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val

/-- Recurrence `A(0) = 0`, `A(d + 1) = m * (c + (k + 2) * ℓ + A(d))`. -/
def levelCost (m k : Nat) (ℓ c : Duration) : Nat → ℝ≥0
  | 0 => 0
  | d + 1 => (m : ℝ≥0) * (windowCost k ℓ c + levelCost m k ℓ c d)

theorem levelCost_eq_geometricCost (m k : Nat) (ℓ c : Duration) (d : Nat) :
    levelCost m k ℓ c d = (geometricCost m d : ℝ≥0) * windowCost k ℓ c := by
  induction d with
  | zero => simp [levelCost, geometricCost]
  | succ d ih =>
    calc levelCost m k ℓ c (d + 1)
        = (m : ℝ≥0) * (windowCost k ℓ c + (geometricCost m d : ℝ≥0) * windowCost k ℓ c) := by
            rw [levelCost, ih]
      _ = (m : ℝ≥0) * (((geometricCost m d : ℝ≥0) + 1) * windowCost k ℓ c) := by
            rw [add_comm (windowCost k ℓ c), add_mul, one_mul]
      _ = ((m : ℝ≥0) * ((geometricCost m d : ℝ≥0) + 1)) * windowCost k ℓ c := by
            rw [mul_assoc]
      _ = ((m * (geometricCost m d + 1) : Nat) : ℝ≥0) * windowCost k ℓ c := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      _ = (geometricCost m (d + 1) : ℝ≥0) * windowCost k ℓ c := rfl

/-- Trying-loop cost from `trying cur` at remaining color depth `d` to `leaveTry`,
parameterized by `m' = m - 1` (maximum number of FIFO predecessors). -/
def tryPhaseCost (m' k : Nat) (ℓ c : Duration) (d : Nat) : ℝ≥0 :=
  (m' : ℝ≥0) * (windowCost k ℓ c + levelCost (m' + 1) k ℓ c d) +
    levelCost (m' + 1) k ℓ c d + (2 : ℝ≥0) * ℓ.val

theorem tryPhaseCost_add_slack (m' k : Nat) (ℓ c : Duration) (d : Nat) :
    tryPhaseCost m' k ℓ c d + (c.val + (k : ℝ≥0) * ℓ.val) =
      levelCost (m' + 1) k ℓ c (d + 1) := by
  have hwin : windowCost k ℓ c = (c.val + (k : ℝ≥0) * ℓ.val) + (2 : ℝ≥0) * ℓ.val := by
    unfold windowCost
    rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
    rw [← add_assoc]
  let B := windowCost k ℓ c
  let A := levelCost (m' + 1) k ℓ c d
  calc tryPhaseCost m' k ℓ c d + (c.val + (k : ℝ≥0) * ℓ.val)
      = ((m' : ℝ≥0) * (B + A) + A) + ((2 : ℝ≥0) * ℓ.val + (c.val + (k : ℝ≥0) * ℓ.val)) := by
          unfold tryPhaseCost
          rw [add_assoc]
    _ = ((m' : ℝ≥0) * (B + A) + A) + ((c.val + (k : ℝ≥0) * ℓ.val) + (2 : ℝ≥0) * ℓ.val) := by
          rw [add_comm ((2 : ℝ≥0) * ℓ.val)]
    _ = (m' : ℝ≥0) * (B + A) + (A + ((c.val + (k : ℝ≥0) * ℓ.val) + (2 : ℝ≥0) * ℓ.val)) := by
          rw [add_assoc]
    _ = (m' : ℝ≥0) * (B + A) + (A + B) := by rw [← hwin]
    _ = (m' : ℝ≥0) * (B + A) + 1 * (B + A) := by simp only [one_mul]; rw [add_comm A B]
    _ = ((m' : ℝ≥0) + 1) * (B + A) := by rw [← add_mul]
    _ = ((m' + 1 : Nat) : ℝ≥0) * (B + A) := by rw [← Nat.cast_succ]
    _ = levelCost (m' + 1) k ℓ c (d + 1) := rfl

theorem tryPhaseCost_le_levelCost (m' k : Nat) (ℓ c : Duration) (d : Nat) :
    tryPhaseCost m' k ℓ c d ≤ levelCost (m' + 1) k ℓ c (d + 1) := by
  rw [← tryPhaseCost_add_slack]
  exact le_add_of_nonneg_right zero_le

theorem tryPhaseCost_add_ell_le_levelCost (m' k : Nat) (hk : 1 ≤ k) (ℓ c : Duration) (d : Nat) :
    tryPhaseCost m' k ℓ c d + ℓ.val ≤ levelCost (m' + 1) k ℓ c (d + 1) := by
  rw [← tryPhaseCost_add_slack]
  apply add_le_add le_rfl
  have h1 : ℓ.val ≤ (k : ℝ≥0) * ℓ.val := by
    calc ℓ.val = ((1 : Nat) : ℝ≥0) * ℓ.val := by rw [Nat.cast_one, one_mul]
      _ ≤ (k : ℝ≥0) * ℓ.val := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le
  exact h1.trans (le_add_of_nonneg_left zero_le)

private theorem tryPhaseCost_poll_crit_exit_le (m' k : Nat) (ℓ c : Duration) (d' : Nat) :
    ℓ.val + tryPhaseCost m' k ℓ c d' + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) ≤
      windowCost k ℓ c + levelCost (m' + 1) k ℓ c (d' + 1) := by
  have h2 : (2 : ℝ≥0) * ℓ.val ≤ windowCost k ℓ c := by
    unfold windowCost
    rw [Nat.cast_add, Nat.cast_ofNat, add_mul, ← add_assoc]
    exact le_add_of_nonneg_left zero_le
  have hsplit : c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val =
      (c.val + (k : ℝ≥0) * ℓ.val) + ℓ.val := by
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
  let T := tryPhaseCost m' k ℓ c d'
  let S := c.val + (k : ℝ≥0) * ℓ.val
  calc ℓ.val + T + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val)
      = (ℓ.val + T) + (S + ℓ.val) := by rw [hsplit]
    _ = (ℓ.val + T) + (ℓ.val + S) := by rw [add_comm S ℓ.val]
    _ = ((ℓ.val + T) + ℓ.val) + S := by rw [← add_assoc]
    _ = ((ℓ.val + ℓ.val) + T) + S := by
          rw [add_assoc ℓ.val T ℓ.val, add_comm T ℓ.val, ← add_assoc ℓ.val ℓ.val T]
    _ = (ℓ.val + ℓ.val) + (T + S) := by rw [add_assoc]
    _ = (2 : ℝ≥0) * ℓ.val + levelCost (m' + 1) k ℓ c (d' + 1) := by
          rw [← two_mul ℓ.val, tryPhaseCost_add_slack]
    _ ≤ windowCost k ℓ c + levelCost (m' + 1) k ℓ c (d' + 1) := add_le_add h2 le_rfl

/-- Unified trying-region time bound valid for all `m, k : Nat` (using `max 1 m`
and `max 1 k` so empty needs and `k = 0` still charge the fixed port step `ℓ`). -/
def tryingBound (m k : Nat) (ℓ c : Duration) : ℝ≥0 :=
  (geometricCost (max 1 m) (max 1 k) : ℝ≥0) * windowCost k ℓ c

theorem tryingBound_eq_sum {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) (ℓ c : Duration) :
    tryingBound m k ℓ c =
      ((∑ j ∈ Finset.range k, m ^ (j + 1) : Nat) : ℝ≥0) *
        (c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val) := by
  have hm1 : max 1 m = m := Nat.max_eq_right hm
  have hk1 : max 1 k = k := Nat.max_eq_right hk
  rw [tryingBound, hm1, hk1, geometricCost_eq_sum, windowCost]

theorem tryingBound_le_asymptotic {m k : Nat} (hm : 2 ≤ m) (hk : 1 ≤ k) (ℓ c : Duration) :
    tryingBound m k ℓ c ≤
      ((2 * m ^ k : Nat) : ℝ≥0) * (c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val) := by
  have hm1 : max 1 m = m := Nat.max_eq_right (by omega)
  have hk1 : max 1 k = k := Nat.max_eq_right hk
  rw [tryingBound, hm1, hk1, windowCost]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (geometricCost_le_two_mul_pow m k hm)) zero_le

theorem tryingBound_le_printed {m : Nat} (hm : 2 ≤ m) (k : Nat) (ℓ c : Duration) :
    tryingBound m k ℓ c ≤
      ((6 * m ^ max 1 k : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val) := by
  have hm1 : max 1 m = m := Nat.max_eq_right (by omega)
  have hgeo : geometricCost (max 1 m) (max 1 k) ≤ 2 * m ^ max 1 k := by
    rw [hm1]
    exact geometricCost_le_two_mul_pow m (max 1 k) hm
  have hk3 : k + 2 ≤ 3 * max 1 k := by
    have h1 : 1 ≤ max 1 k := le_max_left 1 k
    have h2 : k ≤ max 1 k := le_max_right 1 k
    omega
  have hwin : windowCost k ℓ c ≤
      ((3 : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val) := by
    calc windowCost k ℓ c
        = c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val := rfl
      _ ≤ ((3 : Nat) : ℝ≥0) * c.val + ((3 * max 1 k : Nat) : ℝ≥0) * ℓ.val := by
            apply add_le_add
            · calc c.val = ((1 : Nat) : ℝ≥0) * c.val := by rw [Nat.cast_one, one_mul]
                _ ≤ ((3 : Nat) : ℝ≥0) * c.val :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
            · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk3) zero_le
      _ = ((3 : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val) := by
            rw [Nat.cast_mul, mul_assoc, ← mul_add]
  calc tryingBound m k ℓ c
      = (geometricCost (max 1 m) (max 1 k) : ℝ≥0) * windowCost k ℓ c := rfl
    _ ≤ ((2 * m ^ max 1 k : Nat) : ℝ≥0) * windowCost k ℓ c :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgeo) zero_le
    _ ≤ ((2 * m ^ max 1 k : Nat) : ℝ≥0) *
          (((3 : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val)) :=
          mul_le_mul_of_nonneg_left hwin zero_le
    _ = (((2 * m ^ max 1 k : Nat) : ℝ≥0) * ((3 : Nat) : ℝ≥0)) *
          (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val) := by rw [mul_assoc]
    _ = ((6 * m ^ max 1 k : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val) := by
          rw [← Nat.cast_mul]
          congr 1
          have hnat : 2 * m ^ max 1 k * 3 = 6 * m ^ max 1 k := by
            rw [Nat.mul_comm (2 * m ^ max 1 k) 3, ← Nat.mul_assoc]
          rw [hnat]

theorem linearTryingBound_le_printed (k : Nat) (ℓ c : Duration) :
    ((k + 1 : Nat) : ℝ≥0) * ℓ.val ≤
      ((2 : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val) := by
  have hk2 : k + 1 ≤ 2 * max 1 k := by
    have h1 : 1 ≤ max 1 k := le_max_left 1 k
    have h2 : k ≤ max 1 k := le_max_right 1 k
    omega
  calc ((k + 1 : Nat) : ℝ≥0) * ℓ.val
      ≤ ((2 * max 1 k : Nat) : ℝ≥0) * ℓ.val :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk2) zero_le
    _ = ((2 : Nat) : ℝ≥0) * (((max 1 k : Nat) : ℝ≥0) * ℓ.val) := by
        rw [Nat.cast_mul, mul_assoc]
    _ ≤ ((2 : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le) zero_le

/-! ### Execution, Clock, and Phase-Progression Helpers -/

private theorem inv_at {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    (s : Nat) : Invariant ord U (r.stateAt s) :=
  invariant_of_reachable ord (reachable_at run s)

private theorem active_of_pc {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {s : Nat} {i : Fin n}
    (hne : (r.stateAt s).1.proc i ≠ .rem ∧ (r.stateAt s).1.proc i ≠ .crit) :
    Active (At r s i) := by
  rw [At, (inv_at ord run s).regionAgree i, active_expectedRegion_iff]
  exact hne

private theorem step_preserves_active_pc {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {u : Nat} {i : Fin n}
    (hact : Active (At r u i)) (hno : ¬ r.EventAt (Owned i) u) :
    (r.stateAt (u + 1)).1.proc i = (r.stateAt u).1.proc i ∧ At r (u + 1) i = At r u i := by
  cases he : r.events.get? u with
  | none =>
    have hst : r.stateAt (u + 1) = r.stateAt u := by simp [Path.stateAt, he]
    simp [At, hst]
  | some e =>
    obtain ⟨a, t⟩ := e
    have hstep := run.2 u a t he
    have hinv := inv_at ord run u
    have hpc_act : (r.stateAt u).1.proc i ≠ .rem ∧ (r.stateAt u).1.proc i ≠ .crit := by
      rw [At, hinv.regionAgree i, active_expectedRegion_iff] at hact
      exact hact
    have hnot_own : ¬ Owned i a := fun hown => hno ⟨a, t, he, hown⟩
    have hpres := step_not_owned_preserves_active_proc hinv hstep hpc_act hnot_own
    have hpost : r.stateAt (u + 1) = t := Path.poststate he
    rw [At, At, hpost]
    exact hpres

private theorem next_owned_step_of_service {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {s j : Nat} {i : Fin n} (hact : Active (At r s i))
    (hsj : s ≤ j) (hev : r.EventAt (Owned i) j) :
    ∃ m, s ≤ m ∧ m ≤ j ∧ ∃ a t,
      r.events.get? m = some (a, t) ∧
      Owned i a ∧
      (∀ w, s ≤ w → w ≤ m →
        (r.stateAt w).1.proc i = (r.stateAt s).1.proc i ∧ At r w i = At r s i) := by
  classical
  have hex : ∃ u, s ≤ u ∧ r.EventAt (Owned i) u := ⟨j, hsj, hev⟩
  let m := Nat.find hex
  have hm : s ≤ m ∧ r.EventAt (Owned i) m := Nat.find_spec hex
  have hmj : m ≤ j := Nat.find_min' hex ⟨hsj, hev⟩
  obtain ⟨a, t, he, hown⟩ := hm.2
  have hstay : ∀ w, s ≤ w → w ≤ m →
      (r.stateAt w).1.proc i = (r.stateAt s).1.proc i ∧ At r w i = At r s i := by
    intro w hsw hwm
    revert hwm
    induction hsw with
    | refl =>
      intro _
      exact ⟨rfl, rfl⟩
    | @step u hsu ih =>
      intro husm
      have ih' := ih (Nat.le_of_lt husm)
      have hact_u : Active (At r u i) := by
        rw [ih'.2]
        exact hact
      have hno_u : ¬ r.EventAt (Owned i) u := by
        intro hu
        exact Nat.find_min hex husm ⟨hsu, hu⟩
      have hstep_u := step_preserves_active_pc run hact_u hno_u
      exact ⟨hstep_u.1.trans ih'.1, hstep_u.2.trans ih'.2⟩
  exact ⟨m, hm.1, hmj, a, t, he, hown, hstay⟩

private theorem next_owned_step_timed {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {s : Nat} {i : Fin n} (hact : Active (At r s i)) :
    ∃ m ≥ s, ∃ a t,
      r.events.get? m = some (a, t) ∧
      Owned i a ∧
      (∀ w, s ≤ w → w ≤ m →
        (r.stateAt w).1.proc i = (r.stateAt s).1.proc i ∧ At r w i = At r s i) ∧
      time (m + 1) ≤ time s + ℓ.val := by
  obtain ⟨j, hsj, hev, htime⟩ := hpt.2 s i hact
  obtain ⟨m, hsm, hmj, a, t, he, hown, hstay⟩ := next_owned_step_of_service run hact hsj hev
  exact ⟨m, hsm, a, t, he, hown, hstay, (hpt.1.mono (Nat.succ_le_succ hmj)).trans htime⟩

private theorem next_owned_step_fair {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)} (hP : ProcessTasks P)
    {r : Path (Config U) (Label (sig ord))} (fair : r.IsFairExecution P)
    {s : Nat} {i : Fin n} (hact : Active (At r s i)) :
    ∃ m ≥ s, ∃ a t,
      r.events.get? m = some (a, t) ∧
      Owned i a ∧
      (∀ w, s ≤ w → w ≤ m →
        (r.stateAt w).1.proc i = (r.stateAt s).1.proc i ∧ At r w i = At r s i) := by
  obtain ⟨j, hsj, hev⟩ :=
    eventually_active_step_of_enabled
      (fun m j hm => Coloring.active_enabled ord (reachable_at fair.1 m) hm)
      hP fair hact
  obtain ⟨m, hsm, _, a, t, he, hown, hstay⟩ := next_owned_step_of_service fair.1 hact hsj hev
  exact ⟨m, hsm, a, t, he, hown, hstay⟩

private theorem critical_entry_grant {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {m : Nat} {i : Fin n}
    (hnot : At r m i ≠ .critical) (hcrit : At r (m + 1) i = .critical) :
    ReplyAt r m i .grant := by
  cases he : r.events.get? m with
  | none =>
    have hsame : At r (m + 1) i = At r m i := by simp [At, Path.stateAt, he]
    exact (hnot (hsame.symm.trans hcrit)).elim
  | some e =>
    obtain ⟨⟨j, op⟩, t⟩ := e
    have hstep := run.2 m ⟨j, op⟩ t he
    have hpost : At r (m + 1) i = regionAt U t i := by simp [At, Path.poststate he]
    rw [hpost] at hcrit
    by_cases hij : i = j
    · subst j
      cases op with
      | port d b =>
        cases d with
        | input =>
          change Request at b
          have hdst : regionAt U t i = b.target := (U.sends hstep.2.1).2
          rw [hdst] at hcrit
          cases b <;> cases hcrit
        | output =>
          change Reply at b
          have hdst : regionAt U t i = b.target := U.receives hstep.2.1
          rw [hdst] at hcrit
          cases b with
          | grant => exact ⟨t, he⟩
          | done => cases hcrit
      | internal a => nomatch a
      | access x a =>
        have hsame : regionAt U t i = At r m i := congrArg U.region hstep.2.1
        exact (hnot (hsame.symm.trans hcrit)).elim
      | user a => nomatch a
    · have hsame : regionAt U t i = At r m i := closed_step_region_ne hstep hij
      exact (hnot (hsame.symm.trans hcrit)).elim

private theorem current_critical_grant {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {s : Nat} {i : Fin n} (hcrit : At r s i = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∀ u, g < u → u < s → ¬ RequestAt r u i .release := by
  induction s with
  | zero =>
    have hrem : At r 0 i = .remainder := U.remainder (run.1.2 i)
    rw [hrem] at hcrit
    cases hcrit
  | succ s ih =>
    by_cases hold : At r s i = .critical
    · obtain ⟨g, hgs, hgrant, hno⟩ := ih hold
      refine ⟨g, Nat.lt_succ_of_lt hgs, hgrant, ?_⟩
      intro u hgu hus
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hus) with hlt | rfl
      · exact hno u hgu hlt
      · rintro ⟨t, he⟩
        have hdst : At r (u + 1) i = .exit := by
          rw [At, Path.poststate he]
          exact (U.sends (run.2 u _ t he).2.1).2
        rw [hdst] at hcrit
        cases hcrit
    · exact ⟨s, Nat.lt_succ_self s, critical_entry_grant run hold hcrit, fun _ h1 h2 => by omega⟩

private theorem crit_to_release {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {c : Duration} (hmono : Monotone time) (hret : TimedReturns r time c)
    {s : Nat} {i : Fin n} (hpc : (r.stateAt s).1.proc i = .crit) :
    ∃ m ≥ s, (r.stateAt (m + 1)).1.proc i = exitStartPC (ord.list i).length ∧
      time (m + 1) ≤ time s + c.val := by
  have hcrit : At r s i = .critical := by
    rw [At, (inv_at ord run s).regionAgree i, hpc]
    rfl
  obtain ⟨g, hgs, hgrant, hno⟩ := current_critical_grant run hcrit
  obtain ⟨m, hfirst, hdue⟩ := hret g i hgrant
  have hsm : s ≤ m := by
    by_contra hlt
    exact hno m hfirst.1 (Nat.lt_of_not_ge hlt) hfirst.2.1
  obtain ⟨t, he⟩ := hfirst.2.1
  obtain ⟨_, hres, _⟩ := step_release_of_invariant (inv_at ord run m) (run.2 m _ t he)
  have hpc' : (r.stateAt (m + 1)).1.proc i = exitStartPC (ord.list i).length := by
    rw [Path.poststate he]
    exact hres
  have htime : time (m + 1) ≤ time s + c.val :=
    hdue.trans (add_le_add (hmono (Nat.succ_le_of_lt hgs)) le_rfl)
  exact ⟨m, hsm, hpc', htime⟩

private theorem head_persists_while_trying_until {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {s m : Nat} {i : Fin n} {idx : Fin (ord.list i).length}
    (hsm : s ≤ m)
    (hstay : ∀ w, s ≤ w → w ≤ m → (r.stateAt w).1.proc i = .trying idx)
    (hhead : ((r.stateAt s).1.heap (resAt ord i idx)).head? = some i) :
    ((r.stateAt m).1.heap (resAt ord i idx)).head? = some i := by
  have haux : ∀ w, s ≤ w → w ≤ m →
      ((r.stateAt w).1.heap (resAt ord i idx)).head? = some i := by
    intro w hsw hwm
    revert hwm
    induction hsw with
    | refl =>
      intro _
      exact hhead
    | @step u hsu ih =>
      intro husm
      have ih' := ih (Nat.le_of_lt husm)
      cases he : r.events.get? u with
      | none =>
        have hst : r.stateAt (u + 1) = r.stateAt u := by simp [Path.stateAt, he]
        rw [hst]
        exact ih'
      | some e =>
        obtain ⟨a, t⟩ := e
        have hpc_u : (r.stateAt u).1.proc i = .trying idx := hstay u hsu (Nat.le_of_lt husm)
        have hnext := head_persists_while_trying (inv_at ord run u) (run.2 u a t he) hpc_u ih'
        rw [Path.poststate he]
        exact hnext
  exact haux m hsm le_rfl

private theorem firstFrom_grant_of_trying_until {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {s j : Nat} {i : Fin n}
    (hsj : s ≤ j)
    (hgrant : ReplyAt r j i .grant)
    (htry : ∀ w, s ≤ w → w ≤ j → At r w i = .trying) :
    FirstFrom (fun l => ReplyAt r l i .grant) s j := by
  refine ⟨hsj, hgrant, ?_⟩
  intro l hsl hlj ⟨t, he⟩
  have hcrit : At r (l + 1) i = .critical := by
    rw [At, Path.poststate he]
    exact U.receives (run.2 l _ t he).2.1
  have htry_l1 : At r (l + 1) i = .trying :=
    htry (l + 1) (Nat.le_trans hsl (Nat.le_succ l)) hlj
  rw [hcrit] at htry_l1
  cases htry_l1

private theorem firstFrom_done_of_exit_until {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {s j : Nat} {i : Fin n}
    (hsj : s ≤ j)
    (hdone : ReplyAt r j i .done)
    (hexit : ∀ w, s ≤ w → w ≤ j → At r w i = .exit) :
    FirstFrom (fun l => ReplyAt r l i .done) s j := by
  refine ⟨hsj, hdone, ?_⟩
  intro l hsl hlj ⟨t, he⟩
  have hrem : At r (l + 1) i = .remainder := by
    rw [At, Path.poststate he]
    exact U.receives (run.2 l _ t he).2.1
  have hexit_l1 : At r (l + 1) i = .exit :=
    hexit (l + 1) (Nat.le_trans hsl (Nat.le_succ l)) hlj
  rw [hrem] at hexit_l1
  cases hexit_l1

private theorem timedService_mono {n : Nat} {M : Signature n}
    {U : Collection M} {r : Path (Config U) (Label M)} {time : Nat → ℝ≥0}
    {b : Reply} {B₁ B₂ : ℝ≥0} (h : TimedService r time b B₁) (hle : B₁ ≤ B₂) :
    TimedService r time b B₂ := by
  intro s i hreq
  obtain ⟨j, hfirst, hdue⟩ := h s i hreq
  exact ⟨j, hfirst, hdue.trans (add_le_add le_rfl hle)⟩

private theorem tryingTimeBound_mono {n : Nat} {M : Signature n} {A : Machine M}
    {U : Collection M} {P : TaskPartition (closed A U)} {ℓ c : Duration} {B₁ B₂ : ℝ≥0}
    (h : TryingTimeBound P ℓ c B₁) (hle : B₁ ≤ B₂) :
    TryingTimeBound P ℓ c B₂ :=
  fun r fair time hpt hret => timedService_mono (h r fair time hpt hret) hle

/-! ### Exit Cleanup Bounds and Unconditional Exit Time Bound -/

private theorem exiting_to_reset_idx {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {j : Fin n} (idx : Fin (ord.list j).length) :
    ∀ (diff : Nat) (s : Nat) (cur : Fin (ord.list j).length),
      cur.val ≤ idx.val → idx.val - cur.val = diff →
      (r.stateAt s).1.proc j = .exiting cur →
      ∃ e ≥ s, j ∉ (r.stateAt (e + 1)).1.heap (resAt ord j idx) ∧
        time (e + 1) ≤ time s + ((diff + 1 : Nat) : ℝ≥0) * ℓ.val := by
  intro diff
  induction diff with
  | zero =>
    intro s cur hle hdiff hpc
    have hcur_eq : cur = idx := Fin.ext (by omega)
    subst hcur_eq
    have hact : Active (At r s j) :=
      active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
    obtain ⟨e, hse, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed run hpt hact
    have hpc_e : (r.stateAt e).1.proc j = .exiting cur := (hstay e hse le_rfl).1.trans hpc
    obtain ⟨_, _, _, _, hnotmem, _⟩ := reset_effect (inv_at ord run e) hpc_e hown (run.2 e a t he)
    refine ⟨e, hse, ?_, ?_⟩
    · rw [Path.poststate he]
      exact hnotmem
    · simpa using htime
  | succ d ih =>
    intro s cur hle hdiff hpc
    have hlt : cur.val + 1 < (ord.list j).length := by
      have := idx.isLt; omega
    have hact : Active (At r s j) :=
      active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
    obtain ⟨m, hsm, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed run hpt hact
    have hpc_m : (r.stateAt m).1.proc j = .exiting cur := (hstay m hsm le_rfl).1.trans hpc
    obtain ⟨_, hnext_t, _, _, _, _⟩ := reset_effect (inv_at ord run m) hpc_m hown (run.2 m a t he)
    have hpc_m1 : (r.stateAt (m + 1)).1.proc j = .exiting ⟨cur.val + 1, hlt⟩ := by
      rw [Path.poststate he, hnext_t, nextExitPC_of_lt hlt]
    obtain ⟨e, hme, hnotmem, htime2⟩ :=
      ih (m + 1) ⟨cur.val + 1, hlt⟩ (by dsimp; omega) (by dsimp; omega) hpc_m1
    refine ⟨e, Nat.le_trans hsm (Nat.le_trans (Nat.le_succ m) hme), hnotmem, ?_⟩
    calc time (e + 1)
        ≤ time (m + 1) + ((d + 1 : Nat) : ℝ≥0) * ℓ.val := htime2
      _ ≤ (time s + ℓ.val) + ((d + 1 : Nat) : ℝ≥0) * ℓ.val := add_le_add htime le_rfl
      _ = time s + (ℓ.val + ((d + 1 : Nat) : ℝ≥0) * ℓ.val) := by rw [add_assoc]
      _ = time s + (((d + 1 : Nat) : ℝ≥0) + 1) * ℓ.val := by
            rw [add_comm ℓ.val, add_mul, one_mul]
      _ = time s + ((d + 2 : Nat) : ℝ≥0) * ℓ.val := by rw [← Nat.cast_succ]

private theorem exiting_to_reset_idx_k {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {s : Nat} {j : Fin n} {cur idx : Fin (ord.list j).length}
    (hle : cur.val ≤ idx.val) (hpc : (r.stateAt s).1.proc j = .exiting cur) :
    ∃ e ≥ s, j ∉ (r.stateAt (e + 1)).1.heap (resAt ord j idx) ∧
      time (e + 1) ≤ time s + (k : ℝ≥0) * ℓ.val := by
  obtain ⟨e, hse, hnotmem, htime⟩ :=
    exiting_to_reset_idx run hpt idx (idx.val - cur.val) s cur hle rfl hpc
  have hbound : idx.val - cur.val + 1 ≤ k := by
    have hidx := idx.isLt
    have hlen := ord.length_le_k j
    omega
  refine ⟨e, hse, hnotmem, htime.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbound) zero_le

private theorem crit_to_reset_idx {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c)
    {s : Nat} {j : Fin n} (idx : Fin (ord.list j).length)
    (hpc : (r.stateAt s).1.proc j = .crit) :
    ∃ e ≥ s, j ∉ (r.stateAt (e + 1)).1.heap (resAt ord j idx) ∧
      time (e + 1) ≤ time s + (c.val + (k : ℝ≥0) * ℓ.val) := by
  obtain ⟨m, hsm, hpc_m1, htime1⟩ := crit_to_release run hpt.1.mono hret hpc
  have hpos : 0 < (ord.list j).length := Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt
  rw [exitStartPC_of_pos hpos] at hpc_m1
  obtain ⟨e, hme, hnotmem, htime2⟩ :=
    exiting_to_reset_idx_k run hpt (cur := ⟨0, hpos⟩) (idx := idx) (Nat.zero_le _) hpc_m1
  refine ⟨e, Nat.le_trans hsm (Nat.le_trans (Nat.le_succ m) hme), hnotmem, ?_⟩
  calc time (e + 1)
      ≤ time (m + 1) + (k : ℝ≥0) * ℓ.val := htime2
    _ ≤ (time s + c.val) + (k : ℝ≥0) * ℓ.val := add_le_add htime1 le_rfl
    _ = time s + (c.val + (k : ℝ≥0) * ℓ.val) := by rw [add_assoc]

private theorem leaveTry_to_reset_idx {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c)
    {s : Nat} {j : Fin n} (idx : Fin (ord.list j).length)
    (hpc : (r.stateAt s).1.proc j = .leaveTry) :
    ∃ e ≥ s, j ∉ (r.stateAt (e + 1)).1.heap (resAt ord j idx) ∧
      time (e + 1) ≤ time s + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) := by
  have hact : Active (At r s j) :=
    active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
  obtain ⟨m, hsm, a, t, he, hown, hstay, htime1⟩ := next_owned_step_timed run hpt hact
  have hpc_m : (r.stateAt m).1.proc j = .leaveTry := (hstay m hsm le_rfl).1.trans hpc
  obtain ⟨_, hcrit_t, _, _⟩ := grant_effect hpc_m hown (run.2 m a t he)
  have hcrit_m1 : (r.stateAt (m + 1)).1.proc j = .crit := by
    rw [Path.poststate he]
    exact hcrit_t
  obtain ⟨e, hme, hnotmem, htime2⟩ := crit_to_reset_idx run hpt hret idx hcrit_m1
  refine ⟨e, Nat.le_trans hsm (Nat.le_trans (Nat.le_succ m) hme), hnotmem, ?_⟩
  calc time (e + 1)
      ≤ time (m + 1) + (c.val + (k : ℝ≥0) * ℓ.val) := htime2
    _ ≤ (time s + ℓ.val) + (c.val + (k : ℝ≥0) * ℓ.val) := add_le_add htime1 le_rfl
    _ = time s + (ℓ.val + (c.val + (k : ℝ≥0) * ℓ.val)) := by rw [add_assoc]
    _ = time s + (c.val + ((k : ℝ≥0) * ℓ.val + ℓ.val)) := by
          rw [add_comm ℓ.val (c.val + (k : ℝ≥0) * ℓ.val), add_assoc]
    _ = time s + (c.val + (((k : ℝ≥0) + 1) * ℓ.val)) := by rw [add_mul, one_mul]
    _ = time s + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) := by rw [← Nat.cast_succ]

private theorem exiting_to_leaveExit {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {i : Fin n} :
    ∀ (diff : Nat) (s : Nat) (cur : Fin (ord.list i).length),
      (ord.list i).length - cur.val = diff + 1 →
      (r.stateAt s).1.proc i = .exiting cur →
      ∃ t ≥ s, (r.stateAt t).1.proc i = .leaveExit ∧
        (∀ w, s ≤ w → w ≤ t → At r w i = .exit) ∧
        time t ≤ time s + ((diff + 1 : Nat) : ℝ≥0) * ℓ.val := by
  intro diff
  induction diff with
  | zero =>
    intro s cur hdiff hpc
    have hlast : cur.val + 1 = (ord.list i).length := by
      have := cur.isLt; omega
    have hact : Active (At r s i) :=
      active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
    have hexit_s : At r s i = .exit := by
      rw [At, (inv_at ord run s).regionAgree i, hpc]; rfl
    obtain ⟨m, hsm, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed run hpt hact
    have hpc_m : (r.stateAt m).1.proc i = .exiting cur := (hstay m hsm le_rfl).1.trans hpc
    obtain ⟨_, hnext_t, _, _, _, _⟩ := reset_effect (inv_at ord run m) hpc_m hown (run.2 m a t he)
    have hpc_m1 : (r.stateAt (m + 1)).1.proc i = .leaveExit := by
      rw [Path.poststate he, hnext_t, nextExitPC_of_last hlast]
    refine ⟨m + 1, Nat.le_trans hsm (Nat.le_succ m), hpc_m1, ?_, by simpa using htime⟩
    intro w hsw hwm1
    rcases Nat.lt_or_eq_of_le hwm1 with hlt | rfl
    · exact (hstay w hsw (Nat.le_of_lt_succ hlt)).2.trans hexit_s
    · rw [At, (inv_at ord run (m + 1)).regionAgree i, hpc_m1]; rfl
  | succ d ih =>
    intro s cur hdiff hpc
    have hlt : cur.val + 1 < (ord.list i).length := by
      have := cur.isLt; omega
    have hact : Active (At r s i) :=
      active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
    have hexit_s : At r s i = .exit := by
      rw [At, (inv_at ord run s).regionAgree i, hpc]; rfl
    obtain ⟨m, hsm, a, t, he, hown, hstay, htime1⟩ := next_owned_step_timed run hpt hact
    have hpc_m : (r.stateAt m).1.proc i = .exiting cur := (hstay m hsm le_rfl).1.trans hpc
    obtain ⟨_, hnext_t, _, _, _, _⟩ := reset_effect (inv_at ord run m) hpc_m hown (run.2 m a t he)
    have hpc_m1 : (r.stateAt (m + 1)).1.proc i = .exiting ⟨cur.val + 1, hlt⟩ := by
      rw [Path.poststate he, hnext_t, nextExitPC_of_lt hlt]
    obtain ⟨v, hmv, hv_pc, hv_exit, htime2⟩ :=
      ih (m + 1) ⟨cur.val + 1, hlt⟩ (by dsimp; omega) hpc_m1
    refine ⟨v, Nat.le_trans hsm (Nat.le_trans (Nat.le_succ m) hmv), hv_pc, ?_, ?_⟩
    · intro w hsw hwv
      rcases le_or_gt w m with hwm | hmw
      · exact (hstay w hsw hwm).2.trans hexit_s
      · exact hv_exit w hmw hwv
    · calc time v
          ≤ time (m + 1) + ((d + 1 : Nat) : ℝ≥0) * ℓ.val := htime2
        _ ≤ (time s + ℓ.val) + ((d + 1 : Nat) : ℝ≥0) * ℓ.val := add_le_add htime1 le_rfl
        _ = time s + (ℓ.val + ((d + 1 : Nat) : ℝ≥0) * ℓ.val) := by rw [add_assoc]
        _ = time s + (((d + 1 : Nat) : ℝ≥0) + 1) * ℓ.val := by
              rw [add_comm ℓ.val, add_mul, one_mul]
        _ = time s + ((d + 2 : Nat) : ℝ≥0) * ℓ.val := by rw [← Nat.cast_succ]

/-- Unconditional exit-region time bound for the Coloring algorithm: releasing
at most `k` held cells followed by `done` takes at most `(k + 1) * ℓ`. -/
theorem exitTimeBound {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ : Duration) :
    ExitTimeBound P ℓ (((k + 1 : Nat) : ℝ≥0) * ℓ.val) := by
  intro r fair time hpt e i ⟨t0, he0⟩
  obtain ⟨_, hpc_t0, _, _, _, hreg_t0, _⟩ :=
    step_release_of_invariant (inv_at ord fair.1 e) (fair.1.2 e _ t0 he0)
  have hpc_e1 : (r.stateAt (e + 1)).1.proc i = exitStartPC (ord.list i).length := by
    rw [Path.poststate he0]; exact hpc_t0
  have hexit_e1 : At r (e + 1) i = .exit := by
    rw [At, Path.poststate he0]; exact hreg_t0
  by_cases hpos : 0 < (ord.list i).length
  · rw [exitStartPC_of_pos hpos] at hpc_e1
    obtain ⟨v, hev, hv_pc, hv_exit, htime1⟩ :=
      exiting_to_leaveExit fair.1 hpt ((ord.list i).length - 1) (e + 1) ⟨0, hpos⟩
        (by dsimp; omega) hpc_e1
    have hact_v : Active (At r v i) :=
      active_of_pc fair.1 (by rw [hv_pc]; exact ⟨by simp, by simp⟩)
    have hexit_v : At r v i = .exit := by
      rw [At, (inv_at ord fair.1 v).regionAgree i, hv_pc]; rfl
    obtain ⟨j, hvj, a, t, he, hown, hstay, htime2⟩ := next_owned_step_timed fair.1 hpt hact_v
    have hpc_j : (r.stateAt j).1.proc i = .leaveExit := (hstay j hvj le_rfl).1.trans hv_pc
    obtain ⟨ha, _, _, _⟩ := done_effect hpc_j hown (fair.1.2 j a t he)
    subst ha
    have hexit_all : ∀ w, e + 1 ≤ w → w ≤ j → At r w i = .exit := by
      intro w hew hwj
      rcases Nat.le_total w v with hwv | hvw
      · exact hv_exit w hew hwv
      · exact (hstay w hvw hwj).2.trans hexit_v
    have hlen_le : (ord.list i).length - 1 + 1 + 1 ≤ k + 1 := by
      have := ord.length_le_k i; omega
    refine ⟨j, firstFrom_done_of_exit_until fair.1 (Nat.le_trans hev hvj) ⟨t, he⟩ hexit_all, ?_⟩
    calc time (j + 1)
        ≤ time v + ℓ.val := htime2
      _ ≤ (time (e + 1) + (((ord.list i).length - 1 + 1 : Nat) : ℝ≥0) * ℓ.val) + ℓ.val :=
            add_le_add htime1 le_rfl
      _ = time (e + 1) + ((((ord.list i).length - 1 + 1 : Nat) : ℝ≥0) * ℓ.val + ℓ.val) := by
            rw [add_assoc]
      _ = time (e + 1) + ((((ord.list i).length - 1 + 1 : Nat) : ℝ≥0) + 1) * ℓ.val := by
            rw [add_mul, one_mul]
      _ = time (e + 1) + (((ord.list i).length - 1 + 1 + 1 : Nat) : ℝ≥0) * ℓ.val := by
            rw [← Nat.cast_succ]
      _ ≤ time (e + 1) + ((k + 1 : Nat) : ℝ≥0) * ℓ.val :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_le) zero_le)
  · simp [exitStartPC, hpos] at hpc_e1
    have hact : Active (At r (e + 1) i) :=
      active_of_pc fair.1 (by rw [hpc_e1]; exact ⟨by simp, by simp⟩)
    obtain ⟨j, hej, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed fair.1 hpt hact
    have hpc_j : (r.stateAt j).1.proc i = .leaveExit := (hstay j hej le_rfl).1.trans hpc_e1
    obtain ⟨ha, _, _, _⟩ := done_effect hpc_j hown (fair.1.2 j a t he)
    subst ha
    have hexit_all : ∀ w, e + 1 ≤ w → w ≤ j → At r w i = .exit :=
      fun w hew hwj => (hstay w hew hwj).2.trans hexit_e1
    refine ⟨j, firstFrom_done_of_exit_until fair.1 hej ⟨t, he⟩ hexit_all, ?_⟩
    have h1 : ℓ.val ≤ ((k + 1 : Nat) : ℝ≥0) * ℓ.val := by
      calc ℓ.val = ((1 : Nat) : ℝ≥0) * ℓ.val := by rw [Nat.cast_one, one_mul]
        _ ≤ ((k + 1 : Nat) : ℝ≥0) * ℓ.val :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
    exact htime.trans (add_le_add le_rfl h1)

/-- For `k = 0` colors (empty resource type), exit is just the `done` port step (`≤ ℓ`). -/
theorem exitTimeBound_zero_colors {n : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin 0}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ : Duration) :
    ExitTimeBound P ℓ ℓ.val := by
  have h := exitTimeBound ord U P ℓ
  simpa using h

/-! ### Lemma 11.5: Trying-Region Time Bounds -/

section TryingBounds

private theorem trying_to_leaveTry_of_le_one {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color}
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ 1)
    {U : Collection (sig ord)} {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {i : Fin n} :
    ∀ (diff : Nat) (s : Nat) (cur : Fin (ord.list i).length),
      (ord.list i).length - cur.val = diff + 1 →
      (r.stateAt s).1.proc i = .trying cur →
      ∃ t ≥ s, (r.stateAt t).1.proc i = .leaveTry ∧
        (∀ w, s ≤ w → w ≤ t → At r w i = .trying) ∧
        time t ≤ time s + ((diff + 1 : Nat) : ℝ≥0) * ℓ.val := by
  intro diff
  induction diff with
  | zero =>
    intro s cur hdiff hpc
    have hlast : cur.val + 1 = (ord.list i).length := by
      have := cur.isLt; omega
    have hact : Active (At r s i) :=
      active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
    have htry_s : At r s i = .trying := by
      rw [At, (inv_at ord run s).regionAgree i, hpc]; rfl
    obtain ⟨m, hsm, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed run hpt hact
    have hpc_m : (r.stateAt m).1.proc i = .trying cur := (hstay m hsm le_rfl).1.trans hpc
    have hnext_t : t.1.proc i = nextTryPC cur := by
      rcases poll_effect (inv_at ord run m) hpc_m hown (run.2 m a t he) with
        ⟨hadv, _⟩ | ⟨_, _, _, _, _, hpos, hlt⟩
      · exact hadv
      · have hcard := hm (resAt ord i cur)
        omega
    have hpc_m1 : (r.stateAt (m + 1)).1.proc i = .leaveTry := by
      rw [Path.poststate he, hnext_t, nextTryPC_of_last hlast]
    refine ⟨m + 1, Nat.le_trans hsm (Nat.le_succ m), hpc_m1, ?_, by simpa using htime⟩
    intro w hsw hwm1
    rcases Nat.lt_or_eq_of_le hwm1 with hlt | rfl
    · exact (hstay w hsw (Nat.le_of_lt_succ hlt)).2.trans htry_s
    · rw [At, (inv_at ord run (m + 1)).regionAgree i, hpc_m1]; rfl
  | succ d ih =>
    intro s cur hdiff hpc
    have hlt : cur.val + 1 < (ord.list i).length := by
      have := cur.isLt; omega
    have hact : Active (At r s i) :=
      active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
    have htry_s : At r s i = .trying := by
      rw [At, (inv_at ord run s).regionAgree i, hpc]; rfl
    obtain ⟨m, hsm, a, t, he, hown, hstay, htime1⟩ := next_owned_step_timed run hpt hact
    have hpc_m : (r.stateAt m).1.proc i = .trying cur := (hstay m hsm le_rfl).1.trans hpc
    have hnext_t : t.1.proc i = nextTryPC cur := by
      rcases poll_effect (inv_at ord run m) hpc_m hown (run.2 m a t he) with
        ⟨hadv, _⟩ | ⟨_, _, _, _, _, hpos, hlt'⟩
      · exact hadv
      · have hcard := hm (resAt ord i cur)
        omega
    have hpc_m1 : (r.stateAt (m + 1)).1.proc i = .trying ⟨cur.val + 1, hlt⟩ := by
      rw [Path.poststate he, hnext_t, nextTryPC_of_lt hlt]
    obtain ⟨v, hmv, hv_pc, hv_try, htime2⟩ :=
      ih (m + 1) ⟨cur.val + 1, hlt⟩ (by dsimp; omega) hpc_m1
    refine ⟨v, Nat.le_trans hsm (Nat.le_trans (Nat.le_succ m) hmv), hv_pc, ?_, ?_⟩
    · intro w hsw hwv
      rcases le_or_gt w m with hwm | hmw
      · exact (hstay w hsw hwm).2.trans htry_s
      · exact hv_try w hmw hwv
    · calc time v
          ≤ time (m + 1) + ((d + 1 : Nat) : ℝ≥0) * ℓ.val := htime2
        _ ≤ (time s + ℓ.val) + ((d + 1 : Nat) : ℝ≥0) * ℓ.val := add_le_add htime1 le_rfl
        _ = time s + (ℓ.val + ((d + 1 : Nat) : ℝ≥0) * ℓ.val) := by rw [add_assoc]
        _ = time s + (((d + 1 : Nat) : ℝ≥0) + 1) * ℓ.val := by
              rw [add_comm ℓ.val, add_mul, one_mul]
        _ = time s + ((d + 2 : Nat) : ℝ≥0) * ℓ.val := by rw [← Nat.cast_succ]

/-- Sharp linear bound for `m ≤ 1` (no shared-resource contention): every poll
succeeds immediately at rank 1, giving at most `(k + 1) * ℓ` with zero `c` cost. -/
theorem tryingTimeBound_of_le_one {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ 1)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c (((k + 1 : Nat) : ℝ≥0) * ℓ.val) := by
  intro r fair time hpt _ e i ⟨t0, he0⟩
  obtain ⟨_, hpc_t0, _, _, _, hreg_t0, _⟩ :=
    step_tryEntry_of_invariant (inv_at ord fair.1 e) (fair.1.2 e _ t0 he0)
  have hpc_e1 : (r.stateAt (e + 1)).1.proc i = tryStartPC (ord.list i).length := by
    rw [Path.poststate he0]; exact hpc_t0
  have htry_e1 : At r (e + 1) i = .trying := by
    rw [At, Path.poststate he0]; exact hreg_t0
  by_cases hpos : 0 < (ord.list i).length
  · rw [tryStartPC_of_pos hpos] at hpc_e1
    obtain ⟨v, hev, hv_pc, hv_try, htime1⟩ :=
      trying_to_leaveTry_of_le_one hm fair.1 hpt ((ord.list i).length - 1) (e + 1) ⟨0, hpos⟩
        (by dsimp; omega) hpc_e1
    have hact_v : Active (At r v i) :=
      active_of_pc fair.1 (by rw [hv_pc]; exact ⟨by simp, by simp⟩)
    have htry_v : At r v i = .trying := by
      rw [At, (inv_at ord fair.1 v).regionAgree i, hv_pc]; rfl
    obtain ⟨j, hvj, a, t, he, hown, hstay, htime2⟩ := next_owned_step_timed fair.1 hpt hact_v
    have hpc_j : (r.stateAt j).1.proc i = .leaveTry := (hstay j hvj le_rfl).1.trans hv_pc
    obtain ⟨ha, _, _, _⟩ := grant_effect hpc_j hown (fair.1.2 j a t he)
    subst ha
    have htry_all : ∀ w, e + 1 ≤ w → w ≤ j → At r w i = .trying := by
      intro w hew hwj
      rcases Nat.le_total w v with hwv | hvw
      · exact hv_try w hew hwv
      · exact (hstay w hvw hwj).2.trans htry_v
    have hlen_le : (ord.list i).length - 1 + 1 + 1 ≤ k + 1 := by
      have := ord.length_le_k i; omega
    refine ⟨j, firstFrom_grant_of_trying_until fair.1 (Nat.le_trans hev hvj) ⟨t, he⟩ htry_all, ?_⟩
    calc time (j + 1)
        ≤ time v + ℓ.val := htime2
      _ ≤ (time (e + 1) + (((ord.list i).length - 1 + 1 : Nat) : ℝ≥0) * ℓ.val) + ℓ.val :=
            add_le_add htime1 le_rfl
      _ = time (e + 1) + ((((ord.list i).length - 1 + 1 : Nat) : ℝ≥0) * ℓ.val + ℓ.val) := by
            rw [add_assoc]
      _ = time (e + 1) + ((((ord.list i).length - 1 + 1 : Nat) : ℝ≥0) + 1) * ℓ.val := by
            rw [add_mul, one_mul]
      _ = time (e + 1) + (((ord.list i).length - 1 + 1 + 1 : Nat) : ℝ≥0) * ℓ.val := by
            rw [← Nat.cast_succ]
      _ ≤ time (e + 1) + ((k + 1 : Nat) : ℝ≥0) * ℓ.val :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_le) zero_le)
  · simp [tryStartPC, hpos] at hpc_e1
    have hact : Active (At r (e + 1) i) :=
      active_of_pc fair.1 (by rw [hpc_e1]; exact ⟨by simp, by simp⟩)
    obtain ⟨j, hej, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed fair.1 hpt hact
    have hpc_j : (r.stateAt j).1.proc i = .leaveTry := (hstay j hej le_rfl).1.trans hpc_e1
    obtain ⟨ha, _, _, _⟩ := grant_effect hpc_j hown (fair.1.2 j a t he)
    subst ha
    have htry_all : ∀ w, e + 1 ≤ w → w ≤ j → At r w i = .trying :=
      fun w hew hwj => (hstay w hew hwj).2.trans htry_e1
    refine ⟨j, firstFrom_grant_of_trying_until fair.1 hej ⟨t, he⟩ htry_all, ?_⟩
    have h1 : ℓ.val ≤ ((k + 1 : Nat) : ℝ≥0) * ℓ.val := by
      calc ℓ.val = ((1 : Nat) : ℝ≥0) * ℓ.val := by rw [Nat.cast_one, one_mul]
        _ ≤ ((k + 1 : Nat) : ℝ≥0) * ℓ.val :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
    exact htime.trans (add_le_add le_rfl h1)

/-- Printed `O(c + kℓ)` bound for `m ≤ 1` (valid for all `k` via `max 1 k`). -/
theorem lemma_11_5_m_one {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ 1)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c (((2 : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val)) :=
  tryingTimeBound_mono (tryingTimeBound_of_le_one ord hm U P ℓ c)
    (linearTryingBound_le_printed k ℓ c)

/-- For `k = 0` colors (empty resource type), entry is just the `grant` port step (`≤ ℓ`). -/
theorem tryingTimeBound_zero_colors {n : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin 0}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c ℓ.val := by
  have hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ 1 := fun r₀ => Fin.elim0 (color r₀)
  have h := tryingTimeBound_of_le_one ord hm U P ℓ c
  simpa using h

/-- Inner FIFO rank induction: given a head-release bound `W` on resource
`resAt ord j cur`, a queued waiter `j` at rank `≤ p` reaches head of that
resource within `p * W` while remaining at `trying cur` throughout. -/
private theorem waiter_reaches_head {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {j : Fin n} {cur : Fin (ord.list j).length} {W : ℝ≥0}
    (hheadRel : ∀ (u : Nat) (h : Fin n),
      ((r.stateAt u).1.heap (resAt ord j cur)).head? = some h →
      ∃ e ≥ u, h ∉ (r.stateAt (e + 1)).1.heap (resAt ord j cur) ∧
        time (e + 1) ≤ time u + W) :
    ∀ (p : Nat) (u : Nat),
      (r.stateAt u).1.proc j = .trying cur →
      j ∈ (r.stateAt u).1.heap (resAt ord j cur) →
      FIFOQueue.fifoRank j ((r.stateAt u).1.heap (resAt ord j cur)) ≤ p →
      ∃ v ≥ u, ((r.stateAt v).1.heap (resAt ord j cur)).head? = some j ∧
        (∀ w, u ≤ w → w ≤ v → (r.stateAt w).1.proc j = .trying cur) ∧
        time v ≤ time u + (p : ℝ≥0) * W := by
  classical
  let r₀ := resAt ord j cur
  intro p
  induction p with
  | zero =>
    intro u hpc hmem hrank
    have hzero : FIFOQueue.fifoRank j ((r.stateAt u).1.heap r₀) = 0 := Nat.le_zero.mp hrank
    have hh : ((r.stateAt u).1.heap r₀).head? = some j :=
      FIFOQueue.head?_of_mem_fifoRank_zero hmem hzero
    refine ⟨u, le_rfl, hh, ?_, by simp⟩
    intro w huw hwu
    have : w = u := by omega
    subst this
    exact hpc
  | succ p ih =>
    intro u hpc hmem hrank
    by_cases hhead_j : ((r.stateAt u).1.heap r₀).head? = some j
    · refine ⟨u, le_rfl, hhead_j, ?_, le_add_of_nonneg_right zero_le⟩
      intro w huw hwu
      have : w = u := by omega
      subst this
      exact hpc
    · obtain ⟨h, hhj, hhead_h⟩ := FIFOQueue.exists_head?_of_mem_ne_head? hmem hhead_j
      obtain ⟨e, hue, hnotmem_e, htime_e⟩ := hheadRel u h hhead_h
      have hne_e : ((r.stateAt (e + 1)).1.heap r₀).head? ≠ some h :=
        fun hh => hnotmem_e (FIFOQueue.mem_of_head? hh)
      have hex : ∃ e', u ≤ e' ∧ ((r.stateAt (e' + 1)).1.heap r₀).head? ≠ some h :=
        ⟨e, hue, hne_e⟩
      let e₀ := Nat.find hex
      have he₀_spec : u ≤ e₀ ∧ ((r.stateAt (e₀ + 1)).1.heap r₀).head? ≠ some h :=
        Nat.find_spec hex
      have he₀_le : e₀ ≤ e := Nat.find_min' hex ⟨hue, hne_e⟩
      have hhead_until : ∀ w, u ≤ w → w ≤ e₀ →
          ((r.stateAt w).1.heap r₀).head? = some h := by
        intro w huw hwe₀
        cases w with
        | zero =>
          have : u = 0 := by omega
          subst this
          exact hhead_h
        | succ w' =>
          by_cases hu_eq : u = w' + 1
          · rw [← hu_eq]; exact hhead_h
          · have huw' : u ≤ w' := by omega
            have hw'lt : w' < e₀ := by omega
            have hnot := Nat.find_min hex hw'lt
            by_contra hne
            exact hnot ⟨huw', hne⟩
      have hstay_before : ∀ w, u ≤ w → w ≤ e₀ →
          j ∈ (r.stateAt w).1.heap r₀ ∧
          FIFOQueue.fifoRank j ((r.stateAt w).1.heap r₀) =
            FIFOQueue.fifoRank j ((r.stateAt u).1.heap r₀) ∧
          (r.stateAt w).1.proc j = .trying cur := by
        intro w huw hwe₀
        revert hwe₀
        induction huw with
        | refl =>
          intro _
          exact ⟨hmem, rfl, hpc⟩
        | @step w huw ihw =>
          intro hw1e₀
          have ihw' := ihw (Nat.le_of_lt hw1e₀)
          have hhead_w : ((r.stateAt w).1.heap r₀).head? = some h :=
            hhead_until w huw (Nat.le_of_lt hw1e₀)
          have hhead_w1 : ((r.stateAt (w + 1)).1.heap r₀).head? = some h :=
            hhead_until (w + 1) (Nat.le_trans huw (Nat.le_succ w)) hw1e₀
          cases he : r.events.get? w with
          | none =>
            have hst : r.stateAt (w + 1) = r.stateAt w := by simp [Path.stateAt, he]
            rw [hst]
            exact ihw'
          | some ev =>
            obtain ⟨a, t⟩ := ev
            have hstep := run.2 w a t he
            have hinv_w := inv_at ord run w
            have hnh_w : ((r.stateAt w).1.heap r₀).head? ≠ some j := by
              rw [hhead_w]
              intro heq
              exact hhj (Option.some.inj heq)
            rcases fifoRank_persists_or_head_dequeued hinv_w hstep ihw'.1 hnh_w with
              ⟨hmem_t, hrank_t, _⟩ |
              ⟨j', _, hj'head, _, _, _, _, _, _, hdeq, _, _⟩
            · have hmem_w1 : j ∈ (r.stateAt (w + 1)).1.heap r₀ := by
                rw [Path.poststate he]; exact hmem_t
              have hrank_w1 : FIFOQueue.fifoRank j ((r.stateAt (w + 1)).1.heap r₀) =
                  FIFOQueue.fifoRank j ((r.stateAt u).1.heap r₀) := by
                rw [Path.poststate he, hrank_t, ihw'.2.1]
              have hnh_w1 : ((r.stateAt (w + 1)).1.heap r₀).head? ≠ some j := by
                rw [hhead_w1]
                intro heq
                exact hhj (Option.some.inj heq)
              obtain ⟨idx', hidx', hpc_w1⟩ :=
                (inv_at ord run (w + 1)).waiter_pc_of_mem_not_head hmem_w1 hnh_w1
              have hcur' : idx' = cur := resAt_injective ord j hidx'
              rw [hcur'] at hpc_w1
              exact ⟨hmem_w1, hrank_w1, hpc_w1⟩
            · have hj'eq : j' = h := Option.some.inj (hj'head.symm.trans hhead_w)
              subst j'
              have hnotmem_t : h ∉ t.1.heap r₀ := by
                rw [hdeq]
                exact FIFOQueue.not_mem_dequeue_of_head? (hinv_w.queueNoDup r₀) hhead_w
              have hhead_t : (t.1.heap r₀).head? = some h := by
                rw [← Path.poststate he]; exact hhead_w1
              exact False.elim (hnotmem_t (FIFOQueue.mem_of_head? hhead_t))
      obtain ⟨hmem_e₀, hrank_e₀, hpc_e₀⟩ := hstay_before e₀ he₀_spec.1 le_rfl
      have hhead_e₀ : ((r.stateAt e₀).1.heap r₀).head? = some h :=
        hhead_until e₀ he₀_spec.1 le_rfl
      have hnh_e₀ : ((r.stateAt e₀).1.heap r₀).head? ≠ some j := by
        rw [hhead_e₀]
        intro heq
        exact hhj (Option.some.inj heq)
      have hstep_drop : j ∈ (r.stateAt (e₀ + 1)).1.heap r₀ ∧
          FIFOQueue.fifoRank j ((r.stateAt (e₀ + 1)).1.heap r₀) ≤ p ∧
          (r.stateAt (e₀ + 1)).1.proc j = .trying cur := by
        cases he : r.events.get? e₀ with
        | none =>
          have hst : r.stateAt (e₀ + 1) = r.stateAt e₀ := by simp [Path.stateAt, he]
          rw [hst] at he₀_spec
          exact False.elim (he₀_spec.2 hhead_e₀)
        | some ev =>
          obtain ⟨a, t⟩ := ev
          have hstep := run.2 e₀ a t he
          rcases fifoRank_persists_or_head_dequeued (inv_at ord run e₀) hstep hmem_e₀ hnh_e₀ with
            ⟨_, _, hhead_eq⟩ |
            ⟨j', hj'ne, _, haj', _, _, _, _, _, _, hmem_t, hrank_dec⟩
          · have hstay_h : ((r.stateAt (e₀ + 1)).1.heap r₀).head? = some h := by
              rw [Path.poststate he, hhead_eq, hhead_e₀]
            exact False.elim (he₀_spec.2 hstay_h)
          · have hmem_e1 : j ∈ (r.stateAt (e₀ + 1)).1.heap r₀ := by
              rw [Path.poststate he]; exact hmem_t
            have hrank_e1 : FIFOQueue.fifoRank j ((r.stateAt (e₀ + 1)).1.heap r₀) ≤ p := by
              rw [Path.poststate he]
              change FIFOQueue.fifoRank j ((r.stateAt u).1.heap r₀) ≤ p + 1 at hrank
              omega
            have hpc_e1 : (r.stateAt (e₀ + 1)).1.proc j = .trying cur := by
              rw [Path.poststate he]
              exact (closed_step_proc_ne hstep (by rw [haj']; exact Ne.symm hj'ne)).trans hpc_e₀
            exact ⟨hmem_e1, hrank_e1, hpc_e1⟩
      obtain ⟨v, hv_ge, hv_head, hv_stay, hv_time⟩ :=
        ih (e₀ + 1) hstep_drop.2.2 hstep_drop.1 hstep_drop.2.1
      have htime_e₀ : time (e₀ + 1) ≤ time u + W :=
        (hpt.1.mono (Nat.succ_le_succ he₀_le)).trans htime_e
      refine ⟨v, Nat.le_trans he₀_spec.1 (Nat.le_trans (Nat.le_succ e₀) hv_ge), hv_head, ?_, ?_⟩
      · intro w huw hwv
        rcases le_or_gt w e₀ with hwe₀ | he₀w
        · exact (hstay_before w huw hwe₀).2.2
        · exact hv_stay w he₀w hwv
      · calc time v
            ≤ time (e₀ + 1) + (p : ℝ≥0) * W := hv_time
          _ ≤ (time u + W) + (p : ℝ≥0) * W := add_le_add htime_e₀ le_rfl
          _ = time u + (W + (p : ℝ≥0) * W) := by rw [add_assoc]
          _ = time u + ((p : ℝ≥0) + 1) * W := by rw [add_comm W, add_mul, one_mul]
          _ = time u + ((p + 1 : Nat) : ℝ≥0) * W := by rw [← Nat.cast_succ]

/-- Simultaneous descending-color / ascending-FIFO-rank induction proving both
head release bounds (`windowCost + levelCost d`) and trying-loop bounds
(`tryPhaseCost d`) for `m = m' + 1`. -/
private theorem trying_and_release_bounds {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (m' : Nat) (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ m' + 1)
    {U : Collection (sig ord)} {P : TaskPartition (closed (machine ord) U)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c) :
    ∀ d : Nat,
      (∀ (s : Nat) (r₀ : R) (j : Fin n),
        k ≤ (color r₀).val + 1 + d →
        ((r.stateAt s).1.heap r₀).head? = some j →
        ∃ e ≥ s, j ∉ (r.stateAt (e + 1)).1.heap r₀ ∧
          time (e + 1) ≤ time s + (windowCost k ℓ c + levelCost (m' + 1) k ℓ c d)) ∧
      (∀ (s : Nat) (j : Fin n) (cur : Fin (ord.list j).length),
        k ≤ (color (resAt ord j cur)).val + 1 + d →
        (r.stateAt s).1.proc j = .trying cur →
        ∃ t ≥ s, (r.stateAt t).1.proc j = .leaveTry ∧
          (∀ w, s ≤ w → w ≤ t → At r w j = .trying) ∧
          time t ≤ time s + tryPhaseCost m' k ℓ c d) := by
  let ReleaseAtDepth (d : Nat) : Prop :=
    ∀ (s : Nat) (r₀ : R) (j : Fin n),
      k ≤ (color r₀).val + 1 + d →
      ((r.stateAt s).1.heap r₀).head? = some j →
      ∃ e ≥ s, j ∉ (r.stateAt (e + 1)).1.heap r₀ ∧
        time (e + 1) ≤ time s + (windowCost k ℓ c + levelCost (m' + 1) k ℓ c d)
  let TryAtDepth (d : Nat) : Prop :=
    ∀ (s : Nat) (j : Fin n) (cur : Fin (ord.list j).length),
      k ≤ (color (resAt ord j cur)).val + 1 + d →
      (r.stateAt s).1.proc j = .trying cur →
      ∃ t ≥ s, (r.stateAt t).1.proc j = .leaveTry ∧
        (∀ w, s ≤ w → w ≤ t → At r w j = .trying) ∧
        time t ≤ time s + tryPhaseCost m' k ℓ c d
  have hReleaseStep : ∀ d, (∀ d', d' + 1 = d → TryAtDepth d') → ReleaseAtDepth d := by
    intro d hTprev s r₀ j hd hh
    have hwin_k : (k : ℝ≥0) * ℓ.val ≤ windowCost k ℓ c := by
      unfold windowCost
      have hle : (k : ℝ≥0) * ℓ.val ≤ ((k + 2 : Nat) : ℝ≥0) * ℓ.val :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
      exact hle.trans (le_add_of_nonneg_left zero_le)
    have hwin_ck : c.val + (k : ℝ≥0) * ℓ.val ≤ windowCost k ℓ c := by
      unfold windowCost
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le)
    have hwin_ck1 : c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val ≤ windowCost k ℓ c := by
      unfold windowCost
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le)
    have hwin_ell_ck1 : ℓ.val + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) = windowCost k ℓ c := by
      unfold windowCost
      calc ℓ.val + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val)
          = (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) + ℓ.val := by rw [add_comm]
        _ = c.val + (((k + 1 : Nat) : ℝ≥0) * ℓ.val + ℓ.val) := by rw [add_assoc]
        _ = c.val + ((((k + 1 : Nat) : ℝ≥0) + 1) * ℓ.val) := by rw [add_mul, one_mul]
        _ = c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val := by rw [← Nat.cast_succ]
    obtain ⟨idx, hidx, hcases⟩ := (inv_at ord run s).head_phase_classification hh
    rcases hcases with htry_idx | ⟨cur, hlt_idx, htry_cur, hcol_lt⟩ | hleave | hcrit | ⟨cur, hle_cur, hexit⟩
    · -- Head `j` is at `trying idx` (has not yet polled `r₀`)
      have hact : Active (At r s j) :=
        active_of_pc run (by rw [htry_idx]; exact ⟨by simp, by simp⟩)
      obtain ⟨m, hsm, a, t, he, hown, hstay, htime1⟩ := next_owned_step_timed run hpt hact
      have hpc_m : (r.stateAt m).1.proc j = .trying idx := (hstay m hsm le_rfl).1.trans htry_idx
      have hhead_m : ((r.stateAt m).1.heap (resAt ord j idx)).head? = some j := by
        apply head_persists_while_trying_until run hsm
        · intro w hsw hwm
          exact (hstay w hsw hwm).1.trans htry_idx
        · rw [hidx]; exact hh
      have hnext_m1 : (r.stateAt (m + 1)).1.proc j = nextTryPC idx := by
        rw [Path.poststate he]
        exact (poll_advances_of_head hpc_m hhead_m hown (run.2 m a t he)).1
      by_cases hlt : idx.val + 1 < (ord.list j).length
      · rw [nextTryPC_of_lt hlt] at hnext_m1
        have hcol : color r₀ < color (resAt ord j ⟨idx.val + 1, hlt⟩) := by
          rw [← hidx]
          exact color_resAt_lt ord j (Nat.lt_succ_self idx.val)
        have hcol_val : (color r₀).val < (color (resAt ord j ⟨idx.val + 1, hlt⟩)).val := hcol
        have hcol_k : (color (resAt ord j ⟨idx.val + 1, hlt⟩)).val < k :=
          (color (resAt ord j ⟨idx.val + 1, hlt⟩)).isLt
        cases d with
        | zero => omega
        | succ d' =>
          have hd' : k ≤ (color (resAt ord j ⟨idx.val + 1, hlt⟩)).val + 1 + d' := by omega
          obtain ⟨v, hmv, hv_pc, _, htime2⟩ :=
            hTprev d' rfl (m + 1) j ⟨idx.val + 1, hlt⟩ hd' hnext_m1
          obtain ⟨e, hve, hnotmem, htime3⟩ := leaveTry_to_reset_idx run hpt hret idx hv_pc
          refine ⟨e, Nat.le_trans hsm (Nat.le_trans (Nat.le_succ m) (Nat.le_trans hmv hve)),
            by rw [← hidx]; exact hnotmem, ?_⟩
          calc time (e + 1)
              ≤ time v + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) := htime3
            _ ≤ (time (m + 1) + tryPhaseCost m' k ℓ c d') +
                  (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) := add_le_add htime2 le_rfl
            _ ≤ ((time s + ℓ.val) + tryPhaseCost m' k ℓ c d') +
                  (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) :=
                  add_le_add (add_le_add htime1 le_rfl) le_rfl
            _ = time s + (ℓ.val + tryPhaseCost m' k ℓ c d' +
                  (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val)) := by
                  rw [add_assoc (time s), add_assoc (time s)]
            _ ≤ time s + (windowCost k ℓ c + levelCost (m' + 1) k ℓ c (d' + 1)) :=
                  add_le_add le_rfl (tryPhaseCost_poll_crit_exit_le m' k ℓ c d')
      · have hlast : idx.val + 1 = (ord.list j).length := by
          have := idx.isLt; omega
        rw [nextTryPC_of_last hlast] at hnext_m1
        obtain ⟨e, hme, hnotmem, htime2⟩ := leaveTry_to_reset_idx run hpt hret idx hnext_m1
        refine ⟨e, Nat.le_trans hsm (Nat.le_trans (Nat.le_succ m) hme),
          by rw [← hidx]; exact hnotmem, ?_⟩
        calc time (e + 1)
            ≤ time (m + 1) + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) := htime2
          _ ≤ (time s + ℓ.val) + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) := add_le_add htime1 le_rfl
          _ = time s + (ℓ.val + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val)) := by rw [add_assoc]
          _ = time s + windowCost k ℓ c := by rw [hwin_ell_ck1]
          _ ≤ time s + (windowCost k ℓ c + levelCost (m' + 1) k ℓ c d) :=
                add_le_add le_rfl (le_add_of_nonneg_right zero_le)
    · -- Head `j` is at `trying cur` with `color r₀ < color (resAt ord j cur)`
      have hcol_val : (color r₀).val < (color (resAt ord j cur)).val := hcol_lt
      have hcol_k : (color (resAt ord j cur)).val < k := (color (resAt ord j cur)).isLt
      cases d with
      | zero => omega
      | succ d' =>
        have hd' : k ≤ (color (resAt ord j cur)).val + 1 + d' := by omega
        obtain ⟨v, hsv, hv_pc, _, htime1⟩ := hTprev d' rfl s j cur hd' htry_cur
        obtain ⟨e, hve, hnotmem, htime2⟩ := leaveTry_to_reset_idx run hpt hret idx hv_pc
        refine ⟨e, Nat.le_trans hsv hve, by rw [← hidx]; exact hnotmem, ?_⟩
        have hstep_le : tryPhaseCost m' k ℓ c d' + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) ≤
            windowCost k ℓ c + levelCost (m' + 1) k ℓ c (d' + 1) :=
          (add_le_add (le_add_of_nonneg_left zero_le) le_rfl).trans
            (tryPhaseCost_poll_crit_exit_le m' k ℓ c d')
        calc time (e + 1)
            ≤ time v + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) := htime2
          _ ≤ (time s + tryPhaseCost m' k ℓ c d') + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val) :=
                add_le_add htime1 le_rfl
          _ = time s + (tryPhaseCost m' k ℓ c d' + (c.val + ((k + 1 : Nat) : ℝ≥0) * ℓ.val)) := by
                rw [add_assoc]
          _ ≤ time s + (windowCost k ℓ c + levelCost (m' + 1) k ℓ c (d' + 1)) :=
                add_le_add le_rfl hstep_le
    · -- Head `j` is at `leaveTry`
      obtain ⟨e, hse, hnotmem, htime⟩ := leaveTry_to_reset_idx run hpt hret idx hleave
      refine ⟨e, hse, by rw [← hidx]; exact hnotmem, ?_⟩
      exact htime.trans (add_le_add le_rfl (hwin_ck1.trans (le_add_of_nonneg_right zero_le)))
    · -- Head `j` is at `crit`
      obtain ⟨e, hse, hnotmem, htime⟩ := crit_to_reset_idx run hpt hret idx hcrit
      refine ⟨e, hse, by rw [← hidx]; exact hnotmem, ?_⟩
      exact htime.trans (add_le_add le_rfl (hwin_ck.trans (le_add_of_nonneg_right zero_le)))
    · -- Head `j` is at `exiting cur` with `cur ≤ idx`
      obtain ⟨e, hse, hnotmem, htime⟩ := exiting_to_reset_idx_k run hpt hle_cur hexit
      refine ⟨e, hse, by rw [← hidx]; exact hnotmem, ?_⟩
      exact htime.trans (add_le_add le_rfl (hwin_k.trans (le_add_of_nonneg_right zero_le)))
  have hTryStep : ∀ d, ReleaseAtDepth d → (∀ d', d' + 1 = d → TryAtDepth d') → TryAtDepth d := by
    intro d hR hTprev s j cur hd hpc
    let W := windowCost k ℓ c + levelCost (m' + 1) k ℓ c d
    have hact : Active (At r s j) :=
      active_of_pc run (by rw [hpc]; exact ⟨by simp, by simp⟩)
    have htry_s : At r s j = .trying := by
      rw [At, (inv_at ord run s).regionAgree j, hpc]; rfl
    obtain ⟨m₁, hsm₁, a₁, t₁, he₁, hown₁, hstay₁, htime₁⟩ := next_owned_step_timed run hpt hact
    have hpc_m₁ : (r.stateAt m₁).1.proc j = .trying cur := (hstay₁ m₁ hsm₁ le_rfl).1.trans hpc
    have hadvance : ∃ u ≥ s, (r.stateAt u).1.proc j = nextTryPC cur ∧
        (∀ w, s ≤ w → w ≤ u → At r w j = .trying) ∧
        time u ≤ time s + ((m' : ℝ≥0) * W + (2 : ℝ≥0) * ℓ.val) := by
      rcases poll_effect (inv_at ord run m₁) hpc_m₁ hown₁ (run.2 m₁ a₁ t₁ he₁) with
        ⟨hadv, _⟩ | ⟨hstay_pc, hmem_t₁, _, _, _, _, hrank_lt⟩
      · have hpc_m1 : (r.stateAt (m₁ + 1)).1.proc j = nextTryPC cur := by
          rw [Path.poststate he₁]; exact hadv
        refine ⟨m₁ + 1, Nat.le_trans hsm₁ (Nat.le_succ m₁), hpc_m1, ?_, ?_⟩
        · intro w hsw hwm1
          rcases Nat.lt_or_eq_of_le hwm1 with hlt | rfl
          · exact (hstay₁ w hsw (Nat.le_of_lt_succ hlt)).2.trans htry_s
          · rw [At, (inv_at ord run (m₁ + 1)).regionAgree j, hpc_m1, expectedRegion_nextTryPC]
        · have hle : ℓ.val ≤ (m' : ℝ≥0) * W + (2 : ℝ≥0) * ℓ.val := by
            have h12 : ℓ.val ≤ (2 : ℝ≥0) * ℓ.val := by
              rw [two_mul]
              exact le_add_of_nonneg_right zero_le
            exact h12.trans (le_add_of_nonneg_left zero_le)
          exact htime₁.trans (add_le_add le_rfl hle)
      · have hpc_m1 : (r.stateAt (m₁ + 1)).1.proc j = .trying cur := by
          rw [Path.poststate he₁]; exact hstay_pc
        have hmem_m1 : j ∈ (r.stateAt (m₁ + 1)).1.heap (resAt ord j cur) := by
          rw [Path.poststate he₁]; exact hmem_t₁
        have hrank_le : FIFOQueue.fifoRank j ((r.stateAt (m₁ + 1)).1.heap (resAt ord j cur)) ≤ m' := by
          rw [Path.poststate he₁]
          have hcard := hm (resAt ord j cur)
          omega
        obtain ⟨v, hm1v, hv_head, hv_stay, hv_time⟩ :=
          waiter_reaches_head run hpt (cur := cur) (W := W)
            (fun u h hh => hR u (resAt ord j cur) h hd hh)
            m' (m₁ + 1) hpc_m1 hmem_m1 hrank_le
        have hv_pc : (r.stateAt v).1.proc j = .trying cur := hv_stay v hm1v le_rfl
        have hact_v : Active (At r v j) :=
          active_of_pc run (by rw [hv_pc]; exact ⟨by simp, by simp⟩)
        obtain ⟨m₂, hvm₂, a₂, t₂, he₂, hown₂, hstay₂, htime₂⟩ :=
          next_owned_step_timed run hpt hact_v
        have hpc_m₂ : (r.stateAt m₂).1.proc j = .trying cur := (hstay₂ m₂ hvm₂ le_rfl).1.trans hv_pc
        have hhead_m₂ : ((r.stateAt m₂).1.heap (resAt ord j cur)).head? = some j := by
          apply head_persists_while_trying_until run hvm₂
          · intro w hvw hwm₂
            exact (hstay₂ w hvw hwm₂).1.trans hv_pc
          · exact hv_head
        have hpc_m2 : (r.stateAt (m₂ + 1)).1.proc j = nextTryPC cur := by
          rw [Path.poststate he₂]
          exact (poll_advances_of_head hpc_m₂ hhead_m₂ hown₂ (run.2 m₂ a₂ t₂ he₂)).1
        refine ⟨m₂ + 1,
          Nat.le_trans hsm₁ (Nat.le_trans (Nat.le_succ m₁)
            (Nat.le_trans hm1v (Nat.le_trans hvm₂ (Nat.le_succ m₂)))),
          hpc_m2, ?_, ?_⟩
        · intro w hsw hwm2
          rcases le_or_gt w m₁ with hwm₁ | hm₁w
          · exact (hstay₁ w hsw hwm₁).2.trans htry_s
          · rcases Nat.le_total w v with hwv | hvw
            · have hwpc : (r.stateAt w).1.proc j = .trying cur := hv_stay w hm₁w hwv
              rw [At, (inv_at ord run w).regionAgree j, hwpc]; rfl
            · rcases Nat.lt_or_eq_of_le hwm2 with hlt | rfl
              · have hwpc : (r.stateAt w).1.proc j = .trying cur :=
                  (hstay₂ w hvw (Nat.le_of_lt_succ hlt)).1.trans hv_pc
                rw [At, (inv_at ord run w).regionAgree j, hwpc]; rfl
              · rw [At, (inv_at ord run (m₂ + 1)).regionAgree j, hpc_m2, expectedRegion_nextTryPC]
        · calc time (m₂ + 1)
              ≤ time v + ℓ.val := htime₂
            _ ≤ (time (m₁ + 1) + (m' : ℝ≥0) * W) + ℓ.val := add_le_add hv_time le_rfl
            _ ≤ ((time s + ℓ.val) + (m' : ℝ≥0) * W) + ℓ.val :=
                  add_le_add (add_le_add htime₁ le_rfl) le_rfl
            _ = time s + (((m' : ℝ≥0) * W + ℓ.val) + ℓ.val) := by
                  rw [add_assoc (time s), add_comm ℓ.val ((m' : ℝ≥0) * W), add_assoc (time s)]
            _ = time s + ((m' : ℝ≥0) * W + (2 : ℝ≥0) * ℓ.val) := by
                  rw [add_assoc ((m' : ℝ≥0) * W), ← two_mul ℓ.val]
    obtain ⟨u, hsu, hu_pc, hu_try, hu_time⟩ := hadvance
    by_cases hlt : cur.val + 1 < (ord.list j).length
    · rw [nextTryPC_of_lt hlt] at hu_pc
      have hcol : color (resAt ord j cur) < color (resAt ord j ⟨cur.val + 1, hlt⟩) :=
        color_resAt_lt ord j (Nat.lt_succ_self cur.val)
      have hcol_val : (color (resAt ord j cur)).val <
          (color (resAt ord j ⟨cur.val + 1, hlt⟩)).val := hcol
      have hcol_k : (color (resAt ord j ⟨cur.val + 1, hlt⟩)).val < k :=
        (color (resAt ord j ⟨cur.val + 1, hlt⟩)).isLt
      cases d with
      | zero => omega
      | succ d' =>
        have hd' : k ≤ (color (resAt ord j ⟨cur.val + 1, hlt⟩)).val + 1 + d' := by omega
        obtain ⟨t, hut, ht_pc, ht_try, ht_time⟩ :=
          hTprev d' rfl u j ⟨cur.val + 1, hlt⟩ hd' hu_pc
        refine ⟨t, Nat.le_trans hsu hut, ht_pc, ?_, ?_⟩
        · intro w hsw hwt
          rcases Nat.le_total w u with hwu | huw
          · exact hu_try w hsw hwu
          · exact ht_try w huw hwt
        · let A := levelCost (m' + 1) k ℓ c (d' + 1)
          have hTle : tryPhaseCost m' k ℓ c d' ≤ A := tryPhaseCost_le_levelCost m' k ℓ c d'
          calc time t
              ≤ time u + tryPhaseCost m' k ℓ c d' := ht_time
            _ ≤ (time s + ((m' : ℝ≥0) * W + (2 : ℝ≥0) * ℓ.val)) + tryPhaseCost m' k ℓ c d' :=
                  add_le_add hu_time le_rfl
            _ ≤ (time s + ((m' : ℝ≥0) * W + (2 : ℝ≥0) * ℓ.val)) + A :=
                  add_le_add le_rfl hTle
            _ = time s + (((m' : ℝ≥0) * W + (2 : ℝ≥0) * ℓ.val) + A) := by rw [add_assoc]
            _ = time s + (((m' : ℝ≥0) * W + A) + (2 : ℝ≥0) * ℓ.val) := by
                  rw [add_assoc ((m' : ℝ≥0) * W), add_comm ((2 : ℝ≥0) * ℓ.val) A,
                    ← add_assoc ((m' : ℝ≥0) * W)]
            _ = time s + tryPhaseCost m' k ℓ c (d' + 1) := rfl
    · have hlast : cur.val + 1 = (ord.list j).length := by
        have := cur.isLt; omega
      rw [nextTryPC_of_last hlast] at hu_pc
      refine ⟨u, hsu, hu_pc, hu_try, hu_time.trans (add_le_add le_rfl ?_)⟩
      unfold tryPhaseCost
      exact add_le_add (le_add_of_nonneg_right zero_le) le_rfl
  intro d
  induction d with
  | zero =>
    have hTprev : ∀ d', d' + 1 = 0 → TryAtDepth d' := fun _ h => nomatch h
    have hR0 := hReleaseStep 0 hTprev
    exact ⟨hR0, hTryStep 0 hR0 hTprev⟩
  | succ d ih =>
    have hTprev : ∀ d', d' + 1 = d + 1 → TryAtDepth d' := by
      intro d' heq
      have hdeq : d' = d := Nat.succ.inj heq
      subst hdeq
      exact ih.2
    have hR := hReleaseStep (d + 1) hTprev
    exact ⟨hR, hTryStep (d + 1) hR hTprev⟩

/-- Exact geometric-cost trying-region time bound for `1 ≤ m` and `1 ≤ k`:
`geometricCost m k * (c + (k + 2) * ℓ)`. -/
theorem tryingTimeBound_of_pos {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (m : Nat) (hm1 : 1 ≤ m) (hk1 : 1 ≤ k)
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ m)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c ((geometricCost m k : ℝ≥0) * windowCost k ℓ c) := by
  intro r fair time hpt hret e i ⟨t0, he0⟩
  obtain ⟨_, hpc_t0, _, _, _, hreg_t0, _⟩ :=
    step_tryEntry_of_invariant (inv_at ord fair.1 e) (fair.1.2 e _ t0 he0)
  have hpc_e1 : (r.stateAt (e + 1)).1.proc i = tryStartPC (ord.list i).length := by
    rw [Path.poststate he0]; exact hpc_t0
  have htry_e1 : At r (e + 1) i = .trying := by
    rw [At, Path.poststate he0]; exact hreg_t0
  cases m with
  | zero => omega
  | succ m' =>
    cases k with
    | zero => omega
    | succ k' =>
      by_cases hpos : 0 < (ord.list i).length
      · rw [tryStartPC_of_pos hpos] at hpc_e1
        have hT := (trying_and_release_bounds ord m' hm fair.1 hpt hret k').2
        have hdk : k' + 1 ≤ (color (resAt ord i ⟨0, hpos⟩)).val + 1 + k' := by omega
        obtain ⟨v, hev, hv_pc, hv_try, htime1⟩ := hT (e + 1) i ⟨0, hpos⟩ hdk hpc_e1
        have hact_v : Active (At r v i) :=
          active_of_pc fair.1 (by rw [hv_pc]; exact ⟨by simp, by simp⟩)
        have htry_v : At r v i = .trying := by
          rw [At, (inv_at ord fair.1 v).regionAgree i, hv_pc]; rfl
        obtain ⟨j, hvj, a, t, he, hown, hstay, htime2⟩ :=
          next_owned_step_timed fair.1 hpt hact_v
        have hpc_j : (r.stateAt j).1.proc i = .leaveTry := (hstay j hvj le_rfl).1.trans hv_pc
        obtain ⟨ha, _, _, _⟩ := grant_effect hpc_j hown (fair.1.2 j a t he)
        subst ha
        have htry_all : ∀ w, e + 1 ≤ w → w ≤ j → At r w i = .trying := by
          intro w hew hwj
          rcases Nat.le_total w v with hwv | hvw
          · exact hv_try w hew hwv
          · exact (hstay w hvw hwj).2.trans htry_v
        refine ⟨j, firstFrom_grant_of_trying_until fair.1 (Nat.le_trans hev hvj) ⟨t, he⟩ htry_all, ?_⟩
        calc time (j + 1)
            ≤ time v + ℓ.val := htime2
          _ ≤ (time (e + 1) + tryPhaseCost m' (k' + 1) ℓ c k') + ℓ.val :=
                add_le_add htime1 le_rfl
          _ = time (e + 1) + (tryPhaseCost m' (k' + 1) ℓ c k' + ℓ.val) := by rw [add_assoc]
          _ ≤ time (e + 1) + levelCost (m' + 1) (k' + 1) ℓ c (k' + 1) :=
                add_le_add le_rfl (tryPhaseCost_add_ell_le_levelCost m' (k' + 1) hk1 ℓ c k')
          _ = time (e + 1) + (geometricCost (m' + 1) (k' + 1) : ℝ≥0) * windowCost (k' + 1) ℓ c := by
                rw [levelCost_eq_geometricCost]
      · simp [tryStartPC, hpos] at hpc_e1
        have hact : Active (At r (e + 1) i) :=
          active_of_pc fair.1 (by rw [hpc_e1]; exact ⟨by simp, by simp⟩)
        obtain ⟨j, hej, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed fair.1 hpt hact
        have hpc_j : (r.stateAt j).1.proc i = .leaveTry := (hstay j hej le_rfl).1.trans hpc_e1
        obtain ⟨ha, _, _, _⟩ := grant_effect hpc_j hown (fair.1.2 j a t he)
        subst ha
        have htry_all : ∀ w, e + 1 ≤ w → w ≤ j → At r w i = .trying :=
          fun w hew hwj => (hstay w hew hwj).2.trans htry_e1
        refine ⟨j, firstFrom_grant_of_trying_until fair.1 hej ⟨t, he⟩ htry_all, ?_⟩
        have hgeo : 1 ≤ geometricCost (m' + 1) (k' + 1) := one_le_geometricCost hm1 hk1
        have hwin : ℓ.val ≤ windowCost (k' + 1) ℓ c := by
          unfold windowCost
          have h1 : ℓ.val ≤ ((k' + 1 + 2 : Nat) : ℝ≥0) * ℓ.val := by
            calc ℓ.val = ((1 : Nat) : ℝ≥0) * ℓ.val := by rw [Nat.cast_one, one_mul]
              _ ≤ ((k' + 1 + 2 : Nat) : ℝ≥0) * ℓ.val :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
          exact h1.trans (le_add_of_nonneg_left zero_le)
        have hbound : ℓ.val ≤ (geometricCost (m' + 1) (k' + 1) : ℝ≥0) * windowCost (k' + 1) ℓ c := by
          calc ℓ.val = ((1 : Nat) : ℝ≥0) * ℓ.val := by rw [Nat.cast_one, one_mul]
            _ ≤ ((1 : Nat) : ℝ≥0) * windowCost (k' + 1) ℓ c :=
                mul_le_mul_of_nonneg_left hwin zero_le
            _ ≤ (geometricCost (m' + 1) (k' + 1) : ℝ≥0) * windowCost (k' + 1) ℓ c :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgeo) zero_le
        exact htime.trans (add_le_add le_rfl hbound)

end TryingBounds

/-- **Lemma 11.5 (unified form)** (Lynch §11.3.3, pp. 352–353): for any `m, k : Nat`
with `∀ r, (usersOf needs r).card ≤ m`, every trying episode completes within
`tryingBound m k ℓ c`. -/
theorem lemma_11_5 {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (m : Nat) (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ m)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c (tryingBound m k ℓ c) := by
  cases k with
  | zero =>
    have h0 := tryingTimeBound_zero_colors ord U P ℓ c
    refine tryingTimeBound_mono h0 ?_
    unfold tryingBound windowCost
    have hgeo : 1 ≤ geometricCost (max 1 m) (max 1 0) :=
      one_le_geometricCost (le_max_left 1 m) (le_max_left 1 0)
    have hwin : ℓ.val ≤ c.val + ((0 + 2 : Nat) : ℝ≥0) * ℓ.val := by
      have h1 : ℓ.val ≤ ((0 + 2 : Nat) : ℝ≥0) * ℓ.val := by
        calc ℓ.val = ((1 : Nat) : ℝ≥0) * ℓ.val := by rw [Nat.cast_one, one_mul]
          _ ≤ ((0 + 2 : Nat) : ℝ≥0) * ℓ.val :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
      exact h1.trans (le_add_of_nonneg_left zero_le)
    calc ℓ.val = ((1 : Nat) : ℝ≥0) * ℓ.val := by rw [Nat.cast_one, one_mul]
      _ ≤ ((1 : Nat) : ℝ≥0) * (c.val + ((0 + 2 : Nat) : ℝ≥0) * ℓ.val) :=
          mul_le_mul_of_nonneg_left hwin zero_le
      _ ≤ (geometricCost (max 1 m) (max 1 0) : ℝ≥0) * (c.val + ((0 + 2 : Nat) : ℝ≥0) * ℓ.val) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgeo) zero_le
  | succ k' =>
    have hk1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
    have hm_max : ∀ r₀ : R, (usersOf needs r₀).card ≤ max 1 m :=
      fun r₀ => Nat.le_trans (hm r₀) (le_max_right 1 m)
    have hpos := tryingTimeBound_of_pos ord (max 1 m) (le_max_left 1 m) hk1 hm_max U P ℓ c
    have hkmax : max 1 (k' + 1) = k' + 1 := Nat.max_eq_right hk1
    unfold tryingBound
    rw [hkmax]
    exact hpos

/-- **Lemma 11.5 (exact geometric sum form)**: for `1 ≤ m` and `1 ≤ k`, the
trying-region time bound is `(∑ j ∈ Finset.range k, m ^ (j + 1)) * (c + (k + 2) * ℓ)`. -/
theorem lemma_11_5_sum {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (m : Nat) (hm1 : 1 ≤ m) (hk1 : 1 ≤ k)
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ m)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c
      (((∑ j ∈ Finset.range k, m ^ (j + 1) : Nat) : ℝ≥0) *
        (c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val)) := by
  rw [← tryingBound_eq_sum hm1 hk1 ℓ c]
  exact lemma_11_5 ord m hm U P ℓ c

/-- **Lemma 11.5 (geometric-sum upper bound for `m ≥ 2`, `k ≥ 1`)**:
`2 * m ^ k * (c + (k + 2) * ℓ)`. -/
theorem lemma_11_5_asymptotic {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (m : Nat) (hm2 : 2 ≤ m) (hk1 : 1 ≤ k)
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ m)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c
      (((2 * m ^ k : Nat) : ℝ≥0) * (c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val)) :=
  tryingTimeBound_mono (lemma_11_5 ord m hm U P ℓ c) (tryingBound_le_asymptotic hm2 hk1 ℓ c)

/-- **Lemma 11.5 (printed `O(m ^ k * (c + kℓ))` range for `m ≥ 2`)**, valid for
all `k : Nat` via `max 1 k`. -/
theorem lemma_11_5_printed {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (m : Nat) (hm2 : 2 ≤ m)
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ m)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c
      (((6 * m ^ max 1 k : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val)) :=
  tryingTimeBound_mono (lemma_11_5 ord m hm U P ℓ c) (tryingBound_le_printed hm2 k ℓ c)

/-! ### Theorem 11.6: Lockout Freedom, Full Solution, and Independent Progress -/

/-- Lockout freedom for the Coloring algorithm under every weakly fair process
task partition, derived from Lemma 11.5 and the unconditional exit time bound
via Lemma 11.1(1) (taking `m = max 1 n`). -/
theorem lockoutFree {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (hP : ProcessTasks P) :
    LockoutFree P :=
  let d : Duration := ⟨1, zero_lt_one⟩
  lemma_11_1_part1
    (fun _ hr _ hact => Coloring.active_enabled ord hr hact)
    hP
    (lemma_11_5 ord (max 1 n)
      (fun r₀ => Nat.le_trans (usersOf_card_le_n needs r₀) (le_max_right 1 n))
      U P d d)
    (exitTimeBound ord U P d)

/-- The Coloring algorithm solves the generalized resource allocation problem
for `needsExclusion needs` via Lemma 11.1(2) (`solves_of_lockoutFree`). -/
theorem solves {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) :
    Solves (needsExclusion needs) (machine ord) :=
  solves_of_lockoutFree
    (Coloring.wellFormed ord)
    (Coloring.quiescent ord)
    (Coloring.exclusion ord)
    (fun U P hP => lockoutFree ord U P hP)

/-- Unconditional individual exit service on every weakly fair execution. -/
theorem exit_service {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (hP : ProcessTasks P) {r : Path (Config U) (Label (sig ord))}
    (fair : r.IsFairExecution P) :
    IndividualService r .done := by
  let d : Duration := ⟨1, zero_lt_one⟩
  let tick : Duration := ⟨(1 : ℝ≥0) / 2, half_pos zero_lt_one⟩
  have hfit : tick.val + tick.val ≤ d.val := le_of_eq (add_halves (1 : ℝ≥0))
  obtain ⟨time, hpt, _⟩ :=
    fair_process_clock_of_service (P := P)
      (fun s i hact =>
        eventually_active_step_of_enabled
          (fun m j hm => Coloring.active_enabled ord (reachable_at fair.1 m) hm)
          hP fair hact)
      fair.1 d d tick hfit hfit
  exact individual_service_of_timed fair.1 (exitTimeBound ord U P d r fair time hpt)

/-- Independent progress for the exit region (unconditional from finite cleanup). -/
theorem independentExitProgress {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (hP : ProcessTasks P) :
    IndependentExitProgress needs P := by
  intro r fair s i hexit _
  obtain ⟨l, hsl, hdone⟩ := exit_service ord U P hP fair s i hexit
  exact ⟨l, hsl, .inl hdone⟩

private theorem neighbors_stay_remainder {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {U : Collection (sig ord)}
    {r : Path (Config U) (Label (sig ord))} (run : r.IsExecution (closed (machine ord) U))
    {s : Nat} {i : Fin n}
    (hrem : ∀ j, Overlap needs i j → At r s j = .remainder)
    (hnoTry : ∀ l ≥ s, ∀ j, Overlap needs i j → ¬ RequestAt r l j .tryEntry) :
    ∀ u, s ≤ u → ∀ j, Overlap needs i j → At r u j = .remainder := by
  intro u hsu
  induction hsu with
  | refl => exact hrem
  | @step u hsu ih =>
    intro j hov
    have hj_rem : At r u j = .remainder := ih j hov
    cases he : r.events.get? u with
    | none =>
      have hsame : At r (u + 1) j = At r u j := by simp [At, Path.stateAt, he]
      exact hsame.trans hj_rem
    | some ev =>
      obtain ⟨⟨m, op⟩, t⟩ := ev
      have hstep := run.2 u ⟨m, op⟩ t he
      have hpost : At r (u + 1) j = regionAt U t j := by simp [At, Path.poststate he]
      rw [hpost]
      by_cases hjm : j = m
      · subst m
        cases op with
        | internal x => nomatch x
        | user x => nomatch x
        | access x a =>
          have huser := (closed_step_access_iff.mp hstep).2.2.2.2.1
          exact (congrArg U.region huser).trans hj_rem
        | port d b =>
          cases d with
          | input =>
            change Request at b
            have hsend := (closed_step_port_input_iff.mp hstep).2.2.2.1
            have hsrc : At r u j = b.source := (U.sends hsend).1
            rw [hj_rem] at hsrc
            cases b with
            | tryEntry => exact False.elim (hnoTry u hsu j hov ⟨t, he⟩)
            | release => cases hsrc
          | output =>
            change Reply at b
            have hwf := Coloring.wellFormed ord U (r.stateAt u) (reachable_at run u) j b t hstep
            change At r u j = b.source at hwf
            rw [hj_rem] at hwf
            cases b <;> cases hwf
      · exact (closed_step_region_ne hstep hjm).trans hj_rem

/-- Independent progress for the trying region: if no overlapping user issues
`tryEntry`, all overlapping users remain in `remainder`, so every needed cell
stays unblocked and `i` advances through its sorted need list to `grant` by
weakly fair own steps. -/
theorem independentEntryProgress {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (hP : ProcessTasks P) :
    IndependentEntryProgress needs P := by
  intro r fair s i htry hrem
  by_cases hother : ∃ l ≥ s, ∃ j, Overlap needs i j ∧ RequestAt r l j .tryEntry
  · obtain ⟨l, hsl, h⟩ := hother
    exact ⟨l, hsl, .inr h⟩
  · have hnoTry : ∀ l ≥ s, ∀ j, Overlap needs i j → ¬ RequestAt r l j .tryEntry := by
      intro l hsl j hov hreq
      exact hother ⟨l, hsl, j, hov, hreq⟩
    have hrem_all := neighbors_stay_remainder ord fair.1 hrem hnoTry
    have hleave_to_grant : ∀ u, s ≤ u → (r.stateAt u).1.proc i = .leaveTry →
        ∃ l ≥ s, ReplyAt r l i .grant := by
      intro u hsu hpc
      have hact : Active (At r u i) :=
        active_of_pc fair.1 (by rw [hpc]; exact ⟨by simp, by simp⟩)
      obtain ⟨l, hul, a, t, he, hown, hstay⟩ := next_owned_step_fair ord hP fair hact
      have hpc_l : (r.stateAt l).1.proc i = .leaveTry := (hstay l hul le_rfl).1.trans hpc
      obtain ⟨ha, _, _, _⟩ := grant_effect hpc_l hown (fair.1.2 l a t he)
      subst ha
      exact ⟨l, Nat.le_trans hsu hul, t, he⟩
    have htry_to_leave : ∀ (diff : Nat) (u : Nat) (cur : Fin (ord.list i).length),
        s ≤ u → (ord.list i).length - cur.val = diff + 1 →
        (r.stateAt u).1.proc i = .trying cur →
        ∃ v ≥ u, (r.stateAt v).1.proc i = .leaveTry := by
      intro diff
      induction diff with
      | zero =>
        intro u cur hsu hdiff hpc
        have hact : Active (At r u i) :=
          active_of_pc fair.1 (by rw [hpc]; exact ⟨by simp, by simp⟩)
        obtain ⟨m, hum, a, t, he, hown, hstay⟩ := next_owned_step_fair ord hP fair hact
        have hpc_m : (r.stateAt m).1.proc i = .trying cur := (hstay m hum le_rfl).1.trans hpc
        have hunb := (inv_at ord fair.1 m).resources_unblocked_of_neighbors_rem
          (hrem_all m (Nat.le_trans hsu hum)) (resAt ord i cur) (resAt_mem_needs ord i cur)
        have hnext : (r.stateAt (m + 1)).1.proc i = nextTryPC cur := by
          rw [Path.poststate he]
          rcases hunb with hempty | hhead
          · exact (poll_advances_of_empty hpc_m hempty hown (fair.1.2 m a t he)).1
          · exact (poll_advances_of_head hpc_m hhead hown (fair.1.2 m a t he)).1
        have hlast : cur.val + 1 = (ord.list i).length := by
          have := cur.isLt; omega
        rw [nextTryPC_of_last hlast] at hnext
        exact ⟨m + 1, Nat.le_trans hum (Nat.le_succ m), hnext⟩
      | succ d ih =>
        intro u cur hsu hdiff hpc
        have hact : Active (At r u i) :=
          active_of_pc fair.1 (by rw [hpc]; exact ⟨by simp, by simp⟩)
        obtain ⟨m, hum, a, t, he, hown, hstay⟩ := next_owned_step_fair ord hP fair hact
        have hpc_m : (r.stateAt m).1.proc i = .trying cur := (hstay m hum le_rfl).1.trans hpc
        have hunb := (inv_at ord fair.1 m).resources_unblocked_of_neighbors_rem
          (hrem_all m (Nat.le_trans hsu hum)) (resAt ord i cur) (resAt_mem_needs ord i cur)
        have hnext : (r.stateAt (m + 1)).1.proc i = nextTryPC cur := by
          rw [Path.poststate he]
          rcases hunb with hempty | hhead
          · exact (poll_advances_of_empty hpc_m hempty hown (fair.1.2 m a t he)).1
          · exact (poll_advances_of_head hpc_m hhead hown (fair.1.2 m a t he)).1
        have hlt : cur.val + 1 < (ord.list i).length := by
          have := cur.isLt; omega
        rw [nextTryPC_of_lt hlt] at hnext
        obtain ⟨v, hmv, hv⟩ := ih (m + 1) ⟨cur.val + 1, hlt⟩
          (Nat.le_trans hsu (Nat.le_trans hum (Nat.le_succ m))) (by dsimp; omega) hnext
        exact ⟨v, Nat.le_trans hum (Nat.le_trans (Nat.le_succ m) hmv), hv⟩
    have hpc_cases : (∃ cur, (r.stateAt s).1.proc i = .trying cur) ∨
        (r.stateAt s).1.proc i = .leaveTry :=
      expectedRegion_eq_trying_iff.mp (((inv_at ord fair.1 s).regionAgree i).symm.trans htry)
    rcases hpc_cases with ⟨cur, hpc⟩ | hpc
    · have hpos : 1 ≤ (ord.list i).length - cur.val := by
        have := cur.isLt; omega
      obtain ⟨v, hsv, hv⟩ := htry_to_leave ((ord.list i).length - cur.val - 1) s cur le_rfl
        (by omega) hpc
      obtain ⟨l, hsl, hgrant⟩ := hleave_to_grant v hsv hv
      exact ⟨l, hsl, .inl hgrant⟩
    · obtain ⟨l, hsl, hgrant⟩ := hleave_to_grant s le_rfl hpc
      exact ⟨l, hsl, .inl hgrant⟩

theorem independentProgress {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (hP : ProcessTasks P) :
    IndependentProgress needs P :=
  ⟨independentEntryProgress ord U P hP, independentExitProgress ord U P hP⟩

theorem hasIndependentProgress {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) :
    HasIndependentProgress needs (machine ord) :=
  fun U P hP => independentProgress ord U P hP

/-- **Theorem 11.6** (Lynch §11.3.3, p. 353): for any `NeedOrder` induced by a
proper `k`-coloring of `needs`, the Coloring algorithm solves the resource
allocation problem with lockout freedom, independent progress, exit time bound
`(k + 1) * ℓ`, exact geometric trying-time bound `tryingBound m k ℓ c`, printed
`O(m^k * (c + kℓ))` bound for `m ≥ 2`, and linear `(k + 1) * ℓ` (`O(c + kℓ)`)
bound for `m ≤ 1`. -/
theorem theorem_11_6 {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) :
    Solves (needsExclusion needs) (machine ord) ∧
    (∀ U P, ProcessTasks (A := machine ord) (U := U) P → LockoutFree P) ∧
    HasIndependentProgress needs (machine ord) ∧
    (∀ U P ℓ, ExitTimeBound (A := machine ord) (U := U) P ℓ (((k + 1 : Nat) : ℝ≥0) * ℓ.val)) ∧
    (∀ m, (∀ r₀ : R, (usersOf needs r₀).card ≤ m) →
      ∀ U P ℓ c, TryingTimeBound (A := machine ord) (U := U) P ℓ c (tryingBound m k ℓ c)) ∧
    (∀ m, 2 ≤ m → (∀ r₀ : R, (usersOf needs r₀).card ≤ m) →
      ∀ U P ℓ c, TryingTimeBound (A := machine ord) (U := U) P ℓ c
        (((6 * m ^ max 1 k : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val))) ∧
    ((∀ r₀ : R, (usersOf needs r₀).card ≤ 1) →
      ∀ U P ℓ c, TryingTimeBound (A := machine ord) (U := U) P ℓ c
        (((k + 1 : Nat) : ℝ≥0) * ℓ.val)) :=
  ⟨solves ord,
   fun U P hP => lockoutFree ord U P hP,
   hasIndependentProgress ord,
   fun U P ℓ => exitTimeBound ord U P ℓ,
   fun m hm U P ℓ c => lemma_11_5 ord m hm U P ℓ c,
   fun m hm2 hm U P ℓ c => lemma_11_5_printed ord m hm2 hm U P ℓ c,
   fun hm1 U P ℓ c => tryingTimeBound_of_le_one ord hm1 U P ℓ c⟩

/-- Direct `ProperColoring` packaging of Theorem 11.6 on `canonicalMachine`. -/
theorem theorem_11_6_of_properColoring {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (hproper : ProperColoring needs color) :
    Solves (needsExclusion needs) (canonicalMachine needs color hproper) ∧
    (∀ U P, ProcessTasks (A := canonicalMachine needs color hproper) (U := U) P →
      LockoutFree P) ∧
    HasIndependentProgress needs (canonicalMachine needs color hproper) ∧
    (∀ U P ℓ, ExitTimeBound (A := canonicalMachine needs color hproper) (U := U) P ℓ
      (((k + 1 : Nat) : ℝ≥0) * ℓ.val)) ∧
    (∀ m, (∀ r₀ : R, (usersOf needs r₀).card ≤ m) →
      ∀ U P ℓ c, TryingTimeBound (A := canonicalMachine needs color hproper) (U := U) P ℓ c
        (tryingBound m k ℓ c)) ∧
    (∀ m, 2 ≤ m → (∀ r₀ : R, (usersOf needs r₀).card ≤ m) →
      ∀ U P ℓ c, TryingTimeBound (A := canonicalMachine needs color hproper) (U := U) P ℓ c
        (((6 * m ^ max 1 k : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val))) ∧
    ((∀ r₀ : R, (usersOf needs r₀).card ≤ 1) →
      ∀ U P ℓ c, TryingTimeBound (A := canonicalMachine needs color hproper) (U := U) P ℓ c
        (((k + 1 : Nat) : ℝ≥0) * ℓ.val)) :=
  theorem_11_6 (canonicalOrder needs color hproper)

end DistributedAlgorithms.ResourceAllocation.Coloring

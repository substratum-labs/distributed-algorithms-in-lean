import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DistributedAlgorithms.SharedMemory.ApproximateAgreement.Kernel

noncomputable section
open Classical

/-!
# Abstract History Kernel for Wait-Free Approximate Agreement (Lynch §12.5.3, Theorem 12.14)

This module proves the protocol-level safety, validity, diameter-halving, and finite-phase
cutoff properties of asynchronous shared-memory approximate agreement over an arbitrary finite
population `Fin n` with positive tolerance `ε` and no announced initial bound.
-/

/-! ## Finite-Set Midpoint -/

/-- Midpoint `(min + max) / 2` of a finite set of reals, with default `0` for `∅`. -/
def midpoint (s : Finset ℝ) : ℝ :=
  if h : s.Nonempty then (s.min' h + s.max' h) / 2 else 0

theorem midpoint_empty : midpoint ∅ = 0 := by
  simp [midpoint]

theorem midpoint_of_nonempty {s : Finset ℝ} (h : s.Nonempty) :
    midpoint s = (s.min' h + s.max' h) / 2 := by
  unfold midpoint
  exact dite_eq_left h

theorem midpoint_singleton (x : ℝ) : midpoint {x} = x := by
  have h : ({x} : Finset ℝ).Nonempty := ⟨x, Finset.mem_singleton_self x⟩
  have hmin : ({x} : Finset ℝ).min' h = x := Finset.mem_singleton.mp (Finset.min'_mem _ h)
  have hmax : ({x} : Finset ℝ).max' h = x := Finset.mem_singleton.mp (Finset.max'_mem _ h)
  rw [midpoint_of_nonempty h, hmin, hmax]
  ring

theorem min'_le_midpoint {s : Finset ℝ} (h : s.Nonempty) :
    s.min' h ≤ midpoint s := by
  rw [midpoint_of_nonempty h]
  have hle : s.min' h ≤ s.max' h := Finset.min'_le s _ (Finset.max'_mem s h)
  linarith

theorem midpoint_le_max' {s : Finset ℝ} (h : s.Nonempty) :
    midpoint s ≤ s.max' h := by
  rw [midpoint_of_nonempty h]
  have hle : s.min' h ≤ s.max' h := Finset.min'_le s _ (Finset.max'_mem s h)
  linarith

theorem midpoint_between {s : Finset ℝ} {a b : ℝ} (h : s.Nonempty)
    (ha : ∀ x ∈ s, a ≤ x) (hb : ∀ x ∈ s, x ≤ b) :
    a ≤ midpoint s ∧ midpoint s ≤ b :=
  ⟨le_trans (ha _ (Finset.min'_mem s h)) (min'_le_midpoint h),
   le_trans (midpoint_le_max' h) (hb _ (Finset.max'_mem s h))⟩

theorem midpoint_overlap_contraction {s t : Finset ℝ} {z D : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hzs : z ∈ s) (hzt : z ∈ t)
    (hD : ∀ x ∈ s, ∀ y ∈ t, |x - y| ≤ D) :
    |midpoint s - midpoint t| ≤ D / 2 := by
  rw [midpoint_of_nonempty hs, midpoint_of_nonempty ht]
  have hsmin_z : s.min' hs ≤ z := Finset.min'_le s z hzs
  have hz_hsmax : z ≤ s.max' hs := Finset.le_max' s z hzs
  have htmin_z : t.min' ht ≤ z := Finset.min'_le t z hzt
  have hz_htmax : z ≤ t.max' ht := Finset.le_max' t z hzt
  have h1 : s.max' hs - t.min' ht ≤ D :=
    (abs_le.mp (hD _ (Finset.max'_mem s hs) _ (Finset.min'_mem t ht))).2
  have h2 : -D ≤ s.min' hs - t.max' ht :=
    (abs_le.mp (hD _ (Finset.min'_mem s hs) _ (Finset.max'_mem t ht))).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem midpoint_overlap_contraction_Icc {s t : Finset ℝ} {a b z : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hzs : z ∈ s) (hzt : z ∈ t)
    (hsI : ∀ x ∈ s, a ≤ x ∧ x ≤ b) (htI : ∀ y ∈ t, a ≤ y ∧ y ≤ b) :
    |midpoint s - midpoint t| ≤ (b - a) / 2 := by
  refine midpoint_overlap_contraction hs ht hzs hzt ?_
  intro x hx y hy
  have ⟨hxa, hxb⟩ := hsI x hx
  have ⟨hya, hyb⟩ := htI y hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Abstract History Model -/

/-- Abstract execution history for `n` processes with 0-based phases and strict event timestamps.
    Read-time entries for unused/partial rounds are unconstrained. -/
structure History (n : ℕ) where
  /-- Single-writer register for `(owner, phase)`: `some (timestamp, value)` once published. -/
  pub : Fin n → ℕ → Option (ℕ × ℝ)
  /-- Read timestamp of `k`'s phase-`r` register during `i`'s current gather at phase `r`. -/
  curr : Fin n → ℕ → Fin n → ℕ
  /-- Read timestamp of `k`'s phase-`(r+1)` register during `i`'s next gather at phase `r`. -/
  next : Fin n → ℕ → Fin n → ℕ
  /-- Read timestamp of `k`'s phase-`(r-1)` register during `i`'s previous gather at phase `r`. -/
  prev : Fin n → ℕ → Fin n → ℕ

namespace History

variable {n : ℕ}

/-- Values published at phase `r` strictly before `readTime k`. -/
def gather (H : History n) (r : ℕ) (readTime : Fin n → ℕ) : Finset ℝ :=
  Finset.univ.biUnion fun k =>
    match H.pub k r with
    | none => ∅
    | some tv => if tv.1 < readTime k then {tv.2} else ∅

/-- Current gather of `i` during phase `r` (reads phase `r`). -/
def currGather (H : History n) (i : Fin n) (r : ℕ) : Finset ℝ :=
  H.gather r (H.curr i r)

/-- Next gather of `i` during phase `r` (reads phase `r + 1`). -/
def nextGather (H : History n) (i : Fin n) (r : ℕ) : Finset ℝ :=
  H.gather (r + 1) (H.next i r)

/-- Previous gather of `i` during phase `r` (reads phase `r - 1`, used when `r > 0`). -/
def prevGather (H : History n) (i : Fin n) (r : ℕ) : Finset ℝ :=
  H.gather (r - 1) (H.prev i r)

/-- All values published at phase `r`. -/
def phaseVals (H : History n) (r : ℕ) : Finset ℝ :=
  Finset.univ.biUnion fun k =>
    match H.pub k r with
    | none => ∅
    | some tv => {tv.2}

/-- Diameter of all phase-0 publications (`0` if none exist). -/
def initDiam (H : History n) : ℝ :=
  if h : (H.phaseVals 0).Nonempty then
    (H.phaseVals 0).max' h - (H.phaseVals 0).min' h
  else 0

/-- Process `i` decides `v` at positive phase `r` using its previous gather.
    Does not require any successor publication at phase `r + 1`. -/
structure Decides (H : History n) (ε : ℝ) (i : Fin n) (r : ℕ) (v : ℝ) : Prop where
  phase_pos : 0 < r
  pub_exists : ∃ t, H.pub i r = some (t, v) ∧ ∀ k, t < H.prev i r k
  guard_ok : ∀ u ∈ H.prevGather i r, |u - v| ≤ ε / 2

/-- Well-formedness hypotheses on completed transitions in an execution history. -/
structure ValidHistory (H : History n) (ε : ℝ) : Prop where
  pred_exists : ∀ {i r t' v'},
    H.pub i (r + 1) = some (t', v') → ∃ t v, H.pub i r = some (t, v)
  pub_lt_curr : ∀ {i r t v t' v'},
    H.pub i r = some (t, v) → H.pub i (r + 1) = some (t', v') →
    ∀ k, t < H.curr i r k
  curr_lt_next : ∀ {i r t' v'},
    H.pub i (r + 1) = some (t', v') →
    ∀ j k, H.curr i r j < H.next i r k
  curr_lt_succ : ∀ {i r t' v'},
    H.pub i (r + 1) = some (t', v') →
    ∀ k, H.curr i r k < t'
  next_lt_succ : ∀ {i r t' v'},
    H.pub i (r + 1) = some (t', v') →
    ∀ k, H.next i r k < t'
  succ_val : ∀ {i r t' v'},
    H.pub i (r + 1) = some (t', v') →
    v' = if (H.nextGather i r).Nonempty then midpoint (H.nextGather i r)
         else midpoint (H.currGather i r)
  guard_failed : ∀ {i r t v t' v'},
    H.pub i (r + 1) = some (t, v) → H.pub i (r + 2) = some (t', v') →
    ∃ u ∈ H.prevGather i (r + 1), ε / 2 < |u - v|

/-- A phase-`(r+1)` publication is a *base* publication when its next gather was empty. -/
def IsBase (H : History n) (i : Fin n) (r : ℕ) (t' : ℕ) (v' : ℝ) : Prop :=
  H.pub i (r + 1) = some (t', v') ∧ ¬ (H.nextGather i r).Nonempty

/-- All phase-`r` publications are pairwise within `D`. -/
def PhaseDiam (H : History n) (r : ℕ) (D : ℝ) : Prop :=
  ∀ i j ti vi tj vj,
    H.pub i r = some (ti, vi) → H.pub j r = some (tj, vj) → |vi - vj| ≤ D

/-! ## Gather Membership and Earliest-Writer Lemmas -/

theorem mem_gather {H : History n} {r : ℕ} {readTime : Fin n → ℕ} {v : ℝ} :
    v ∈ H.gather r readTime ↔ ∃ k t, H.pub k r = some (t, v) ∧ t < readTime k := by
  simp only [gather, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases h : H.pub k r with
    | none =>
      rw [h] at hk
      simp at hk
    | some tv =>
      rcases tv with ⟨t, w⟩
      rw [h] at hk
      dsimp only at hk
      by_cases hlt : t < readTime k
      · rw [ite_eq_left hlt, Finset.mem_singleton] at hk
        subst hk
        exact ⟨k, t, h, hlt⟩
      · rw [ite_eq_right hlt] at hk
        simp at hk
  · rintro ⟨k, t, h, hlt⟩
    refine ⟨k, ?_⟩
    rw [h]
    dsimp only
    rw [ite_eq_left hlt]
    exact Finset.mem_singleton_self v

theorem mem_currGather {H : History n} {i : Fin n} {r : ℕ} {v : ℝ} :
    v ∈ H.currGather i r ↔ ∃ k t, H.pub k r = some (t, v) ∧ t < H.curr i r k :=
  mem_gather

theorem mem_nextGather {H : History n} {i : Fin n} {r : ℕ} {v : ℝ} :
    v ∈ H.nextGather i r ↔ ∃ k t, H.pub k (r + 1) = some (t, v) ∧ t < H.next i r k :=
  mem_gather

theorem mem_prevGather {H : History n} {i : Fin n} {r : ℕ} {v : ℝ} :
    v ∈ H.prevGather i (r + 1) ↔ ∃ k t, H.pub k r = some (t, v) ∧ t < H.prev i (r + 1) k :=
  mem_gather

theorem mem_phaseVals {H : History n} {r : ℕ} {v : ℝ} :
    v ∈ H.phaseVals r ↔ ∃ k t, H.pub k r = some (t, v) := by
  simp only [phaseVals, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases h : H.pub k r with
    | none =>
      rw [h] at hk
      simp at hk
    | some tv =>
      rcases tv with ⟨t, w⟩
      rw [h] at hk
      dsimp only at hk
      rw [Finset.mem_singleton] at hk
      subst hk
      exact ⟨k, t, h⟩
  · rintro ⟨k, t, h⟩
    refine ⟨k, ?_⟩
    rw [h]
    exact Finset.mem_singleton_self v

theorem currGather_nonempty {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {i : Fin n} {r t' : ℕ} {v' : ℝ} (hsucc : H.pub i (r + 1) = some (t', v')) :
    (H.currGather i r).Nonempty := by
  obtain ⟨t, v, hpred⟩ := hV.pred_exists hsucc
  exact ⟨v, mem_currGather.mpr ⟨i, t, hpred, hV.pub_lt_curr hpred hsucc i⟩⟩

theorem exists_earliest_pub {H : History n} {r : ℕ}
    (hne : ∃ i t v, H.pub i r = some (t, v)) :
    ∃ i0 t0 v0, H.pub i0 r = some (t0, v0) ∧
      ∀ j tj vj, H.pub j r = some (tj, vj) → t0 ≤ tj := by
  have hex : ∃ t, ∃ i v, H.pub i r = some (t, v) := by
    rcases hne with ⟨i, t, v, h⟩
    exact ⟨t, i, v, h⟩
  obtain ⟨i0, v0, hi0⟩ := Nat.find_spec hex
  refine ⟨i0, Nat.find hex, v0, hi0, ?_⟩
  intro j tj vj hj
  exact Nat.find_min' hex ⟨j, vj, hj⟩

theorem earliest_mem_currGather {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {i0 i : Fin n} {r t0 t' : ℕ} {v0 v' : ℝ}
    (hi0 : H.pub i0 r = some (t0, v0))
    (hmin : ∀ j tj vj, H.pub j r = some (tj, vj) → t0 ≤ tj)
    (hsucc : H.pub i (r + 1) = some (t', v')) :
    v0 ∈ H.currGather i r := by
  obtain ⟨ti, vi, hi⟩ := hV.pred_exists hsucc
  have hle : t0 ≤ ti := hmin i ti vi hi
  have hlt : ti < H.curr i r i0 := hV.pub_lt_curr hi hsucc i0
  exact mem_currGather.mpr ⟨i0, t0, hi0, lt_of_le_of_lt hle hlt⟩

/-! ## Base-Midpoint Enclosure and Phase Nesting -/

/-- Any closed interval containing all base publications at phase `r + 1`
    contains every publication at phase `r + 1`. -/
theorem succ_pub_in_Icc_of_base {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {r : ℕ} {a b : ℝ}
    (hbase : ∀ i t' v', H.IsBase i r t' v' → a ≤ v' ∧ v' ≤ b) :
    ∀ i t' v', H.pub i (r + 1) = some (t', v') → a ≤ v' ∧ v' ≤ b := by
  intro i t'
  revert i
  refine Nat.strong_induction_on t' ?_
  intro t' ih i v' hpub
  by_cases hne : (H.nextGather i r).Nonempty
  · have hv' : v' = midpoint (H.nextGather i r) := by
      rw [hV.succ_val hpub, ite_eq_left hne]
    rw [hv']
    refine midpoint_between hne ?_ ?_
    · intro u hu
      rcases mem_nextGather.mp hu with ⟨k, tk, hk, hlt⟩
      exact (ih tk (lt_trans hlt (hV.next_lt_succ hpub k)) k u hk).1
    · intro u hu
      rcases mem_nextGather.mp hu with ⟨k, tk, hk, hlt⟩
      exact (ih tk (lt_trans hlt (hV.next_lt_succ hpub k)) k u hk).2
  · exact hbase i t' v' ⟨hpub, hne⟩

/-- If phase `r + 1` has any publication, its earliest publication is a base publication. -/
theorem exists_base_of_succ_pub {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {r : ℕ} (hne : ∃ i t' v', H.pub i (r + 1) = some (t', v')) :
    ∃ i0 t0 v0, H.IsBase i0 r t0 v0 := by
  obtain ⟨i0, t0, v0, hi0, hmin⟩ := exists_earliest_pub hne
  refine ⟨i0, t0, v0, hi0, ?_⟩
  rintro ⟨u, hu⟩
  rcases mem_nextGather.mp hu with ⟨k, tk, hk, hlt⟩
  have h1 : tk < t0 := lt_trans hlt (hV.next_lt_succ hi0 k)
  have h2 : t0 ≤ tk := hmin k tk u hk
  omega

/-- Single-phase interval nesting: `[a, b]` containing phase `r` contains phase `r + 1`. -/
theorem succ_pub_in_Icc_of_prev {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {r : ℕ} {a b : ℝ}
    (hprev : ∀ i t v, H.pub i r = some (t, v) → a ≤ v ∧ v ≤ b) :
    ∀ i t' v', H.pub i (r + 1) = some (t', v') → a ≤ v' ∧ v' ≤ b := by
  refine succ_pub_in_Icc_of_base hV ?_
  intro i t' v' hb
  have hv' : v' = midpoint (H.currGather i r) := by
    rw [hV.succ_val hb.1, ite_eq_right hb.2]
  rw [hv']
  refine midpoint_between (currGather_nonempty hV hb.1) ?_ ?_
  · intro u hu
    rcases mem_currGather.mp hu with ⟨k, tk, hk, _⟩
    exact (hprev k tk u hk).1
  · intro u hu
    rcases mem_currGather.mp hu with ⟨k, tk, hk, _⟩
    exact (hprev k tk u hk).2

/-- Multi-phase interval nesting from phase `r1` to any later phase `r2 ≥ r1`. -/
theorem pub_in_Icc_of_le {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {r1 r2 : ℕ} (hr : r1 ≤ r2) {a b : ℝ}
    (h1 : ∀ i t v, H.pub i r1 = some (t, v) → a ≤ v ∧ v ≤ b) :
    ∀ i t v, H.pub i r2 = some (t, v) → a ≤ v ∧ v ≤ b := by
  obtain ⟨d, rfl⟩ : ∃ d, r2 = r1 + d := ⟨r2 - r1, by omega⟩
  induction d with
  | zero => simpa using h1
  | succ d ih => exact succ_pub_in_Icc_of_prev hV (ih (by omega))

/-! ## Diameter Contraction and Exponential Halving -/

theorem base_midpoint_contraction {H : History n} {ε D : ℝ} (hV : ValidHistory H ε)
    {r : ℕ} (hD : H.PhaseDiam r D)
    {i j : Fin n} {ti tj : ℕ} {vi vj : ℝ}
    (hi : H.IsBase i r ti vi) (hj : H.IsBase j r tj vj) :
    |vi - vj| ≤ D / 2 := by
  obtain ⟨t_pred, v_pred, hpred⟩ := hV.pred_exists hi.1
  obtain ⟨i0, t0, v0, hi0, hmin⟩ := exists_earliest_pub ⟨i, t_pred, v_pred, hpred⟩
  have hv0_i : v0 ∈ H.currGather i r := earliest_mem_currGather hV hi0 hmin hi.1
  have hv0_j : v0 ∈ H.currGather j r := earliest_mem_currGather hV hi0 hmin hj.1
  have hvi : vi = midpoint (H.currGather i r) := by
    rw [hV.succ_val hi.1, ite_eq_right hi.2]
  have hvj : vj = midpoint (H.currGather j r) := by
    rw [hV.succ_val hj.1, ite_eq_right hj.2]
  rw [hvi, hvj]
  refine midpoint_overlap_contraction ⟨v0, hv0_i⟩ ⟨v0, hv0_j⟩ hv0_i hv0_j ?_
  intro x hx y hy
  rcases mem_currGather.mp hx with ⟨kx, tkx, hkx, _⟩
  rcases mem_currGather.mp hy with ⟨ky, tky, hky, _⟩
  exact hD kx ky tkx x tky y hkx hky

theorem phaseDiam_succ {H : History n} {ε D : ℝ} (hV : ValidHistory H ε)
    {r : ℕ} (hD : H.PhaseDiam r D) :
    H.PhaseDiam (r + 1) (D / 2) := by
  have hbase_pub : ∀ i1 t1 v1, H.IsBase i1 r t1 v1 →
      ∀ j tj vj, H.pub j (r + 1) = some (tj, vj) →
        v1 - D / 2 ≤ vj ∧ vj ≤ v1 + D / 2 := by
    intro i1 t1 v1 hb1
    refine succ_pub_in_Icc_of_base hV ?_
    intro i2 t2 v2 hb2
    have h := abs_le.mp (base_midpoint_contraction hV hD hb2 hb1)
    exact ⟨by linarith, by linarith⟩
  intro i j ti vi tj vj hi hj
  have hpub : vj - D / 2 ≤ vi ∧ vi ≤ vj + D / 2 := by
    refine succ_pub_in_Icc_of_base hV ?_ i ti vi hi
    intro i1 t1 v1 hb1
    have h := hbase_pub i1 t1 v1 hb1 j tj vj hj
    exact ⟨by linarith, by linarith⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem phaseDiam_mono {H : History n} {r : ℕ} {D1 D2 : ℝ}
    (hD : H.PhaseDiam r D1) (hle : D1 ≤ D2) : H.PhaseDiam r D2 :=
  fun i j ti vi tj vj hi hj => le_trans (hD i j ti vi tj vj hi hj) hle

theorem phaseDiam_pow {H : History n} {ε D : ℝ} (hV : ValidHistory H ε)
    (h0 : H.PhaseDiam 0 D) (r : ℕ) :
    H.PhaseDiam r (D / (2 : ℝ) ^ r) := by
  induction r with
  | zero => simpa using h0
  | succ r ih =>
    have h := phaseDiam_succ hV ih
    have heq : D / (2 : ℝ) ^ r / 2 = D / (2 : ℝ) ^ (r + 1) := by
      rw [pow_succ, div_div]
    rwa [heq] at h

theorem initDiam_nonneg (H : History n) : 0 ≤ H.initDiam := by
  unfold initDiam
  split_ifs with h
  · have hle : (H.phaseVals 0).min' h ≤ (H.phaseVals 0).max' h :=
      Finset.min'_le _ _ (Finset.max'_mem _ h)
    linarith
  · exact le_rfl

theorem phaseDiam_zero_initDiam (H : History n) : H.PhaseDiam 0 H.initDiam := by
  intro i j ti vi tj vj hi hj
  have hvi : vi ∈ H.phaseVals 0 := mem_phaseVals.mpr ⟨i, ti, hi⟩
  have hvj : vj ∈ H.phaseVals 0 := mem_phaseVals.mpr ⟨j, tj, hj⟩
  have hne : (H.phaseVals 0).Nonempty := ⟨vi, hvi⟩
  have hdiam : H.initDiam = (H.phaseVals 0).max' hne - (H.phaseVals 0).min' hne := by
    unfold initDiam
    exact dite_eq_left hne
  rw [hdiam]
  have hi_min : (H.phaseVals 0).min' hne ≤ vi := Finset.min'_le _ vi hvi
  have hi_max : vi ≤ (H.phaseVals 0).max' hne := Finset.le_max' _ vi hvi
  have hj_min : (H.phaseVals 0).min' hne ≤ vj := Finset.min'_le _ vj hvj
  have hj_max : vj ≤ (H.phaseVals 0).max' hne := Finset.le_max' _ vj hvj
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem phaseDiam_initDiam_pow {H : History n} {ε : ℝ} (hV : ValidHistory H ε) (r : ℕ) :
    H.PhaseDiam r (H.initDiam / (2 : ℝ) ^ r) :=
  phaseDiam_pow hV (phaseDiam_zero_initDiam H) r

/-! ## Decision Safety and Agreement -/

theorem base_in_decision_interval {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {d i : Fin n} {r t' : ℕ} {vd v' : ℝ}
    (hdec : H.Decides ε d (r + 1) vd) (hb : H.IsBase i r t' v') :
    vd - ε / 2 ≤ v' ∧ v' ≤ vd + ε / 2 := by
  obtain ⟨td, hd_pub, hd_prev⟩ := hdec.pub_exists
  have hnext_le : H.next i r d ≤ td := by
    by_contra hlt
    have htd : td < H.next i r d := by omega
    exact hb.2 ⟨vd, mem_nextGather.mpr ⟨d, td, hd_pub, htd⟩⟩
  have hsub : ∀ u ∈ H.currGather i r, u ∈ H.prevGather d (r + 1) := by
    intro u hu
    rcases mem_currGather.mp hu with ⟨k, tk, hk, htk_curr⟩
    have hcurr_next : H.curr i r k < H.next i r d := hV.curr_lt_next hb.1 k d
    have htd_prev : td < H.prev d (r + 1) k := hd_prev k
    exact mem_prevGather.mpr ⟨k, tk, hk, by omega⟩
  have hv' : v' = midpoint (H.currGather i r) := by
    rw [hV.succ_val hb.1, ite_eq_right hb.2]
  rw [hv']
  refine midpoint_between (currGather_nonempty hV hb.1) ?_ ?_
  · intro u hu
    have h := abs_le.mp (hdec.guard_ok u (hsub u hu))
    linarith
  · intro u hu
    have h := abs_le.mp (hdec.guard_ok u (hsub u hu))
    linarith

theorem pub_in_decision_interval {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {d : Fin n} {r r' : ℕ} {vd : ℝ}
    (hdec : H.Decides ε d r vd) (hr : r ≤ r') :
    ∀ i t v, H.pub i r' = some (t, v) → vd - ε / 2 ≤ v ∧ v ≤ vd + ε / 2 := by
  obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by have := hdec.phase_pos; omega⟩
  have hsame : ∀ i t v, H.pub i (r0 + 1) = some (t, v) →
      vd - ε / 2 ≤ v ∧ v ≤ vd + ε / 2 :=
    succ_pub_in_Icc_of_base hV fun i t' v' hb => base_in_decision_interval hV hdec hb
  exact pub_in_Icc_of_le hV hr hsame

theorem agreement_half {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {i j : Fin n} {ri rj : ℕ} {vi vj : ℝ}
    (hi : H.Decides ε i ri vi) (hj : H.Decides ε j rj vj) :
    |vi - vj| ≤ ε / 2 := by
  rcases le_total ri rj with hle | hle
  · obtain ⟨tj, hpubj, _⟩ := hj.pub_exists
    have h := pub_in_decision_interval hV hi hle j tj vj hpubj
    rw [abs_sub_comm]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨ti, hpubi, _⟩ := hi.pub_exists
    have h := pub_in_decision_interval hV hj hle i ti vi hpubi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem agreement {H : History n} {ε : ℝ} (hV : ValidHistory H ε) (hε : 0 < ε)
    {i j : Fin n} {ri rj : ℕ} {vi vj : ℝ}
    (hi : H.Decides ε i ri vi) (hj : H.Decides ε j rj vj) :
    |vi - vj| ≤ ε := by
  have h := agreement_half hV hi hj
  linarith

/-! ## Prefix-Local and Global Interval Validity -/

/-- Prefix-local validity: if all phase-0 publications strictly before `T` lie in `[a, b]`,
    then every publication strictly before `T` (at any phase) lies in `[a, b]`. -/
theorem prefix_validity_lt {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {T : ℕ} {a b : ℝ}
    (h0 : ∀ i t v, H.pub i 0 = some (t, v) → t < T → a ≤ v ∧ v ≤ b) :
    ∀ i r t v, H.pub i r = some (t, v) → t < T → a ≤ v ∧ v ≤ b := by
  intro i r t
  revert i r
  refine Nat.strong_induction_on t ?_
  intro t ih i r v hpub htT
  cases r with
  | zero => exact h0 i t v hpub htT
  | succ r =>
    by_cases hne : (H.nextGather i r).Nonempty
    · have hv : v = midpoint (H.nextGather i r) := by
        rw [hV.succ_val hpub, ite_eq_left hne]
      rw [hv]
      refine midpoint_between hne ?_ ?_
      · intro u hu
        rcases mem_nextGather.mp hu with ⟨k, tk, hk, hlt⟩
        have htk : tk < t := lt_trans hlt (hV.next_lt_succ hpub k)
        exact (ih tk htk k (r + 1) u hk (lt_trans htk htT)).1
      · intro u hu
        rcases mem_nextGather.mp hu with ⟨k, tk, hk, hlt⟩
        have htk : tk < t := lt_trans hlt (hV.next_lt_succ hpub k)
        exact (ih tk htk k (r + 1) u hk (lt_trans htk htT)).2
    · have hv : v = midpoint (H.currGather i r) := by
        rw [hV.succ_val hpub, ite_eq_right hne]
      rw [hv]
      refine midpoint_between (currGather_nonempty hV hpub) ?_ ?_
      · intro u hu
        rcases mem_currGather.mp hu with ⟨k, tk, hk, hlt⟩
        have htk : tk < t := lt_trans hlt (hV.curr_lt_succ hpub k)
        exact (ih tk htk k r u hk (lt_trans htk htT)).1
      · intro u hu
        rcases mem_currGather.mp hu with ⟨k, tk, hk, hlt⟩
        have htk : tk < t := lt_trans hlt (hV.curr_lt_succ hpub k)
        exact (ih tk htk k r u hk (lt_trans htk htT)).2

/-! ## Stopping Cutoff and Finite Phase Bound -/

/-- Once phase `r` has diameter `≤ ε / 2`, every phase-`(r+1)` publication automatically
    passes its previous-gather decision guard. -/
theorem guard_passes_of_phaseDiam {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {r : ℕ} (hD : H.PhaseDiam r (ε / 2))
    {i : Fin n} {t1 : ℕ} {v1 : ℝ} (h1 : H.pub i (r + 1) = some (t1, v1)) :
    ∀ u ∈ H.prevGather i (r + 1), |u - v1| ≤ ε / 2 := by
  intro u hu_mem
  rcases mem_prevGather.mp hu_mem with ⟨k, tk, hk, _⟩
  have hprev : ∀ j tj vj, H.pub j r = some (tj, vj) →
      u - ε / 2 ≤ vj ∧ vj ≤ u + ε / 2 := by
    intro j tj vj hj
    have h := abs_le.mp (hD j k tj vj tk u hj hk)
    exact ⟨by linarith, by linarith⟩
  have hv1 := succ_pub_in_Icc_of_prev hV hprev i t1 v1 h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem no_pub_add_two_of_phaseDiam {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {r : ℕ} (hD : H.PhaseDiam r (ε / 2)) (i : Fin n) :
    H.pub i (r + 2) = none := by
  cases h2 : H.pub i (r + 2) with
  | none => rfl
  | some tv2 =>
    rcases tv2 with ⟨t2, v2⟩
    obtain ⟨t1, v1, h1⟩ := hV.pred_exists h2
    obtain ⟨u, hu_mem, hu_far⟩ := hV.guard_failed h1 h2
    have hclose := guard_passes_of_phaseDiam hV hD h1 u hu_mem
    linarith

theorem no_pub_of_ge {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {R : ℕ} (hR : ∀ i, H.pub i R = none) :
    ∀ r, R ≤ r → ∀ i, H.pub i r = none := by
  intro r hr
  obtain ⟨d, rfl⟩ : ∃ d, r = R + d := ⟨r - R, by omega⟩
  induction d with
  | zero => simpa using hR
  | succ d ih =>
    intro i
    cases h : H.pub i (R + (d + 1)) with
    | none => rfl
    | some tv =>
      rcases tv with ⟨t', v'⟩
      obtain ⟨t, v, hpred⟩ := hV.pred_exists h
      have impossible : (none : Option (ℕ × ℝ)) = some (t, v) :=
        (ih (by omega) i).symm.trans hpred
      cases impossible

private lemma nat_add_one_le_two_pow (r : ℕ) : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith

theorem exists_div_two_pow_le (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, D / (2 : ℝ) ^ r ≤ ε / 2 := by
  obtain ⟨r, hr⟩ := Archimedean.arch (2 * D) hε
  refine ⟨r, ?_⟩
  rw [nsmul_eq_mul] at hr
  have hpow : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := nat_add_one_le_two_pow r
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by
    have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hle : (r : ℝ) ≤ (2 : ℝ) ^ r := by linarith
  have hmul : (r : ℝ) * ε ≤ (2 : ℝ) ^ r * ε :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hε)
  have hring : ε / 2 * (2 : ℝ) ^ r = (2 : ℝ) ^ r * ε / 2 := by ring
  rw [div_le_iff₀ h2pos, hring]
  linarith

theorem exists_phase_cutoff_of_diam {H : History n} {ε D : ℝ}
    (hV : ValidHistory H ε) (hε : 0 < ε) (hD0 : H.PhaseDiam 0 D) :
    ∃ r : ℕ, H.PhaseDiam r (ε / 2) ∧ ∀ r', r + 2 ≤ r' → ∀ i, H.pub i r' = none := by
  obtain ⟨r, hr⟩ := exists_div_two_pow_le D hε
  have hDr : H.PhaseDiam r (ε / 2) := phaseDiam_mono (phaseDiam_pow hV hD0 r) hr
  exact ⟨r, hDr, no_pub_of_ge hV (no_pub_add_two_of_phaseDiam hV hDr)⟩

/-- Unconditional finite phase bound with no announced initial bound. -/
theorem exists_phase_bound {H : History n} {ε : ℝ}
    (hV : ValidHistory H ε) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r, R ≤ r → ∀ i, H.pub i r = none := by
  obtain ⟨r, _, hnone⟩ := exists_phase_cutoff_of_diam hV hε (phaseDiam_zero_initDiam H)
  exact ⟨r + 2, hnone⟩

end History
end
end DistributedAlgorithms.SharedMemory.ApproximateAgreement.Kernel

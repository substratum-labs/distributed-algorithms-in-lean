import Mathlib.Data.Nat.Log
import DistributedAlgorithms.ComparisonRingLowerBound
import DistributedAlgorithms.RingReplication

namespace DistributedAlgorithms.GeneralComparisonRingLowerBound

open DistributedAlgorithms.Ring
open DistributedAlgorithms.ComparisonRingLowerBound
open DistributedAlgorithms.RingReplication

universe u v

/-! ### Generic Peer-Based Charging Framework -/

/-- Every cyclic window `[-a, b]` of length `≤ len` occurs at `count` distinct ring positions
with identical pairwise strict ID order. -/
def HasWindowPeers {n : Nat} [NeZero n] (idOf : Fin n → Nat) (len count : Nat) : Prop :=
  ∀ (x : Fin n) (a b : Nat), a + b + 1 ≤ len →
    ∃ g : Fin count → Fin n, Function.Injective g ∧
      ∀ r : Fin count, ∀ u < a + b + 1, ∀ v < a + b + 1,
        idOf (windowPos x a u) < idOf (windowPos x a v) ↔
          idOf (windowPos (g r) a u) < idOf (windowPos (g r) a v)

theorem hasWindowPeers_zero {n : Nat} [NeZero n] (idOf : Fin n → Nat) (len : Nat) :
    HasWindowPeers idOf len 0 := by
  intro _ _ _ _
  exact ⟨Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩

theorem hasWindowPeers_mono_len {n : Nat} [NeZero n] {idOf : Fin n → Nat}
    {len₁ len₂ count : Nat} (hle : len₁ ≤ len₂) (h : HasWindowPeers idOf len₂ count) :
    HasWindowPeers idOf len₁ count :=
  fun x a b hab => h x a b (Nat.le_trans hab hle)

theorem countRight_ge_of_peers {S : Type u} {M : Type v} {n : Nat} [NeZero n]
    (P : Protocol S M) (idOf : Fin n → Nat) {len count : Nat} (t : Nat)
    (hpeers : HasWindowPeers idOf len count)
    (hact : 0 < countRight P idOf t)
    (hlen : activityCount P idOf t + 1 ≤ len) :
    count ≤ countRight P idOf t := by
  obtain ⟨i, hi⟩ := exists_sentRight_of_countRight_pos P idOf t hact
  obtain ⟨g, hinj, hord⟩ := hpeers i (activeRightCount P idOf t) (activeLeftCount P idOf t) hlen
  unfold countRight
  apply sumFin_ge_of_inj _ g hinj
  intro r
  obtain ⟨hmap, hop⟩ := matchMap_orderPreserving (hord r)
  have hsame := sentRight_isSome_window_equiv P idOf t i (g r) _ hmap hop
  rw [hsame, hi]
  decide

theorem countLeft_ge_of_peers {S : Type u} {M : Type v} {n : Nat} [NeZero n]
    (P : Protocol S M) (idOf : Fin n → Nat) {len count : Nat} (t : Nat)
    (hpeers : HasWindowPeers idOf len count)
    (hact : 0 < countLeft P idOf t)
    (hlen : activityCount P idOf t + 1 ≤ len) :
    count ≤ countLeft P idOf t := by
  obtain ⟨i, hi⟩ := exists_sentLeft_of_countLeft_pos P idOf t hact
  obtain ⟨g, hinj, hord⟩ := hpeers i (activeRightCount P idOf t) (activeLeftCount P idOf t) hlen
  unfold countLeft
  apply sumFin_ge_of_inj _ g hinj
  intro r
  obtain ⟨hmap, hop⟩ := matchMap_orderPreserving (hord r)
  have hsame := sentLeft_isSome_window_equiv P idOf t i (g r) _ hmap hop
  rw [hsame, hi]
  decide

theorem activity_gt_of_uniqueElected_of_peers {S : Type u} {M : Type v} {n : Nat} [NeZero n]
    (P : Protocol S M) (idOf : Fin n → Nat) {Q count : Nat} (T : Nat)
    (hc : 2 ≤ count)
    (hpeers : HasWindowPeers idOf (Q + 1) count)
    (huniq : UniqueElected P idOf T) :
    Q < activityCount P idOf T := by
  obtain ⟨i, hi_el, hi_uniq⟩ := huniq
  by_cases hgt : Q < activityCount P idOf T
  · exact hgt
  · exfalso
    have hlen : activityCount P idOf T + 1 ≤ Q + 1 := by omega
    obtain ⟨g, hinj, hord⟩ := hpeers i (activeRightCount P idOf T) (activeLeftCount P idOf T) hlen
    let r0 : Fin count := ⟨0, by omega⟩
    let r1 : Fin count := ⟨1, by omega⟩
    obtain ⟨hmap0, hop0⟩ := matchMap_orderPreserving (hord r0)
    obtain ⟨hmap1, hop1⟩ := matchMap_orderPreserving (hord r1)
    have hel0 : electedAt P idOf T (g r0) = true := by
      rw [electedAt_window_equiv P idOf T i (g r0) _ hmap0 hop0, hi_el]
    have hel1 : electedAt P idOf T (g r1) = true := by
      rw [electedAt_window_equiv P idOf T i (g r1) _ hmap1 hop1, hi_el]
    have heq : g r0 = g r1 := (hi_uniq (g r0) hel0).trans (hi_uniq (g r1) hel1).symm
    have hr : r0 = r1 := hinj heq
    have hval : (0 : Nat) = 1 := congrArg Fin.val hr
    omega

theorem round_charge_le_roundSends_of_peers {S : Type u} {M : Type v} {n : Nat} [NeZero n]
    (P : Protocol S M) (idOf : Fin n → Nat) (w : Nat → Nat)
    (hw_anti : ∀ q₁ q₂, q₁ ≤ q₂ → w q₂ ≤ w q₁)
    (hw_peers : ∀ q, HasWindowPeers idOf (q + 1) (w q)) (t : Nat) :
    sumNat (activityCount P idOf (t + 1)) w ≤
      sumNat (activityCount P idOf t) w + roundSends P idOf t := by
  let q := activityCount P idOf t
  have hact_eq : activityCount P idOf (t + 1) =
      q + (if 0 < countRight P idOf t then 1 else 0) +
        (if 0 < countLeft P idOf t then 1 else 0) := by
    dsimp only [q, activityCount, activeRightCount, activeLeftCount]
    omega
  rw [hact_eq]
  change sumNat (q + (if 0 < countRight P idOf t then 1 else 0) +
      (if 0 < countLeft P idOf t then 1 else 0)) w ≤
    sumNat q w + (countRight P idOf t + countLeft P idOf t)
  by_cases hr : 0 < countRight P idOf t
  · by_cases hl : 0 < countLeft P idOf t
    · rw [ite_eq_left hr, ite_eq_left hl]
      simp only [sumNat]
      have hcr : w q ≤ countRight P idOf t :=
        countRight_ge_of_peers P idOf t (hw_peers q) hr (Nat.le_refl _)
      have hcl : w q ≤ countLeft P idOf t :=
        countLeft_ge_of_peers P idOf t (hw_peers q) hl (Nat.le_refl _)
      have hmono : w (q + 1) ≤ w q := hw_anti q (q + 1) (Nat.le_succ q)
      omega
    · rw [ite_eq_left hr, ite_eq_right hl, Nat.add_zero]
      simp only [sumNat]
      have hcr : w q ≤ countRight P idOf t :=
        countRight_ge_of_peers P idOf t (hw_peers q) hr (Nat.le_refl _)
      omega
  · by_cases hl : 0 < countLeft P idOf t
    · rw [ite_eq_right hr, ite_eq_left hl, Nat.add_zero]
      simp only [sumNat]
      have hcl : w q ≤ countLeft P idOf t :=
        countLeft_ge_of_peers P idOf t (hw_peers q) hl (Nat.le_refl _)
      omega
    · simp only [ite_eq_right hr, ite_eq_right hl, Nat.add_zero]
      omega

theorem potential_le_totalSends_of_peers {S : Type u} {M : Type v} {n : Nat} [NeZero n]
    (P : Protocol S M) (idOf : Fin n → Nat) (w : Nat → Nat)
    (hw_anti : ∀ q₁ q₂, q₁ ≤ q₂ → w q₂ ≤ w q₁)
    (hw_peers : ∀ q, HasWindowPeers idOf (q + 1) (w q)) (T : Nat) :
    sumNat (activityCount P idOf T) w ≤ totalSends P idOf T := by
  induction T with
  | zero =>
    simp [activityCount, activeRightCount, activeLeftCount, totalSends, sumNat]
  | succ T ih =>
    have hstep := round_charge_le_roundSends_of_peers P idOf w hw_anti hw_peers T
    change sumNat (activityCount P idOf (T + 1)) w ≤
      totalSends P idOf T + roundSends P idOf T
    omega

/-- Generic charging theorem: any nonincreasing weight function supported by verified window peers
yields a lower bound on total message sends whenever unique election requires activity `> Q`. -/
theorem totalSends_ge_of_peers {S : Type u} {M : Type v} {n : Nat} [NeZero n]
    (P : Protocol S M) (idOf : Fin n → Nat) (w : Nat → Nat) {Q count : Nat} (T : Nat)
    (hc : 2 ≤ count)
    (hQ_peers : HasWindowPeers idOf (Q + 1) count)
    (hw_anti : ∀ q₁ q₂, q₁ ≤ q₂ → w q₂ ≤ w q₁)
    (hw_peers : ∀ q, HasWindowPeers idOf (q + 1) (w q))
    (huniq : UniqueElected P idOf T) :
    sumNat Q w ≤ totalSends P idOf T := by
  have hgt : Q < activityCount P idOf T :=
    activity_gt_of_uniqueElected_of_peers P idOf T hc hQ_peers huniq
  have hmono : sumNat Q w ≤ sumNat (activityCount P idOf T) w :=
    sumNat_mono_bound (Nat.le_of_lt hgt) w
  exact Nat.le_trans hmono (potential_le_totalSends_of_peers P idOf w hw_anti hw_peers T)

/-! ### Base-9 Band Potential -/

/-- Least exponent `h` with `x < 9 ^ h`. -/
def bandExp9 : Nat → Nat
  | 0 => 0
  | q + 1 => bandExp9 ((q + 1) / 9) + 1
termination_by q => q
decreasing_by omega

theorem bandExp9_zero : bandExp9 0 = 0 := by rw [bandExp9]

theorem bandExp9_pos {q : Nat} (hq : 0 < q) : bandExp9 q = bandExp9 (q / 9) + 1 := by
  cases q with
  | zero => omega
  | succ q => rw [bandExp9]

theorem bandExp9_bounds_aux :
    ∀ m q, q < m → q < 9 ^ bandExp9 q ∧ (0 < q → 9 ^ (bandExp9 q - 1) ≤ q) := by
  intro m
  induction m with
  | zero => intro q hq; omega
  | succ m ih =>
    intro q hq
    cases q with
    | zero =>
      constructor
      · rw [bandExp9_zero]; decide
      · intro h; omega
    | succ q =>
      have hdiv_lt : (q + 1) / 9 < m := by omega
      have ⟨ih1, ih2⟩ := ih ((q + 1) / 9) hdiv_lt
      have hbe : bandExp9 (q + 1) = bandExp9 ((q + 1) / 9) + 1 := bandExp9_pos (Nat.succ_pos q)
      constructor
      · rw [hbe, Nat.pow_succ]
        omega
      · intro _
        rw [hbe, Nat.add_sub_cancel]
        by_cases h0 : (q + 1) / 9 = 0
        · rw [h0, bandExp9_zero, Nat.pow_zero]
          omega
        · have h2 := ih2 (by omega)
          have hbe' : 0 < bandExp9 ((q + 1) / 9) := by
            rw [bandExp9_pos (by omega)]
            omega
          have hpow : 9 ^ bandExp9 ((q + 1) / 9) = 9 ^ (bandExp9 ((q + 1) / 9) - 1) * 9 := by
            rw [← Nat.pow_succ]
            congr 1
            omega
          rw [hpow]
          omega

theorem lt_nine_pow_bandExp9 (q : Nat) : q < 9 ^ bandExp9 q :=
  (bandExp9_bounds_aux (q + 1) q (Nat.lt_succ_self q)).1

theorem nine_pow_pred_bandExp9_le {q : Nat} (hq : 0 < q) : 9 ^ (bandExp9 q - 1) ≤ q :=
  (bandExp9_bounds_aux (q + 1) q (Nat.lt_succ_self q)).2 hq

theorem bandExp9_le_of_lt_nine_pow {q h : Nat} (hlt : q < 9 ^ h) : bandExp9 q ≤ h := by
  by_cases hle : bandExp9 q ≤ h
  · exact hle
  · exfalso
    have hqpos : 0 < q := by
      by_cases hq0 : q = 0
      · subst hq0; rw [bandExp9_zero] at hle; omega
      · omega
    have hh : h ≤ bandExp9 q - 1 := by omega
    have h1 : 9 ^ h ≤ 9 ^ (bandExp9 q - 1) := nine_pow_le_nine_pow hh
    have h2 : 9 ^ (bandExp9 q - 1) ≤ q := nine_pow_pred_bandExp9_le hqpos
    omega

theorem bandExp9_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : bandExp9 q₁ ≤ bandExp9 q₂ :=
  bandExp9_le_of_lt_nine_pow (Nat.lt_of_le_of_lt h (lt_nine_pow_bandExp9 q₂))

theorem bandExp9_eq_of_bounds {q h : Nat} (h1 : 9 ^ h ≤ q) (h2 : q < 9 ^ (h + 1)) :
    bandExp9 q = h + 1 := by
  have hle : bandExp9 q ≤ h + 1 := bandExp9_le_of_lt_nine_pow h2
  have hge : h + 1 ≤ bandExp9 q := by
    by_cases hlt : bandExp9 q ≤ h
    · exfalso
      have h3 : 9 ^ bandExp9 q ≤ 9 ^ h := nine_pow_le_nine_pow hlt
      have h4 : q < 9 ^ bandExp9 q := lt_nine_pow_bandExp9 q
      omega
    · omega
  omega

theorem div_lt_iff_lt_mul {q μ b : Nat} (hμ : 0 < μ) :
    q / μ < b ↔ q < b * μ := by
  have hdiv : μ * (q / μ) + q % μ = q := Nat.div_add_mod q μ
  have hmod : q % μ < μ := Nat.mod_lt q hμ
  constructor
  · intro hlt
    have hle : q / μ + 1 ≤ b := hlt
    have hm : (q / μ + 1) * μ ≤ b * μ := Nat.mul_le_mul_right μ hle
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q / μ) μ] at hm
    omega
  · intro hlt
    by_cases h : q / μ < b
    · exact h
    · have hle : b ≤ q / μ := by omega
      have hm : b * μ ≤ (q / μ) * μ := Nat.mul_le_mul_right μ hle
      rw [Nat.mul_comm (q / μ) μ] at hm
      omega

theorem le_div_of_mul_le {q μ b : Nat} (hμ : 0 < μ) (h : b * μ ≤ q) :
    b ≤ q / μ := by
  by_cases hle : b ≤ q / μ
  · exact hle
  · exfalso
    have hlt : q / μ < b := by omega
    have := (div_lt_iff_lt_mul hμ).mp hlt
    omega

theorem div_mono {q₁ q₂ μ : Nat} (h : q₁ ≤ q₂) : q₁ / μ ≤ q₂ / μ := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · exact le_div_of_mul_le (by omega) (by
      have hdiv := Nat.div_add_mod q₁ μ
      rw [Nat.mul_comm]
      omega)

/-- Nonincreasing per-activity weight: `9 ^ (i - 1)` on `[C (i + 1), C i)` for `2 ≤ i < d`
and `9 ^ (d - 1)` on `[0, C d)`, where `C i = 9 ^ (d - i) * μ`. -/
def ringWeight (d μ q : Nat) : Nat :=
  if q < 9 ^ (d - 2) * μ then 9 ^ (d - 1 - bandExp9 (q / μ)) else 0

theorem ringWeight_antitone (d μ : Nat) {q₁ q₂ : Nat} (h : q₁ ≤ q₂) :
    ringWeight d μ q₂ ≤ ringWeight d μ q₁ := by
  unfold ringWeight
  by_cases h2 : q₂ < 9 ^ (d - 2) * μ
  · have h1 : q₁ < 9 ^ (d - 2) * μ := by omega
    rw [ite_eq_left h2, ite_eq_left h1]
    have hbe : bandExp9 (q₁ / μ) ≤ bandExp9 (q₂ / μ) := bandExp9_mono (div_mono h)
    exact nine_pow_le_nine_pow (by omega)
  · rw [ite_eq_right h2]
    exact Nat.zero_le _

theorem ringWeight_base {d μ q : Nat} (hq : q < μ) :
    ringWeight d μ q = 9 ^ (d - 1) := by
  have hlt : q < 9 ^ (d - 2) * μ := by
    have h1 : 1 * μ ≤ 9 ^ (d - 2) * μ := Nat.mul_le_mul_right μ (nine_pow_pos (d - 2))
    rw [Nat.one_mul] at h1
    omega
  have hdiv : q / μ = 0 := Nat.div_eq_of_lt hq
  unfold ringWeight
  rw [ite_eq_left hlt, hdiv, bandExp9_zero, Nat.sub_zero]

theorem ringWeight_on_band {d μ h j : Nat} (hμ : 0 < μ)
    (hh : h < d - 2) (hj : j < 8 * (9 ^ h * μ)) :
    ringWeight d μ (9 ^ h * μ + j) = 9 ^ (d - 2 - h) := by
  have heq : 9 ^ (h + 1) * μ = 9 ^ h * μ + 8 * (9 ^ h * μ) := by
    rw [Nat.pow_succ, Nat.mul_comm (9 ^ h) 9, Nat.mul_assoc]
    omega
  have hband_lt : 9 ^ h * μ + j < 9 ^ (h + 1) * μ := by omega
  have hlt_top : 9 ^ h * μ + j < 9 ^ (d - 2) * μ := by
    have hpow : 9 ^ (h + 1) * μ ≤ 9 ^ (d - 2) * μ :=
      Nat.mul_le_mul_right μ (nine_pow_le_nine_pow (by omega))
    omega
  have hge_div : 9 ^ h ≤ (9 ^ h * μ + j) / μ := le_div_of_mul_le hμ (by omega)
  have hlt_div : (9 ^ h * μ + j) / μ < 9 ^ (h + 1) := (div_lt_iff_lt_mul hμ).mpr hband_lt
  have hbe : bandExp9 ((9 ^ h * μ + j) / μ) = h + 1 := bandExp9_eq_of_bounds hge_div hlt_div
  unfold ringWeight
  rw [ite_eq_left hlt_top, hbe, show d - 1 - (h + 1) = d - 2 - h by omega]

theorem sumNat_ringWeight_nine_pow {d μ : Nat} (hd : 2 ≤ d) (hμ : 0 < μ) :
    ∀ k ≤ d - 2,
      sumNat (9 ^ k * μ) (ringWeight d μ) =
        9 ^ (d - 1) * μ + k * (8 * 9 ^ (d - 2) * μ) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    have hcongr : sumNat μ (ringWeight d μ) = sumNat μ (fun _ => 9 ^ (d - 1)) :=
      sumNat_congr (fun q hq => ringWeight_base hq)
    rw [hcongr, sumNat_const, Nat.mul_comm]
  | succ k ih =>
    intro hk
    have hsplit : 9 ^ (k + 1) * μ = 9 ^ k * μ + 8 * (9 ^ k * μ) := by
      rw [Nat.pow_succ, Nat.mul_comm (9 ^ k) 9, Nat.mul_assoc]
      omega
    rw [hsplit, sumNat_add]
    have hprev := ih (by omega)
    have hband : sumNat (8 * (9 ^ k * μ)) (fun j => ringWeight d μ (9 ^ k * μ + j)) =
        8 * 9 ^ (d - 2) * μ := by
      have hcongr : sumNat (8 * (9 ^ k * μ)) (fun j => ringWeight d μ (9 ^ k * μ + j)) =
          sumNat (8 * (9 ^ k * μ)) (fun _ => 9 ^ (d - 2 - k)) :=
        sumNat_congr (fun j hj => ringWeight_on_band hμ (by omega) hj)
      rw [hcongr, sumNat_const]
      calc
        8 * (9 ^ k * μ) * 9 ^ (d - 2 - k)
          = 8 * ((9 ^ k * μ) * 9 ^ (d - 2 - k)) := Nat.mul_assoc 8 (9 ^ k * μ) (9 ^ (d - 2 - k))
        _ = 8 * (9 ^ k * (μ * 9 ^ (d - 2 - k))) := by rw [Nat.mul_assoc (9 ^ k) μ]
        _ = 8 * (9 ^ k * (9 ^ (d - 2 - k) * μ)) := by rw [Nat.mul_comm μ (9 ^ (d - 2 - k))]
        _ = 8 * ((9 ^ k * 9 ^ (d - 2 - k)) * μ) := by rw [← Nat.mul_assoc (9 ^ k)]
        _ = 8 * (9 ^ (d - 2) * μ) := by
            rw [← nine_pow_add k (d - 2 - k), show k + (d - 2 - k) = d - 2 by omega]
        _ = 8 * 9 ^ (d - 2) * μ := (Nat.mul_assoc 8 (9 ^ (d - 2)) μ).symm
    rw [hprev, hband]
    change _ = 9 ^ (d - 1) * μ + (k + 1) * (8 * 9 ^ (d - 2) * μ)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-! ### Instantiation and Main Lower Bound Theorems -/

theorem generalId_ringWeight_peers {n d : Nat} [NeZero n]
    (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (q : Nat) :
    HasWindowPeers (generalId n d) (q + 1) (ringWeight d (paramMin n d) q) := by
  unfold ringWeight
  by_cases hq : q < 9 ^ (d - 2) * paramMin n d
  · rw [ite_eq_left hq]
    have hμ : 0 < paramMin n d := paramMin_pos hd hn
    have hdiv : q / paramMin n d < 9 ^ (d - 2) := (div_lt_iff_lt_mul hμ).mpr hq
    let h := bandExp9 (q / paramMin n d)
    have hh : h ≤ d - 2 := bandExp9_le_of_lt_nine_pow hdiv
    let i := d - h
    have hi1 : 1 ≤ i := by omega
    have hid : i ≤ d := by omega
    have hq_lt : q < 9 ^ h * paramMin n d :=
      (div_lt_iff_lt_mul hμ).mp (lt_nine_pow_bandExp9 (q / paramMin n d))
    have hlen : q + 1 ≤ 9 ^ (d - i) * paramMin n d + 1 := by
      rw [show d - i = h by omega]
      omega
    have hcnt : 9 ^ (i - 1) = 9 ^ (d - 1 - h) := by
      congr 1
      omega
    rw [← hcnt]
    exact hasWindowPeers_mono_len hlen (generalId_level_peers hd hn hi1 hid)
  · rw [ite_eq_right hq]
    exact hasWindowPeers_zero (generalId n d) (q + 1)

/-- Frederickson–Lynch (1987), §6, Theorem 16: for arbitrary ring size `n` and depth `d` with
`2 ≤ d` and `9 ^ (2 * d) ≤ n`, the explicit injective ID assignment `generalId n d` forces
`n * (d - 2) ≤ 81 * totalSends P (generalId n d) T` for every deterministic comparison-only
protocol `P` achieving unique election at boundary `T`. -/
theorem general_message_lower_bound {S : Type u} {M : Type v}
    (P : Protocol S M) (n d T : Nat) [NeZero n]
    (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n)
    (huniq : UniqueElected P (generalId n d) T) :
    n * (d - 2) ≤ 81 * totalSends P (generalId n d) T := by
  let μ := paramMin n d
  have hμ : 0 < μ := paramMin_pos hd hn
  have hQ_peers : HasWindowPeers (generalId n d) (9 ^ (d - 2) * μ + 1) 9 :=
    generalId_level_peers (n := n) (d := d) (i := 2) hd hn (by decide) hd
  have hsum : sumNat (9 ^ (d - 2) * μ) (ringWeight d μ) ≤ totalSends P (generalId n d) T :=
    totalSends_ge_of_peers P (generalId n d) (ringWeight d μ) T (by decide) hQ_peers
      (fun q₁ q₂ h => ringWeight_antitone d μ h)
      (generalId_ringWeight_peers hd hn) huniq
  have heval : sumNat (9 ^ (d - 2) * μ) (ringWeight d μ) =
      9 ^ (d - 1) * μ + (d - 2) * (8 * 9 ^ (d - 2) * μ) :=
    sumNat_ringWeight_nine_pow hd hμ (d - 2) (Nat.le_refl _)
  have hband : (d - 2) * (8 * 9 ^ (d - 2) * μ) ≤ totalSends P (generalId n d) T := by
    omega
  have hmul81 : 81 * ((d - 2) * (8 * 9 ^ (d - 2) * μ)) ≤ 81 * totalSends P (generalId n d) T :=
    Nat.mul_le_mul_left 81 hband
  have hpow : 81 * 9 ^ (d - 2) = paramN d := by
    unfold paramN
    have h81 : 81 = 9 ^ 2 := by decide
    rw [h81, ← nine_pow_add, show 2 + (d - 2) = d by omega]
  have hlhs : 4 * (2 * paramN d * μ) * (d - 2) =
      81 * ((d - 2) * (8 * 9 ^ (d - 2) * μ)) := by
    calc
      4 * (2 * paramN d * μ) * (d - 2)
        = (d - 2) * (8 * (paramN d * μ)) := by
          rw [Nat.mul_comm _ (d - 2), Nat.mul_assoc 2, ← Nat.mul_assoc 4 2]
      _ = (d - 2) * (8 * (81 * 9 ^ (d - 2) * μ)) := by
          rw [← hpow]
      _ = 81 * ((d - 2) * (8 * 9 ^ (d - 2) * μ)) := by
          rw [Nat.mul_assoc 81 (9 ^ (d - 2)), ← Nat.mul_assoc 8 81, Nat.mul_comm 8 81,
              Nat.mul_assoc 81 8, ← Nat.mul_assoc (d - 2) 81, Nat.mul_comm (d - 2) 81,
              Nat.mul_assoc 81 (d - 2), ← Nat.mul_assoc 8 (9 ^ (d - 2))]
  have h4 : n * (d - 2) ≤ 4 * (2 * paramN d * μ) * (d - 2) := by
    have h1 : n ≤ 4 * (2 * paramN d * μ) := by
      have hb : n ≤ 2 * paramN d * μ := le_two_mul_paramN_mul_paramMin hd hn
      omega
    exact Nat.mul_le_mul_right (d - 2) h1
  omega

/-- Injectivity of the log-instantiated ID assignment for every ring size `n ≥ 9 ^ 4`. -/
theorem generalId_log_injective {n : Nat} (hn : 9 ^ 4 ≤ n) :
    Function.Injective (generalId n (Nat.log 9 n / 2)) := by
  have hlog4 : 4 ≤ Nat.log 9 n := by
    by_cases h : 4 ≤ Nat.log 9 n
    · exact h
    · exfalso
      have hle : 9 ^ (Nat.log 9 n + 1) ≤ 9 ^ 4 := nine_pow_le_nine_pow (by omega)
      have hlt : n < 9 ^ (Nat.log 9 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      omega
  have hd : 2 ≤ Nat.log 9 n / 2 := by omega
  have hn' : 9 ^ (2 * (Nat.log 9 n / 2)) ≤ n :=
    Nat.le_trans (nine_pow_le_nine_pow (by omega)) (Nat.pow_log_le_self 9 (by omega))
  exact generalId_injective hd hn'

/-- Asymptotic `Ω(n log n)` corollary instantiating `d = Nat.log 9 n / 2` for every ring size
`n ≥ 9 ^ 4` (including odd and prime sizes). -/
theorem general_message_lower_bound_log {S : Type u} {M : Type v}
    (P : Protocol S M) (n T : Nat) [NeZero n]
    (hn : 9 ^ 4 ≤ n)
    (huniq : UniqueElected P (generalId n (Nat.log 9 n / 2)) T) :
    n * (Nat.log 9 n / 2 - 2) ≤ 81 * totalSends P (generalId n (Nat.log 9 n / 2)) T := by
  have hlog4 : 4 ≤ Nat.log 9 n := by
    by_cases h : 4 ≤ Nat.log 9 n
    · exact h
    · exfalso
      have hle : 9 ^ (Nat.log 9 n + 1) ≤ 9 ^ 4 := nine_pow_le_nine_pow (by omega)
      have hlt : n < 9 ^ (Nat.log 9 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      omega
  have hd : 2 ≤ Nat.log 9 n / 2 := by omega
  have hn' : 9 ^ (2 * (Nat.log 9 n / 2)) ≤ n :=
    Nat.le_trans (nine_pow_le_nine_pow (by omega)) (Nat.pow_log_le_self 9 (by omega))
  exact general_message_lower_bound P n (Nat.log 9 n / 2) T hd hn' huniq

/-- Division-free explicit `Ω(n log n)` form of `general_message_lower_bound_log`. -/
theorem general_message_lower_bound_log_explicit {S : Type u} {M : Type v}
    (P : Protocol S M) (n T : Nat) [NeZero n]
    (hn : 9 ^ 4 ≤ n)
    (huniq : UniqueElected P (generalId n (Nat.log 9 n / 2)) T) :
    n * (Nat.log 9 n - 5) ≤ 162 * totalSends P (generalId n (Nat.log 9 n / 2)) T := by
  have hbase := general_message_lower_bound_log P n T hn huniq
  have h1 : n * (Nat.log 9 n - 5) ≤ n * (2 * (Nat.log 9 n / 2 - 2)) :=
    Nat.mul_le_mul_left n (by omega)
  have h2 : n * (2 * (Nat.log 9 n / 2 - 2)) = 2 * (n * (Nat.log 9 n / 2 - 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
  omega

export DistributedAlgorithms.RingReplication (generalId generalId_injective)

end DistributedAlgorithms.GeneralComparisonRingLowerBound

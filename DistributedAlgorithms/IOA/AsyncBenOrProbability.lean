import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

namespace DistributedAlgorithms.IOA.AsyncBenOr

open MeasureTheory Set Filter
open scoped Classical Topology

abbrev Tape := Nat → Bool

/-- The observed random bits, most recent first. An idle step reveals an
unused fresh bit too. This only gives the adversary additional independent
randomness. -/
def history (ω : Tape) : Nat → List Bool
  | 0 => []
  | t + 1 => ω t :: history ω t

@[simp] theorem history_length (ω : Tape) (t : Nat) : (history ω t).length = t := by
  induction t <;> simp_all [history]

def cylinder (h : List Bool) : Set Tape :=
  {ω | history ω h.length = h}

theorem cylinder_cons (b : Bool) (h : List Bool) :
    cylinder (b :: h) = cylinder h ∩ {ω | ω h.length = b} := by
  ext ω
  simp [cylinder, history, and_comm]

theorem cylinder_measurable (h : List Bool) : MeasurableSet (cylinder h) := by
  induction h with
  | nil => simp [cylinder, history]
  | cons b h ih =>
    rw [cylinder_cons]
    change MeasurableSet (cylinder h ∩ (fun ω : Tape => ω h.length) ⁻¹' {b})
    exact ih.inter ((measurable_pi_apply h.length) (MeasurableSet.singleton b))

theorem cylinder_split (h : List Bool) :
    cylinder h = cylinder (false :: h) ∪ cylinder (true :: h) := by
  ext ω
  simp only [cylinder_cons, mem_union, mem_inter_iff, mem_ofPred_eq]
  cases ω h.length <;> simp

theorem cylinder_disjoint (h : List Bool) :
    Disjoint (cylinder (false :: h)) (cylinder (true :: h)) := by
  rw [cylinder_cons, cylinder_cons]
  exact Set.disjoint_left.mpr (fun ω ⟨_, h₀⟩ ⟨_, h₁⟩ => by simp_all)

def atDepth (E : List Bool → Prop) (t : Nat) : Set Tape :=
  {ω | E (history ω t)}

theorem atDepth_measurable (E : List Bool → Prop) (t : Nat) :
    MeasurableSet (atDepth E t) := by
  have eq : atDepth E t = ⋃ h : {h : List Bool // h.length = t ∧ E h}, cylinder h := by
    ext ω
    simp only [atDepth, mem_ofPred_eq, mem_iUnion, cylinder]
    constructor
    · intro h
      exact ⟨⟨history ω t, history_length ω t, h⟩, by simp⟩
    · rintro ⟨⟨h, ht, hE⟩, he⟩
      simp only [ht] at he
      simpa [he] using hE
  rw [eq]
  exact MeasurableSet.iUnion (fun h => cylinder_measurable h)

def Fresh (μ : Measure Tape) : Prop :=
  ∀ h b, μ.real (cylinder (b :: h)) = μ.real (cylinder h) / 2

theorem finite_prefix_bound (μ : Measure Tape) [IsProbabilityMeasure μ] (fresh : Fresh μ)
    (E : List Bool → Prop) (credit : List Bool → ℝ)
    (nonneg : ∀ h, 0 ≤ credit h)
    (hit : ∀ h, E h → 1 ≤ credit h)
    (split : ∀ h, (credit (false :: h) + credit (true :: h)) / 2 ≤ credit h)
    (h : List Bool) (d : Nat) :
    μ.real (atDepth E (h.length + d) ∩ cylinder h) ≤ credit h * μ.real (cylinder h) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.add_zero]
    by_cases he : E h
    · have hm := measureReal_mono (μ := μ) (Set.inter_subset_right :
          atDepth E h.length ∩ cylinder h ⊆ cylinder h)
      exact hm.trans (le_mul_of_one_le_left measureReal_nonneg (hit h he))
    · have empty : atDepth E h.length ∩ cylinder h = ∅ := by
        ext ω
        simp only [atDepth, cylinder, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨a, b⟩
        exact he (b ▸ a)
      rw [empty, measureReal_empty]
      exact mul_nonneg (nonneg h) measureReal_nonneg
  | succ d ih =>
    let A := atDepth E (h.length + (d + 1))
    have hd : Disjoint (A ∩ cylinder (false :: h)) (A ∩ cylinder (true :: h)) :=
      (cylinder_disjoint h).mono inter_subset_right inter_subset_right
    change μ.real (A ∩ cylinder h) ≤ _
    conv_lhs => rw [cylinder_split h, inter_union_distrib_left]
    rw [measureReal_union hd ((atDepth_measurable E _).inter (cylinder_measurable _))]
    have h₀ := ih (false :: h)
    have h₁ := ih (true :: h)
    simp only [List.length_cons] at h₀ h₁
    rw [show h.length + 1 + d = h.length + (d + 1) by omega] at h₀ h₁
    change μ.real (A ∩ _) ≤ _ at h₀ h₁
    calc
      _ ≤ credit (false :: h) * μ.real (cylinder (false :: h)) +
          credit (true :: h) * μ.real (cylinder (true :: h)) := add_le_add h₀ h₁
      _ = ((credit (false :: h) + credit (true :: h)) / 2) * μ.real (cylinder h) := by
        rw [fresh, fresh]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (split h) measureReal_nonneg

structure Trial where
  started : Nat
  remaining : Nat
  missed : Nat

/-- Try a new epoch after the first mismatch. If the budget of possible
requests is exhausted, this trial cannot fail. -/
def trial (B : Nat) (target : List Bool → Nat → Option Bool) : List Bool → Trial
  | [] => ⟨0, B, 0⟩
  | b :: h =>
    let s := trial B target h
    match s.remaining, target h s.started with
    | k + 1, some a => if b = a then { s with remaining := k }
        else ⟨h.length + 1, B, s.missed + 1⟩
    | _, _ => s

theorem trial_missed_mono (B : Nat) (target : List Bool → Nat → Option Bool)
    (b : Bool) (h : List Bool) :
    (trial B target h).missed ≤ (trial B target (b :: h)).missed := by
  simp only [trial]
  split <;> simp_all
  split <;> simp_all

noncomputable def losing (m : Nat) : ℝ := 1 - (1 / 2 : ℝ) ^ m

theorem losing_nonneg (m : Nat) : 0 ≤ losing m := by
  unfold losing
  exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem losing_lt_one (m : Nat) : losing m < 1 := by
  unfold losing
  have : 0 < (1 / 2 : ℝ) ^ m := by positivity
  linarith

noncomputable def capital (B k : Nat) (s : Trial) : ℝ :=
  if k ≤ s.missed then 1 else losing s.remaining * losing B ^ (k - s.missed - 1)

theorem capital_initial (B k : Nat) (target : List Bool → Nat → Option Bool) :
    capital B k (trial B target []) = losing B ^ k := by
  cases k with
  | zero => simp [capital]
  | succ k => simp [capital, trial, pow_succ, mul_comm]

theorem losing_succ (m : Nat) : losing (m + 1) = (losing m + 1) / 2 := by
  simp only [losing, pow_succ]
  ring

theorem capital_pair (B k start m missed next : Nat) :
    (capital B k ⟨start, m, missed⟩ + capital B k ⟨next, B, missed + 1⟩) / 2 =
      capital B k ⟨start, m + 1, missed⟩ := by
  by_cases hk : k ≤ missed
  · have hs : k ≤ missed + 1 := by omega
    simp [capital, hk, hs]
  by_cases hs : k ≤ missed + 1
  · have he : k - missed - 1 = 0 := by omega
    simp [capital, hk, hs, he, losing_succ]
  · have he : k - missed - 1 = (k - (missed + 1) - 1) + 1 := by omega
    simp only [capital, hk, hs, ↓reduceIte]
    rw [losing_succ, he, pow_succ]
    ring

theorem capital_split (B k : Nat) (target : List Bool → Nat → Option Bool)
    (h : List Bool) :
    (capital B k (trial B target (false :: h)) + capital B k (trial B target (true :: h))) / 2 ≤
      capital B k (trial B target h) := by
  generalize hs : trial B target h = s
  have expand (b : Bool) : trial B target (b :: h) =
      match s.remaining, target h s.started with
      | j + 1, some a => if b = a then { s with remaining := j }
          else ⟨h.length + 1, B, s.missed + 1⟩
      | _, _ => s := by rw [trial, hs]
  rw [expand, expand]
  cases s with
  | mk start m missed =>
    cases m with
    | zero => simp
    | succ m =>
      cases htarget : target h start with
      | none => simp
      | some a =>
        cases a
        · simpa using (capital_pair B k start m missed (h.length + 1)).le
        · simpa [add_comm] using (capital_pair B k start m missed (h.length + 1)).le

def everMiss (B : Nat) (target : List Bool → Nat → Option Bool) (k : Nat) : Set Tape :=
  ⋃ t, atDepth (fun h => k ≤ (trial B target h).missed) t

theorem missed_monotone (B : Nat) (target : List Bool → Nat → Option Bool) (ω : Tape) :
    Monotone (fun t => (trial B target (history ω t)).missed) := by
  apply monotone_nat_of_le_succ
  intro t
  exact trial_missed_mono B target (ω t) (history ω t)

theorem trial_tail (μ : Measure Tape) [IsProbabilityMeasure μ] (fresh : Fresh μ)
    (B : Nat) (target : List Bool → Nat → Option Bool) (k : Nat) :
    μ (everMiss B target k) ≤ ENNReal.ofReal (losing B ^ k) := by
  have hm : Monotone (atDepth (fun h => k ≤ (trial B target h).missed)) :=
    fun _ _ ht ω h => h.trans (missed_monotone B target ω ht)
  rw [everMiss, hm.measure_iUnion]
  apply iSup_le
  intro t
  have hf := finite_prefix_bound μ fresh (fun h => k ≤ (trial B target h).missed)
    (fun h => capital B k (trial B target h))
    (fun h => by
      unfold capital
      split
      · norm_num
      · exact mul_nonneg (losing_nonneg _) (pow_nonneg (losing_nonneg _) _))
    (fun h hh => by simp [capital, hh]) (capital_split B k target) [] t
  have hroot : cylinder [] = univ := by ext; simp [cylinder, history]
  rw [hroot, inter_univ, capital_initial, show μ.real univ = 1 by simp, mul_one] at hf
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
    (ENNReal.ofReal_le_ofReal hf)

theorem probability_zero_infinitely_many_missed (μ : Measure Tape) [IsProbabilityMeasure μ]
    (fresh : Fresh μ) (B : Nat) (target : List Bool → Nat → Option Bool) :
    μ (⋂ k, everMiss B target k) = 0 := by
  let A := ⋂ k, everMiss B target k
  have bound (k : Nat) : μ.real A ≤ losing B ^ k := by
    have hm := (measure_mono (iInter_subset (everMiss B target) k)).trans
      (trial_tail μ fresh B target k)
    have hr := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hm
    rwa [ENNReal.toReal_ofReal (pow_nonneg (losing_nonneg B) k)] at hr
  have zero : μ.real A ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (losing_nonneg B) (losing_lt_one B)) bound
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm zero measureReal_nonneg)).resolve_right
    (measure_ne_top μ A)

noncomputable def fairBit : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure fairBit := by unfold fairBit; infer_instance

/-- Independent fair bits on the infinite tape. -/
noncomputable def fairTape : Measure Tape := Measure.infinitePi (fun _ => fairBit)

instance : IsProbabilityMeasure fairTape := by unfold fairTape; infer_instance

theorem fairBit_singleton (b : Bool) : fairBit {b} = (1 / 2 : ENNReal) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top fairBit {b}),
    ← ENNReal.ofReal_toReal (show (1 / 2 : ENNReal) ≠ ⊤ by simp)]
  congr 1
  cases b <;> rw [show (fairBit _).toReal = fairBit.real _ from rfl] <;>
    norm_num [fairBit, ProbabilityTheory.bernoulliMeasure_real_apply, unitInterval.symm]

def coordinates : List Bool → Nat → Set Bool
  | [] => fun _ => univ
  | b :: h => Function.update (coordinates h) h.length {b}

theorem cylinder_coordinates (h : List Bool) :
    cylinder h = (↑(Finset.range h.length) : Set Nat).pi (coordinates h) := by
  induction h with
  | nil =>
    ext ω
    simp [cylinder, history]
  | cons b h ih =>
    rw [cylinder_cons, ih]
    ext ω
    simp only [List.length_cons, Finset.range_add_one, Finset.coe_insert, Set.mem_inter_iff,
      mem_ofPred_eq, Set.mem_pi, Set.mem_insert_iff, coordinates]
    constructor
    · rintro ⟨hω, hb⟩ i (rfl | hi)
      · simp [hb]
      · have he : i ≠ h.length := ne_of_lt (Finset.mem_range.mp hi)
        rw [Function.update_of_ne he]
        exact hω i hi
    · intro hω
      refine ⟨fun i hi => ?_, ?_⟩
      · have he : i ≠ h.length := ne_of_lt (Finset.mem_range.mp hi)
        simpa [Function.update_of_ne he] using hω i (Or.inr hi)
      · simpa using hω h.length (Or.inl rfl)

theorem fairTape_fresh : Fresh fairTape := by
  intro h b
  have m (h : List Bool) (i : Nat) : MeasurableSet (coordinates h i) := by
    induction h with
    | nil => exact MeasurableSet.univ
    | cons b h ih =>
      by_cases he : i = h.length
      · subst i
        simp [coordinates]
      · simp [coordinates, Function.update_of_ne he]
  unfold Measure.real fairTape
  rw [cylinder_coordinates, cylinder_coordinates, Measure.infinitePi_pi _ (fun i _ => m _ i),
    Measure.infinitePi_pi _ (fun i _ => m _ i)]
  simp only [List.length_cons, Finset.range_add_one]
  rw [Finset.prod_insert (fun hi => Nat.lt_irrefl _ (Finset.mem_range.mp hi))]
  have rest : (∏ i ∈ Finset.range h.length, fairBit (coordinates (b :: h) i)) =
      ∏ i ∈ Finset.range h.length, fairBit (coordinates h i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [coordinates, Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hi))]
  rw [rest]
  simp [coordinates, fairBit_singleton, ENNReal.toReal_mul,
    div_eq_mul_inv, mul_comm]

end DistributedAlgorithms.IOA.AsyncBenOr

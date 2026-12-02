import DistributedAlgorithms.ResourceAllocation.LehmannRabinTiming
import DistributedAlgorithms.ResourceAllocation.LehmannRabinExecution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Probability and Final Theorem Layer for Lehmann–Rabin (Lynch §11.4)

This module builds the probability space, history-dependent timed scheduler
resolution against `closedProb`, prefix-fiber cylinder laws, Lemma 11.7
composition on actual first-hit prefix partitions, Theorem 11.16 (`≥ 1/16`
within `14ℓ`), repeated-trial convergence (Exercise 11.12(a)), and Theorem 11.17
(unconditional safety/exit guarantees on supported runs together with
almost-sure global progress for all admissible timed schedulers).
-/

namespace DistributedAlgorithms.ResourceAllocation.LehmannRabin

open MeasureTheory IOA
open SharedMemory.LocalReplay hiding closed
open MutualExclusion hiding Solves

set_option allowUnsafeReducibility true in
attribute [local reducible] MutualExclusion.ports RestrictedSignature.toSignature
open scoped NNReal ENNReal

section ENNRealHelpers

private theorem ofNat_ne_zero_ennreal (k : Nat) [k.AtLeastTwo] :
    (OfNat.ofNat k : ENNReal) ≠ 0 := by
  rw [← Nat.cast_ofNat, ← ENNReal.coe_natCast]
  intro h
  have hnn : ((k : Nat) : ℝ≥0) = 0 := ENNReal.coe_eq_zero.mp h
  have hk0 : k = 0 := Nat.cast_eq_zero.mp hnn
  have hk2 : 2 ≤ k := Nat.AtLeastTwo.prop
  omega

private theorem ofNat_ne_top_ennreal (k : Nat) [k.AtLeastTwo] :
    (OfNat.ofNat k : ENNReal) ≠ ⊤ := by
  rw [← Nat.cast_ofNat, ← ENNReal.coe_natCast]
  exact ENNReal.coe_ne_top

private theorem inv_two_mul_inv_two :
    (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ = (4 : ENNReal)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (ofNat_ne_zero_ennreal 2)) (Or.inl (ofNat_ne_top_ennreal 2))]
  congr 1
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
  exact Nat.cast_ofNat

private theorem inv_four_mul_inv_four :
    (4 : ENNReal)⁻¹ * (4 : ENNReal)⁻¹ = (16 : ENNReal)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (ofNat_ne_zero_ennreal 4)) (Or.inl (ofNat_ne_top_ennreal 4))]
  congr 1
  rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul]
  exact Nat.cast_ofNat

private theorem inv_four_le_one : (4 : ENNReal)⁻¹ ≤ 1 := by
  rw [← one_div,
    ENNReal.div_le_iff_le_mul (Or.inl (ofNat_ne_zero_ennreal 4)) (Or.inl (ofNat_ne_top_ennreal 4))]
  simp only [one_mul]
  rw [← Nat.cast_one, ← Nat.cast_ofNat (n := 4), ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
    ENNReal.coe_le_coe]
  exact Nat.cast_le.mpr (by decide)

private theorem inv_sixteen_add_fifteen_div_sixteen :
    (16 : ENNReal)⁻¹ + (15 : ENNReal) / 16 = 1 := by
  rw [← one_div, ← ENNReal.add_div]
  have hsum : (1 : ENNReal) + 15 = 16 := by
    rw [← Nat.cast_one, ← Nat.cast_ofNat (n := 15), ← Nat.cast_add]
    exact Nat.cast_ofNat
  rw [hsum]
  exact ENNReal.div_self (ofNat_ne_zero_ennreal 16) (ofNat_ne_top_ennreal 16)

private theorem fifteen_div_sixteen_lt_one : (15 : ENNReal) / 16 < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl (ofNat_ne_zero_ennreal 16)) (Or.inl (ofNat_ne_top_ennreal 16))]
  simp only [one_mul]
  rw [← Nat.cast_ofNat (n := 15), ← Nat.cast_ofNat (n := 16), ← ENNReal.coe_natCast,
    ← ENNReal.coe_natCast, ENNReal.coe_lt_coe]
  exact Nat.cast_lt.mpr (by decide)

end ENNRealHelpers

section CoinSpace

/-- Coordinate of a fresh fair binary coin draw: philosopher `i` and its
zero-based flip index `c`. -/
abbrev CoinIdx (n : Nat) := Fin n × Nat

/-- Full product tape of independent fair coin draws, one stream per philosopher. -/
abbrev CoinTape (n : Nat) := CoinIdx n → ForkSide

instance : MeasurableSpace ForkSide := ⊤

instance : MeasurableSingletonClass ForkSide := ⟨fun _ => trivial⟩

/-- Fair binary probability measure on `ForkSide` (`1/2` on `.left`, `1/2` on `.right`). -/
noncomputable def fairForkMeasure : Measure ForkSide :=
  (2 : ENNReal)⁻¹ • Measure.dirac ForkSide.left +
    (2 : ENNReal)⁻¹ • Measure.dirac ForkSide.right

instance : IsProbabilityMeasure fairForkMeasure := by
  constructor
  simp [fairForkMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_two_add_inv_two]

theorem fairForkMeasure_singleton (d : ForkSide) :
    fairForkMeasure {d} = (2 : ENNReal)⁻¹ := by
  cases d with
  | left =>
    simp [fairForkMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  | right =>
    simp [fairForkMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton _)]

/-- Product probability measure of independent fair coin draws indexed by `Fin n × Nat`. -/
noncomputable def coinMeasure (n : Nat) : Measure (CoinTape n) :=
  Measure.infinitePi fun _ : CoinIdx n => fairForkMeasure

instance (n : Nat) : IsProbabilityMeasure (coinMeasure n) := by
  unfold coinMeasure
  infer_instance

/-- Finite-bit cylinder fixing the coordinates in `S` to match `f`. -/
def coinCylinder {n : Nat} (S : Finset (CoinIdx n)) (f : CoinIdx n → ForkSide) :
    Set (CoinTape n) :=
  Set.pi (S : Set (CoinIdx n)) fun idx => {f idx}

@[simp]
theorem mem_coinCylinder {n : Nat} {S : Finset (CoinIdx n)}
    {f : CoinIdx n → ForkSide} {ω : CoinTape n} :
    ω ∈ coinCylinder S f ↔ ∀ idx ∈ S, ω idx = f idx := by
  simp [coinCylinder, Set.mem_pi]

theorem coinCylinder_empty {n : Nat} (f : CoinIdx n → ForkSide) :
    coinCylinder (∅ : Finset (CoinIdx n)) f = Set.univ := by
  ext ω
  simp

theorem coinCylinder_insert {n : Nat} (idx : CoinIdx n) (S : Finset (CoinIdx n))
    (f : CoinIdx n → ForkSide) :
    coinCylinder (insert idx S) f = coinCylinder S f ∩ {ω : CoinTape n | ω idx = f idx} := by
  ext ω
  simp only [mem_coinCylinder, Finset.mem_insert, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Or.inr hj), h idx (Or.inl rfl)⟩
  · rintro ⟨hS, hidx⟩ j (rfl | hj)
    · exact hidx
    · exact hS j hj

theorem measurableSet_coinCylinder {n : Nat}
    (S : Finset (CoinIdx n)) (f : CoinIdx n → ForkSide) :
    MeasurableSet (coinCylinder S f) :=
  MeasurableSet.pi S.finite_toSet.countable fun _ _ => trivial

theorem coinMeasure_coinCylinder {n : Nat}
    (S : Finset (CoinIdx n)) (f : CoinIdx n → ForkSide) :
    coinMeasure n (coinCylinder S f) = ((2 : ENNReal)⁻¹) ^ S.card := by
  unfold coinMeasure coinCylinder
  rw [Measure.infinitePi_pi (μ := fun _ : CoinIdx n => fairForkMeasure) (s := S)
    (t := fun idx => {f idx}) (fun _ _ => trivial)]
  simp [fairForkMeasure_singleton]

/-- Prescribing two distinct fresh coin coordinates outside `S` multiplies the
exact cylinder mass by `1/4`. -/
theorem coinMeasure_coinCylinder_inter_pair {n : Nat}
    (S : Finset (CoinIdx n)) (f : CoinIdx n → ForkSide)
    {c₁ c₂ : CoinIdx n} (hc₁ : c₁ ∉ S) (hc₂ : c₂ ∉ S) (hne : c₁ ≠ c₂)
    (d₁ d₂ : ForkSide) :
    coinMeasure n (coinCylinder S f ∩ {ω : CoinTape n | ω c₁ = d₁ ∧ ω c₂ = d₂}) =
      (4 : ENNReal)⁻¹ * coinMeasure n (coinCylinder S f) := by
  let f' : CoinIdx n → ForkSide := fun idx =>
    if idx = c₁ then d₁ else if idx = c₂ then d₂ else f idx
  have hEq : coinCylinder S f ∩ {ω : CoinTape n | ω c₁ = d₁ ∧ ω c₂ = d₂} =
      coinCylinder (insert c₁ (insert c₂ S)) f' := by
    ext ω
    simp only [Set.mem_inter_iff, mem_coinCylinder, Set.mem_ofPred_eq, Finset.mem_insert]
    constructor
    · rintro ⟨hS, h1, h2⟩ idx (rfl | rfl | hmem)
      · simp [f', h1]
      · simp [f', hne.symm, h2]
      · have hne1 : idx ≠ c₁ := fun h => hc₁ (h ▸ hmem)
        have hne2 : idx ≠ c₂ := fun h => hc₂ (h ▸ hmem)
        simp [f', hne1, hne2, hS idx hmem]
    · intro h
      refine ⟨fun idx hmem => ?_, ?_, ?_⟩
      · have hne1 : idx ≠ c₁ := fun hEq => hc₁ (hEq ▸ hmem)
        have hne2 : idx ≠ c₂ := fun hEq => hc₂ (hEq ▸ hmem)
        simpa [f', hne1, hne2] using h idx (Or.inr (Or.inr hmem))
      · simpa [f'] using h c₁ (Or.inl rfl)
      · simpa [f', hne.symm] using h c₂ (Or.inr (Or.inl rfl))
  rw [hEq, coinMeasure_coinCylinder, coinMeasure_coinCylinder]
  have hc₁' : c₁ ∉ insert c₂ S := by
    simp [hne, hc₁]
  have hcard : (insert c₁ (insert c₂ S)).card = S.card + 2 := by
    rw [Finset.card_insert_eq_ite, ite_eq_right hc₁', Finset.card_insert_eq_ite, ite_eq_right hc₂]
  rw [hcard, pow_succ, pow_succ, mul_assoc, mul_comm (((2 : ENNReal)⁻¹) ^ S.card)]
  congr 1
  exact inv_two_mul_inv_two

end CoinSpace

section TimedSchedulerResolution

/-- Finite observed timed execution history: initial configuration (at time `0`),
followed by observed `(action, nextState, timestamp)` steps. -/
inductive TimedHistory {n : Nat} (U : Collection (sig n)) where
  | start (s : Config U)
  | snoc (h : TimedHistory U) (a : Label (sig n)) (t : Config U) (τ : ℝ≥0)

/-- Current configuration at the end of observed timed history `h`. -/
def TimedHistory.lastState {n : Nat} {U : Collection (sig n)} :
    TimedHistory U → Config U
  | .start s => s
  | .snoc _ _ t _ => t

/-- Current timestamp at the end of observed timed history `h` (`0` initially). -/
def TimedHistory.lastTime {n : Nat} {U : Collection (sig n)} :
    TimedHistory U → ℝ≥0
  | .start _ => 0
  | .snoc _ _ _ τ => τ

/-- Number of steps recorded in observed timed history `h`. -/
def TimedHistory.length {n : Nat} {U : Collection (sig n)} :
    TimedHistory U → Nat
  | .start _ => 0
  | .snoc h _ _ _ => h.length + 1

/-- Number of `.flip` actions performed by philosopher `i` in observed history `h`. -/
def TimedHistory.flipCount {n : Nat} {U : Collection (sig n)}
    (i : Fin n) : TimedHistory U → Nat
  | .start _ => 0
  | .snoc h a _ _ =>
    match a with
    | ⟨j, .internal .flip⟩ => if j = i then h.flipCount i + 1 else h.flipCount i
    | _ => h.flipCount i

/-- Exact finite set of coin coordinates `(i, c)` with `c < h.flipCount i`
consumed along observed timed history `h`. -/
def consumedCoins {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) : Finset (CoinIdx n) :=
  Finset.univ.biUnion fun i : Fin n =>
    (Finset.range (h.flipCount i)).image fun c => (i, c)

theorem mem_consumedCoins {n : Nat} {U : Collection (sig n)}
    {h : TimedHistory U} {idx : CoinIdx n} :
    idx ∈ consumedCoins h ↔ idx.2 < h.flipCount idx.1 := by
  rcases idx with ⟨i, c⟩
  simp [consumedCoins]

theorem consumedCoins_start {n : Nat} {U : Collection (sig n)} (s : Config U) :
    consumedCoins (.start s : TimedHistory U) = ∅ := by
  ext idx
  simp [mem_consumedCoins, TimedHistory.flipCount]

theorem consumedCoins_snoc_flip {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) (i : Fin n) (t : Config U) (τ : ℝ≥0) :
    consumedCoins (h.snoc ⟨i, .internal .flip⟩ t τ) =
      insert (i, h.flipCount i) (consumedCoins h) := by
  ext ⟨j, c⟩
  simp only [mem_consumedCoins, Finset.mem_insert, Prod.mk.injEq, TimedHistory.flipCount]
  by_cases hji : j = i
  · subst hji
    simp only [ite_true, true_and]
    omega
  · simp [hji, Ne.symm hji]

theorem consumedCoins_snoc_of_not_flip {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) (a : Label (sig n)) (t : Config U) (τ : ℝ≥0)
    (hnot : ∀ i : Fin n, a ≠ ⟨i, .internal .flip⟩) :
    consumedCoins (h.snoc a t τ) = consumedCoins h := by
  ext ⟨j, c⟩
  simp only [mem_consumedCoins]
  have hfc : (h.snoc a t τ).flipCount j = h.flipCount j := by
    rcases a with ⟨i, op⟩
    cases op with
    | internal lop =>
      cases lop
      exact absurd rfl (hnot i)
    | port _ _ | access _ _ | user _ => rfl
  rw [hfc]

theorem updateProc_wait_inj {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) {d₁ d₂ : ForkSide}
    (h : updateProc s i ⟨.wait, d₁⟩ = updateProc s i ⟨.wait, d₂⟩) : d₁ = d₂ := by
  cases d₁ with
  | left =>
    cases d₂ with
    | left => rfl
    | right => exact absurd h.symm (updateProc_wait_right_ne_left s i)
  | right =>
    cases d₂ with
    | left => exact absurd h (updateProc_wait_right_ne_left s i)
    | right => rfl

/-- A single scheduled step from state `s` at current time `tNow`, chosen before
drawing any fresh random coin. Simultaneous timestamps (`tNow = timestamp`) are
permitted. For non-flip actions, choosing `law` selects the exact pure transition
permitted by `closedProb n U`; for `.flip`, `law` is uniquely `flipConfigPMF s i`. -/
structure TimedChoice {n : Nat} {U : Collection (sig n)}
    (s : Config U) (tNow : ℝ≥0) where
  action : Label (sig n)
  law : PMF (Config U)
  legal : (closedProb n U).transition s action law
  timestamp : ℝ≥0
  mono : tNow ≤ timestamp

/-- Resolve a scheduled `closedProb` transition at history `h` using tape `ω`.
A `.flip` by philosopher `i` reads its next unused coordinate `(i, h.flipCount i)`;
every non-flip transition is a point mass `PMF.pure t` and consumes no coin. -/
noncomputable def resolveChoice {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) (c : TimedChoice h.lastState h.lastTime)
    (ω : CoinTape n) : Config U :=
  match c.action with
  | ⟨i, .internal .flip⟩ =>
    updateProc h.lastState i ⟨.wait, ω (i, h.flipCount i)⟩
  | _ =>
    c.law.support_nonempty.choose

theorem resolveChoice_flip {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) (c : TimedChoice h.lastState h.lastTime)
    {i : Fin n} (hact : c.action = ⟨i, .internal .flip⟩)
    (ω : CoinTape n) :
    resolveChoice h c ω = updateProc h.lastState i ⟨.wait, ω (i, h.flipCount i)⟩ := by
  unfold resolveChoice
  rw [hact]

theorem resolveChoice_eq_of_not_flip {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) (c : TimedChoice h.lastState h.lastTime)
    (hnot : ∀ i : Fin n, c.action ≠ ⟨i, .internal .flip⟩)
    (ω₁ ω₂ : CoinTape n) :
    resolveChoice h c ω₁ = resolveChoice h c ω₂ := by
  unfold resolveChoice
  generalize hact : c.action = a
  rcases a with ⟨i, op⟩
  cases op with
  | internal lop =>
    cases lop
    exact absurd hact (hnot i)
  | port d b => rfl
  | access x acc => rfl
  | user u => rfl

theorem resolveChoice_mem_support {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) (c : TimedChoice h.lastState h.lastTime)
    (ω : CoinTape n) :
    resolveChoice h c ω ∈ c.law.support := by
  unfold resolveChoice
  generalize hact : c.action = a
  rcases a with ⟨i, op⟩
  cases op with
  | internal lop =>
    cases lop
    have htr : (closedProb n U).transition h.lastState ⟨i, .internal .flip⟩ c.law := by
      rw [← hact]
      exact c.legal
    rcases (closedProb_flip_unique U h.lastState i c.law).mp htr with ⟨_, hlaw⟩
    change updateProc h.lastState i ⟨.wait, ω (i, h.flipCount i)⟩ ∈ c.law.support
    rw [hlaw, mem_support_flipConfigPMF]
    cases ω (i, h.flipCount i) with
    | left => exact Or.inr rfl
    | right => exact Or.inl rfl
  | port d b => exact c.law.support_nonempty.choose_spec
  | access x acc => exact c.law.support_nonempty.choose_spec
  | user u => exact c.law.support_nonempty.choose_spec

theorem resolveChoice_step {n : Nat} {U : Collection (sig n)}
    (h : TimedHistory U) (c : TimedChoice h.lastState h.lastTime)
    (ω : CoinTape n) :
    (closed (machine n) U).step h.lastState c.action (resolveChoice h c ω) :=
  (closedProb_ordinary_step_iff U h.lastState c.action (resolveChoice h c ω)).mp
    ⟨c.law, c.legal, resolveChoice_mem_support h c ω⟩

/-- History-dependent timed scheduler for `closedProb n U` from a reachable state. Seeing only the
finite observed timed history `h`, it either stops (`none`) or selects the next
legal `closedProb` transition and monotone timestamp (`some c`) before any draw. -/
structure TimedScheduler {n : Nat} (U : Collection (sig n)) where
  start : Config U
  start_reachable : Reachable (machine n) U start
  choose : (h : TimedHistory U) → Option (TimedChoice h.lastState h.lastTime)

/-- One-step advancement of an observed timed history under `σ` and coin tape `ω`. -/
noncomputable def TimedScheduler.stepHist {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (h : TimedHistory U) (ω : CoinTape n) : TimedHistory U :=
  match σ.choose h with
  | none => h
  | some c => h.snoc c.action (resolveChoice h c ω) c.timestamp

/-- Observed timed history realized by scheduler `σ` on coin tape `ω` at boundary `k`. -/
noncomputable def TimedScheduler.hist {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) : Nat → TimedHistory U
  | 0 => .start σ.start
  | k + 1 => σ.stepHist (σ.hist ω k) ω

/-- Step event at index `k` realized by scheduler `σ` on coin tape `ω`. -/
noncomputable def TimedScheduler.stepEvent {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat) :
    Option (Label (sig n) × Config U) :=
  let h := σ.hist ω k
  (σ.choose h).map fun c => (c.action, resolveChoice h c ω)

theorem TimedScheduler.hist_eq_of_stop {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) {k j : Nat}
    (hstop : σ.choose (σ.hist ω k) = none) (hle : k ≤ j) :
    σ.hist ω j = σ.hist ω k := by
  induction hle with
  | refl => rfl
  | @step m _ ih =>
    change σ.stepHist (σ.hist ω m) ω = σ.hist ω k
    unfold TimedScheduler.stepHist
    rw [ih, hstop]

theorem TimedScheduler.hist_length_le {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat) :
    (σ.hist ω k).length ≤ k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih =>
    change (σ.stepHist (σ.hist ω k) ω).length ≤ k + 1
    unfold TimedScheduler.stepHist
    cases σ.choose (σ.hist ω k) with
    | none => exact Nat.le_succ_of_le ih
    | some c => exact Nat.succ_le_succ ih

theorem TimedScheduler.hist_length_eq_of_choose_some {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat)
    (h : (σ.choose (σ.hist ω k)).isSome) :
    (σ.hist ω k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hch : σ.choose (σ.hist ω k) with
    | none =>
      have hsame : σ.hist ω (k + 1) = σ.hist ω k :=
        σ.hist_eq_of_stop ω hch (Nat.le_succ k)
      rw [hsame, hch] at h
      simp at h
    | some c =>
      have hk : (σ.hist ω k).length = k := ih (by simp [hch])
      change (σ.stepHist (σ.hist ω k) ω).length = k + 1
      unfold TimedScheduler.stepHist
      rw [hch]
      simp [TimedHistory.length, hk]

theorem TimedScheduler.hist_eq_of_hist_succ_eq {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) {ω₁ ω₂ : CoinTape n} {k : Nat}
    (heq : σ.hist ω₁ (k + 1) = σ.hist ω₂ (k + 1)) :
    σ.hist ω₁ k = σ.hist ω₂ k := by
  cases h₂ : σ.choose (σ.hist ω₂ k) with
  | none =>
    have hstep₂ : σ.hist ω₂ (k + 1) = σ.hist ω₂ k :=
      σ.hist_eq_of_stop ω₂ h₂ (Nat.le_succ k)
    cases h₁ : σ.choose (σ.hist ω₁ k) with
    | none =>
      have hstep₁ : σ.hist ω₁ (k + 1) = σ.hist ω₁ k :=
        σ.hist_eq_of_stop ω₁ h₁ (Nat.le_succ k)
      rw [← hstep₁, ← hstep₂, heq]
    | some c₁ =>
      have hlen₁ : (σ.hist ω₁ (k + 1)).length = k + 1 := by
        have hk₁ := σ.hist_length_eq_of_choose_some ω₁ k (by simp [h₁])
        change (σ.stepHist (σ.hist ω₁ k) ω₁).length = k + 1
        unfold TimedScheduler.stepHist
        rw [h₁]
        simp [TimedHistory.length, hk₁]
      have hlen₂ : (σ.hist ω₂ (k + 1)).length ≤ k := by
        rw [hstep₂]
        exact σ.hist_length_le ω₂ k
      rw [heq] at hlen₁
      omega
  | some c₂ =>
    have hstep₂ : σ.hist ω₂ (k + 1) =
        (σ.hist ω₂ k).snoc c₂.action (resolveChoice (σ.hist ω₂ k) c₂ ω₂) c₂.timestamp := by
      change σ.stepHist (σ.hist ω₂ k) ω₂ = _
      unfold TimedScheduler.stepHist
      rw [h₂]
    cases h₁ : σ.choose (σ.hist ω₁ k) with
    | none =>
      have hstep₁ : σ.hist ω₁ (k + 1) = σ.hist ω₁ k :=
        σ.hist_eq_of_stop ω₁ h₁ (Nat.le_succ k)
      have hlen₂ : (σ.hist ω₂ (k + 1)).length = k + 1 := by
        have hk₂ := σ.hist_length_eq_of_choose_some ω₂ k (by simp [h₂])
        rw [hstep₂]
        simp [TimedHistory.length, hk₂]
      have hlen₁ : (σ.hist ω₁ (k + 1)).length ≤ k := by
        rw [hstep₁]
        exact σ.hist_length_le ω₁ k
      rw [← heq] at hlen₂
      omega
    | some c₁ =>
      have hstep₁ : σ.hist ω₁ (k + 1) =
          (σ.hist ω₁ k).snoc c₁.action (resolveChoice (σ.hist ω₁ k) c₁ ω₁) c₁.timestamp := by
        change σ.stepHist (σ.hist ω₁ k) ω₁ = _
        unfold TimedScheduler.stepHist
        rw [h₁]
      rw [hstep₁, hstep₂] at heq
      injection heq

theorem TimedScheduler.hist_eq_of_hist_eq_of_le {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) {ω₁ ω₂ : CoinTape n} {u m : Nat}
    (hum : u ≤ m) (heq : σ.hist ω₁ m = σ.hist ω₂ m) :
    σ.hist ω₁ u = σ.hist ω₂ u := by
  revert heq
  induction hum with
  | refl => exact id
  | @step j _ ih =>
    intro heq
    exact ih (σ.hist_eq_of_hist_succ_eq heq)

/-- Realized execution path of `σ` on coin tape `ω`. -/
noncomputable def TimedScheduler.path {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) :
    Path (Config U) (Label (sig n)) where
  start := σ.start
  events := ⟨σ.stepEvent ω, by
    intro i j hlt hj
    cases hi : σ.choose (σ.hist ω i) with
    | some c =>
      simp [TimedScheduler.stepEvent, hi]
    | none =>
      have hfreeze : σ.hist ω j = σ.hist ω i := σ.hist_eq_of_stop ω hi hlt.le
      change ((σ.choose (σ.hist ω j)).map _).isSome = true at hj
      rw [hfreeze, hi] at hj
      contradiction⟩

/-- Realized clock timestamp function of `σ` on coin tape `ω`: `time 0 = 0`, and
event `k` has timestamp `time (k + 1)`. -/
noncomputable def TimedScheduler.time {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat) : ℝ≥0 :=
  (σ.hist ω k).lastTime

theorem TimedScheduler.stateAt_path {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat) :
    (σ.path ω).stateAt k = (σ.hist ω k).lastState := by
  induction k with
  | zero =>
    simp [Path.stateAt, TimedScheduler.path, TimedScheduler.hist, TimedHistory.lastState]
  | succ k ih =>
    cases hch : σ.choose (σ.hist ω k) with
    | none =>
      have he : (σ.path ω).events.get? k = none := by
        change σ.stepEvent ω k = _
        simp [TimedScheduler.stepEvent, hch]
      rw [stateAt_succ_of_none he, ih]
      change _ = (σ.stepHist (σ.hist ω k) ω).lastState
      simp [TimedScheduler.stepHist, hch]
    | some c =>
      have he : (σ.path ω).events.get? k =
          some (c.action, resolveChoice (σ.hist ω k) c ω) := by
        change σ.stepEvent ω k = _
        simp [TimedScheduler.stepEvent, hch]
      rw [Path.poststate he]
      change _ = (σ.stepHist (σ.hist ω k) ω).lastState
      simp [TimedScheduler.stepHist, hch, TimedHistory.lastState]

theorem TimedScheduler.step_at {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat)
    {a : Label (sig n)} {t : Config U}
    (he : (σ.path ω).events.get? k = some (a, t)) :
    (closed (machine n) U).step ((σ.path ω).stateAt k) a t := by
  change σ.stepEvent ω k = some (a, t) at he
  unfold TimedScheduler.stepEvent at he
  cases hch : σ.choose (σ.hist ω k) with
  | none =>
    simp [hch] at he
  | some c =>
    simp only [hch, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    rw [σ.stateAt_path ω k]
    exact resolveChoice_step (σ.hist ω k) c ω

theorem TimedScheduler.path_legal {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) :
    (σ.path ω).Legal (closed (machine n) U) := by
  unfold Path.Legal
  intro k
  cases hget : (σ.path ω).events.get? k with
  | none => simp
  | some p =>
    rcases p with ⟨a, t⟩
    have hstep := σ.step_at ω k hget
    simp [hstep]

theorem TimedScheduler.time_mono {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) :
    Monotone (σ.time ω) := by
  refine monotone_nat_of_le_succ fun k => ?_
  change (σ.hist ω k).lastTime ≤ (σ.stepHist (σ.hist ω k) ω).lastTime
  unfold TimedScheduler.stepHist
  cases hch : σ.choose (σ.hist ω k) with
  | none => exact le_refl _
  | some c => exact c.mono

theorem TimedScheduler.timedExec {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (ω : CoinTape n) :
    TimedExec P (σ.path ω) (σ.time ω) ℓ :=
  ⟨σ.path_legal ω, htiming ω, σ.time_mono ω⟩

/-- A scheduler may begin at any already reachable configuration. Its
observation at boundary zero is that configuration with no consumed coins. -/
theorem TimedScheduler.fullInvariant_at {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (hn : 3 ≤ n) (ω : CoinTape n) (k : Nat) :
    FullInvariant U ((σ.path ω).stateAt k) := by
  have atZero : FullInvariant U ((σ.path ω).stateAt 0) := by
    rw [σ.stateAt_path]
    exact fullInvariant_of_reachable hn σ.start_reachable
  exact fullInvariant_ge (by omega) (σ.path_legal ω) (Nat.zero_le k) atZero

/-- Admissible history-dependent timed scheduler against `closedProb n U`:
constrained solely by the uniform pathwise timing hypotheses from Lynch §11.4
(active-process step deadlines `ℓ`, critical-region return bound `c`, and
admissible monotone/divergent clocks on every realized execution). -/
structure AdmissibleTimedScheduler {n : Nat} {U : Collection (sig n)}
    (P : TaskPartition (closed (machine n) U)) (ℓ c : Duration)
    extends TimedScheduler U where
  timing : ∀ ω : CoinTape n, ProcessTiming P (toTimedScheduler.path ω) (toTimedScheduler.time ω) ℓ
  returns : ∀ ω : CoinTape n, TimedReturns (toTimedScheduler.path ω) (toTimedScheduler.time ω) c

theorem AdmissibleTimedScheduler.timedExec {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ c : Duration}
    (σ : AdmissibleTimedScheduler P ℓ c) (ω : CoinTape n) :
    TimedExec P (σ.toTimedScheduler.path ω) (σ.toTimedScheduler.time ω) ℓ :=
  σ.toTimedScheduler.timedExec σ.timing ω

/-- Exact equivalence between legal supported executions of `(closedProb n U).ordinary`
and legal executions of `closed (machine n) U`. -/
theorem closedProb_ordinary_legal_iff {n : Nat} (U : Collection (sig n))
    (r : Path (Config U) (Label (sig n))) :
    r.Legal (closedProb n U).ordinary ↔ r.Legal (closed (machine n) U) := by
  unfold Path.Legal
  constructor
  · intro h k
    specialize h k
    cases hget : r.events.get? k with
    | none => simp
    | some p =>
      rcases p with ⟨a, t⟩
      have hstep : (closedProb n U).ordinary.step (r.stateAt k) a t := by
        simpa [hget] using h
      have hstep' := (closedProb_ordinary_step_iff U (r.stateAt k) a t).mp hstep
      simp [hstep']
  · intro h k
    specialize h k
    cases hget : r.events.get? k with
    | none => simp
    | some p =>
      rcases p with ⟨a, t⟩
      have hstep : (closed (machine n) U).step (r.stateAt k) a t := by
        simpa [hget] using h
      have hstep' := (closedProb_ordinary_step_iff U (r.stateAt k) a t).mpr hstep
      simp [hstep']

end TimedSchedulerResolution

section PrefixFibers

/-- Prefix fiber: the set of coin tapes realizing observed timed history `h`
at boundary `k`. -/
def prefixFiber {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h : TimedHistory U) : Set (CoinTape n) :=
  {ω : CoinTape n | σ.hist ω k = h}

/-- Set of observed timed histories reachable at boundary `k`. -/
noncomputable def reachableHists {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) : Set (TimedHistory U) :=
  Set.range fun ω => σ.hist ω k

/-- Every reached prefix fiber is the exact finite-bit cylinder fixing the coins
consumed along that observed timed history. -/
theorem prefixFiber_eq_coinCylinder {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (ω₀ : CoinTape n) :
    prefixFiber σ k (σ.hist ω₀ k) = coinCylinder (consumedCoins (σ.hist ω₀ k)) ω₀ := by
  induction k with
  | zero =>
    ext ω
    simp [prefixFiber, TimedScheduler.hist, consumedCoins_start, coinCylinder_empty]
  | succ k ih =>
    have ih_iff : ∀ ω' : CoinTape n, σ.hist ω' k = σ.hist ω₀ k ↔
        ω' ∈ coinCylinder (consumedCoins (σ.hist ω₀ k)) ω₀ :=
      fun ω' => Set.ext_iff.mp ih ω'
    ext ω
    simp only [prefixFiber, Set.mem_ofPred_eq]
    cases hch : σ.choose (σ.hist ω₀ k) with
    | none =>
      have hsame : σ.hist ω₀ (k + 1) = σ.hist ω₀ k :=
        σ.hist_eq_of_stop ω₀ hch (Nat.le_succ k)
      rw [hsame]
      constructor
      · intro heq
        have hk : σ.hist ω k = σ.hist ω₀ k :=
          σ.hist_eq_of_hist_succ_eq (heq.trans hsame.symm)
        exact (ih_iff ω).mp hk
      · intro hmem
        have hk : σ.hist ω k = σ.hist ω₀ k := (ih_iff ω).mpr hmem
        have hstop : σ.choose (σ.hist ω k) = none := by
          rw [hk]
          exact hch
        exact (σ.hist_eq_of_stop ω hstop (Nat.le_succ k)).trans hk
    | some c =>
      have hnext₀ : σ.hist ω₀ (k + 1) =
          (σ.hist ω₀ k).snoc c.action (resolveChoice (σ.hist ω₀ k) c ω₀) c.timestamp := by
        change σ.stepHist (σ.hist ω₀ k) ω₀ = _
        unfold TimedScheduler.stepHist
        rw [hch]
      by_cases hflip : ∃ i : Fin n, c.action = ⟨i, .internal .flip⟩
      · rcases hflip with ⟨i, hact⟩
        have hcoins : consumedCoins (σ.hist ω₀ (k + 1)) =
            insert (i, (σ.hist ω₀ k).flipCount i) (consumedCoins (σ.hist ω₀ k)) := by
          rw [hnext₀, hact, consumedCoins_snoc_flip]
        rw [hcoins, coinCylinder_insert, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro heq
          have hk : σ.hist ω k = σ.hist ω₀ k := σ.hist_eq_of_hist_succ_eq heq
          refine ⟨(ih_iff ω).mp hk, ?_⟩
          have hnext : σ.hist ω (k + 1) =
              (σ.hist ω₀ k).snoc c.action (resolveChoice (σ.hist ω₀ k) c ω) c.timestamp := by
            change σ.stepHist (σ.hist ω k) ω = _
            rw [hk]
            unfold TimedScheduler.stepHist
            rw [hch]
          rw [hnext, hnext₀] at heq
          injection heq with _ _ hres _
          rw [resolveChoice_flip _ c hact ω, resolveChoice_flip _ c hact ω₀] at hres
          exact updateProc_wait_inj _ i hres
        · rintro ⟨hmem, hbit⟩
          have hk : σ.hist ω k = σ.hist ω₀ k := (ih_iff ω).mpr hmem
          change σ.stepHist (σ.hist ω k) ω = _
          rw [hk, hnext₀]
          unfold TimedScheduler.stepHist
          rw [hch]
          dsimp only
          congr 1
          rw [resolveChoice_flip _ c hact ω, resolveChoice_flip _ c hact ω₀, hbit]
      · have hnot : ∀ i : Fin n, c.action ≠ ⟨i, .internal .flip⟩ :=
          fun i hi => hflip ⟨i, hi⟩
        have hcoins : consumedCoins (σ.hist ω₀ (k + 1)) = consumedCoins (σ.hist ω₀ k) := by
          rw [hnext₀]
          exact consumedCoins_snoc_of_not_flip _ _ _ _ hnot
        rw [hcoins]
        constructor
        · intro heq
          exact (ih_iff ω).mp (σ.hist_eq_of_hist_succ_eq heq)
        · intro hmem
          have hk : σ.hist ω k = σ.hist ω₀ k := (ih_iff ω).mpr hmem
          change σ.stepHist (σ.hist ω k) ω = _
          rw [hk, hnext₀]
          unfold TimedScheduler.stepHist
          rw [hch]
          dsimp only
          congr 1
          exact resolveChoice_eq_of_not_flip _ c hnot ω ω₀

theorem coinMeasure_prefixFiber {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (ω₀ : CoinTape n) :
    coinMeasure n (prefixFiber σ k (σ.hist ω₀ k)) =
      ((2 : ENNReal)⁻¹) ^ (consumedCoins (σ.hist ω₀ k)).card := by
  rw [prefixFiber_eq_coinCylinder, coinMeasure_coinCylinder]

theorem coinMeasure_prefixFiber_pos {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (ω₀ : CoinTape n) :
    0 < coinMeasure n (prefixFiber σ k (σ.hist ω₀ k)) := by
  rw [coinMeasure_prefixFiber]
  exact pos_iff_ne_zero.mpr
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ofNat_ne_top_ennreal 2)))

theorem measurableSet_prefixFiber {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h : TimedHistory U) :
    MeasurableSet (prefixFiber σ k h) := by
  by_cases hreach : ∃ ω₀ : CoinTape n, σ.hist ω₀ k = h
  · rcases hreach with ⟨ω₀, rfl⟩
    rw [prefixFiber_eq_coinCylinder]
    exact measurableSet_coinCylinder _ _
  · have hempty : prefixFiber σ k h = ∅ := by
      ext ω
      simp only [prefixFiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hEq
      exact hreach ⟨ω, hEq⟩
    rw [hempty]
    exact MeasurableSet.empty

/-- At most two immediate successor observed timed histories from `h`. -/
noncomputable def stepTargets {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (h : TimedHistory U) : Set (TimedHistory U) :=
  match σ.choose h with
  | none => {h}
  | some c =>
    match c.action with
    | ⟨i, .internal .flip⟩ =>
      {h.snoc c.action (updateProc h.lastState i ⟨.wait, .left⟩) c.timestamp,
       h.snoc c.action (updateProc h.lastState i ⟨.wait, .right⟩) c.timestamp}
    | _ =>
      {h.snoc c.action c.law.support_nonempty.choose c.timestamp}

theorem stepTargets_finite {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (h : TimedHistory U) :
    (stepTargets σ h).Finite := by
  unfold stepTargets
  cases hch : σ.choose h with
  | none => exact Set.finite_singleton h
  | some c =>
    dsimp only
    generalize hact : c.action = a
    rcases a with ⟨i, op⟩
    cases op with
    | internal lop =>
      cases lop
      exact (Set.finite_singleton _).insert _
    | port d b => exact Set.finite_singleton _
    | access x acc => exact Set.finite_singleton _
    | user u => exact Set.finite_singleton _

theorem stepHist_mem_stepTargets {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (h : TimedHistory U) (ω : CoinTape n) :
    σ.stepHist h ω ∈ stepTargets σ h := by
  unfold TimedScheduler.stepHist stepTargets
  cases hch : σ.choose h with
  | none => exact Set.mem_singleton h
  | some c =>
    dsimp only
    unfold resolveChoice
    generalize hact : c.action = a
    rcases a with ⟨i, op⟩
    cases op with
    | internal lop =>
      cases lop
      cases hb : ω (i, h.flipCount i) with
      | left => exact Or.inl (by dsimp only; rw [hb])
      | right => exact Or.inr (by dsimp only; rw [hb]; exact Set.mem_singleton _)
    | port d b => exact Set.mem_singleton _
    | access x acc => exact Set.mem_singleton _
    | user u => exact Set.mem_singleton _

/-- Even with real-valued timestamps, binary branching gives only finitely many
reachable observed timed histories at every fixed depth `k`. -/
theorem reachableHists_finite {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) :
    (reachableHists σ k).Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton (.start σ.start)).subset ?_
    rintro h ⟨ω, rfl⟩
    exact Set.mem_singleton _
  | succ k ih =>
    refine (ih.biUnion fun h _ => stepTargets_finite σ h).subset ?_
    rintro h ⟨ω, rfl⟩
    exact Set.mem_biUnion ⟨ω, rfl⟩ (stepHist_mem_stepTargets σ (σ.hist ω k) ω)

theorem measurableSet_hist_pred {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (P : TimedHistory U → Prop) :
    MeasurableSet {ω : CoinTape n | P (σ.hist ω k)} := by
  have hEq : {ω : CoinTape n | P (σ.hist ω k)} =
      ⋃ h ∈ {h ∈ reachableHists σ k | P h}, prefixFiber σ k h := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, prefixFiber]
    constructor
    · intro hP
      exact ⟨σ.hist ω k, ⟨⟨ω, rfl⟩, hP⟩, rfl⟩
    · rintro ⟨h, ⟨_, hP⟩, rfl⟩
      exact hP
  rw [hEq]
  have hfin : {h ∈ reachableHists σ k | P h}.Finite :=
    (reachableHists_finite σ k).subset fun _ h => h.1
  exact MeasurableSet.biUnion hfin.countable fun h _ => measurableSet_prefixFiber σ k h

theorem measurableSet_stateAt_pred {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (Q : Config U → Prop) :
    MeasurableSet {ω : CoinTape n | Q ((σ.path ω).stateAt k)} := by
  have hEq : {ω : CoinTape n | Q ((σ.path ω).stateAt k)} =
      {ω : CoinTape n | Q (σ.hist ω k).lastState} := by
    ext ω
    simp only [Set.mem_ofPred_eq, σ.stateAt_path ω k]
  rw [hEq]
  exact measurableSet_hist_pred σ k fun h => Q h.lastState

theorem measurableSet_hitsWithin {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (B : ℝ≥0) (Q : Config U → Prop) :
    MeasurableSet {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k B Q} := by
  have hEq : {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k B Q} =
      ⋃ d : Nat, ⋃ h₁ ∈ reachableHists σ k,
        (prefixFiber σ k h₁ ∩
          {ω : CoinTape n | Q (σ.hist ω (k + d)).lastState ∧
            (σ.hist ω (k + d)).lastTime ≤ h₁.lastTime + B}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, HitsWithin, Set.mem_iUnion, exists_prop,
      Set.mem_inter_iff, prefixFiber]
    constructor
    · rintro ⟨m, hkm, hQ, htime⟩
      refine ⟨m - k, σ.hist ω k, ⟨ω, rfl⟩, rfl, ?_, ?_⟩
      · rw [Nat.add_sub_of_le hkm, ← σ.stateAt_path ω m]
        exact hQ
      · rw [Nat.add_sub_of_le hkm]
        exact htime
    · rintro ⟨d, h₁, _, hfib, hQ, htime⟩
      refine ⟨k + d, Nat.le_add_right k d, ?_, ?_⟩
      · rwa [σ.stateAt_path ω (k + d)]
      · simpa [TimedScheduler.time, hfib] using htime
  rw [hEq]
  refine MeasurableSet.iUnion fun d => ?_
  exact MeasurableSet.biUnion (reachableHists_finite σ k).countable fun h₁ _ =>
    (measurableSet_prefixFiber σ k h₁).inter
      (measurableSet_hist_pred σ (k + d) fun h₂ =>
        Q h₂.lastState ∧ h₂.lastTime ≤ h₁.lastTime + B)

theorem TimedScheduler.flipCount_eq_of_no_flip {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) {i : Fin n} {k m : Nat}
    (hkm : k ≤ m)
    (hno : ∀ l, k ≤ l → l < m → ¬ FlipEventAt (σ.path ω) l i) :
    (σ.hist ω m).flipCount i = (σ.hist ω k).flipCount i := by
  induction hkm with
  | refl => rfl
  | @step j hkj ih =>
    have hj_no : ¬ FlipEventAt (σ.path ω) j i := hno j hkj (Nat.lt_succ_self j)
    have hprev : (σ.hist ω j).flipCount i = (σ.hist ω k).flipCount i :=
      ih fun l hkl hlj => hno l hkl (Nat.lt_succ_of_lt hlj)
    rw [← hprev]
    change (σ.stepHist (σ.hist ω j) ω).flipCount i = (σ.hist ω j).flipCount i
    unfold TimedScheduler.stepHist
    cases hch : σ.choose (σ.hist ω j) with
    | none => rfl
    | some c =>
      simp only [TimedHistory.flipCount]
      generalize hact : c.action = a
      rcases a with ⟨p, op⟩
      cases op with
      | internal lop =>
        cases lop
        by_cases hpi : p = i
        · subst hpi
          exfalso
          apply hj_no
          refine ⟨resolveChoice (σ.hist ω j) c ω, ?_⟩
          change σ.stepEvent ω j = _
          simp [TimedScheduler.stepEvent, hch, hact]
        · simp [hpi]
      | port d b => rfl
      | access x acc => rfl
      | user u => rfl

/-- If the tape's next unused coordinate for philosopher `i` at boundary `k` has
value `d`, then `NextFlipIs (σ.path ω) k i d` holds (including vacuously if `i`
never flips at or after `k`). -/
theorem TimedScheduler.nextFlipIs_of_tape {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat) (i : Fin n) (d : ForkSide)
    (hbit : ω (i, (σ.hist ω k).flipCount i) = d) :
    NextFlipIs (σ.path ω) k i d := by
  intro j hfirst
  rcases hfirst with ⟨hkj, ⟨t, ht⟩, hno⟩
  have hfc : (σ.hist ω j).flipCount i = (σ.hist ω k).flipCount i :=
    σ.flipCount_eq_of_no_flip ω hkj hno
  change σ.stepEvent ω j = some (⟨i, .internal .flip⟩, t) at ht
  unfold TimedScheduler.stepEvent at ht
  cases hch : σ.choose (σ.hist ω j) with
  | none =>
    simp [hch] at ht
  | some c =>
    simp only [hch, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
    rcases ht with ⟨hact, hres⟩
    refine ⟨t, ?_, ?_⟩
    · change σ.stepEvent ω j = some (⟨i, .internal .flip⟩, t)
      simp [TimedScheduler.stepEvent, hch, hact, hres]
    · rw [← hres, resolveChoice_flip (σ.hist ω j) c hact ω, hfc, hbit]
      simp [updateProc]

theorem TimedScheduler.honorsFlipPair_of_tape {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (ω : CoinTape n) (k : Nat) (pair : FlipPair n)
    (h1 : ω (pair.p₁, (σ.hist ω k).flipCount pair.p₁) = pair.d₁)
    (h2 : ω (pair.p₂, (σ.hist ω k).flipCount pair.p₂) = pair.d₂) :
    HonorsFlipPair (σ.path ω) k pair :=
  ⟨σ.nextFlipIs_of_tape ω k pair.p₁ pair.d₁ h1,
   σ.nextFlipIs_of_tape ω k pair.p₂ pair.d₂ h2⟩

/-- Exact `1/4` fresh-coin conditional lower bound on any reached prefix fiber
for a `FlipPair` of two distinct philosophers. -/
theorem coinMeasure_prefixFiber_inter_honorsFlipPair {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h : TimedHistory U)
    (hreach : h ∈ reachableHists σ k) (pair : FlipPair n) :
    (4 : ENNReal)⁻¹ * coinMeasure n (prefixFiber σ k h) ≤
      coinMeasure n (prefixFiber σ k h ∩ {ω : CoinTape n | HonorsFlipPair (σ.path ω) k pair}) := by
  rcases hreach with ⟨ω₀, rfl⟩
  let c₁ : CoinIdx n := (pair.p₁, (σ.hist ω₀ k).flipCount pair.p₁)
  let c₂ : CoinIdx n := (pair.p₂, (σ.hist ω₀ k).flipCount pair.p₂)
  have hc₁ : c₁ ∉ consumedCoins (σ.hist ω₀ k) := by
    simp [c₁, mem_consumedCoins]
  have hc₂ : c₂ ∉ consumedCoins (σ.hist ω₀ k) := by
    simp [c₂, mem_consumedCoins]
  have hne : c₁ ≠ c₂ := fun heq => pair.distinct (congrArg Prod.fst heq)
  rw [prefixFiber_eq_coinCylinder]
  rw [← coinMeasure_coinCylinder_inter_pair (consumedCoins (σ.hist ω₀ k)) ω₀ hc₁ hc₂ hne
    pair.d₁ pair.d₂]
  apply measure_mono
  rintro ω ⟨hω, h1, h2⟩
  have hhist : σ.hist ω k = σ.hist ω₀ k := by
    have hmem : ω ∈ prefixFiber σ k (σ.hist ω₀ k) := by
      rw [prefixFiber_eq_coinCylinder]
      exact hω
    exact hmem
  refine ⟨hω, σ.honorsFlipPair_of_tape ω k pair ?_ ?_⟩
  · simpa [c₁, hhist] using h1
  · simpa [c₂, hhist] using h2

/-- Any event `E` implied on a reached prefix fiber by `HonorsFlipPair` has
relative probability at least `1/4` on that prefix fiber. -/
theorem coinMeasure_prefixFiber_inter_of_honorsFlipPair {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h : TimedHistory U)
    (hreach : h ∈ reachableHists σ k) (pair : FlipPair n) (E : Set (CoinTape n))
    (himp : ∀ ω ∈ prefixFiber σ k h, HonorsFlipPair (σ.path ω) k pair → ω ∈ E) :
    (4 : ENNReal)⁻¹ * coinMeasure n (prefixFiber σ k h) ≤
      coinMeasure n (prefixFiber σ k h ∩ E) := by
  refine le_trans (coinMeasure_prefixFiber_inter_honorsFlipPair σ k h hreach pair) ?_
  exact measure_mono fun ω ⟨hω, hhon⟩ => ⟨hω, himp ω hω hhon⟩

end PrefixFibers

section Lemma11_7

theorem firstFrom_unique {p : Nat → Prop} {s j₁ j₂ : Nat}
    (h₁ : FirstFrom p s j₁) (h₂ : FirstFrom p s j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact absurd h₁.2.1 (h₂.2.2 j₁ h₁.1 hlt)
  · exact heq
  · exact absurd h₂.2.1 (h₁.2.2 j₂ h₂.1 hgt)

theorem exists_firstFrom {p : Nat → Prop} {s m : Nat}
    (hsm : s ≤ m) (hm : p m) : ∃ j, FirstFrom p s j ∧ j ≤ m := by
  classical
  have hex : ∃ u, s ≤ u ∧ p u := ⟨m, hsm, hm⟩
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩,
    Nat.find_min' hex ⟨hsm, hm⟩⟩
  intro k hsk hklt hpk
  exact Nat.find_min hex hklt ⟨hsk, hpk⟩

/-- First-hit observed prefixes `(m, h)` extending `(k, h₀)` where `Q₁` first
holds at boundary `m ≥ k` within time `B₁`. -/
def firstHitPrefixes {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h₀ : TimedHistory U)
    (B₁ : ℝ≥0) (Q₁ : Config U → Prop) : Set (Nat × TimedHistory U) :=
  {p | ∃ ω : CoinTape n, ω ∈ prefixFiber σ k h₀ ∧
        FirstFrom (fun u => Q₁ ((σ.path ω).stateAt u)) k p.1 ∧
        σ.time ω p.1 ≤ σ.time ω k + B₁ ∧
        σ.hist ω p.1 = p.2}

theorem firstHitPrefixes_countable {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h₀ : TimedHistory U)
    (B₁ : ℝ≥0) (Q₁ : Config U → Prop) :
    (firstHitPrefixes σ k h₀ B₁ Q₁).Countable := by
  have hsub : firstHitPrefixes σ k h₀ B₁ Q₁ ⊆
      ⋃ m : Nat, ({m} : Set Nat) ×ˢ reachableHists σ m := by
    rintro ⟨m, h⟩ ⟨ω, _, _, _, hhist⟩
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_singleton m, ⟨ω, hhist⟩⟩
  refine (Set.countable_iUnion fun m => ?_).mono hsub
  exact (Set.countable_singleton m).prod (reachableHists_finite σ m).countable

/-- Every tape in the fiber of a first-hit prefix `(m, h)` agrees with the
witness up to `m`, and therefore shares the starting prefix `(k, h₀)`, the
first-hit property at `m`, and the elapsed-time bound `B₁`. -/
theorem firstHitPrefixes_mem_spec {n : Nat} {U : Collection (sig n)}
    {σ : TimedScheduler U} {k : Nat} {h₀ : TimedHistory U}
    {B₁ : ℝ≥0} {Q₁ : Config U → Prop} {p : Nat × TimedHistory U}
    (hp : p ∈ firstHitPrefixes σ k h₀ B₁ Q₁) :
    p.2 ∈ reachableHists σ p.1 ∧ k ≤ p.1 ∧ Q₁ p.2.lastState ∧
      ∀ ω ∈ prefixFiber σ p.1 p.2,
        ω ∈ prefixFiber σ k h₀ ∧
        FirstFrom (fun u => Q₁ ((σ.path ω).stateAt u)) k p.1 ∧
        σ.time ω p.1 ≤ σ.time ω k + B₁ := by
  rcases hp with ⟨ω₁, hfib₁, hfirst₁, htime₁, hhist₁⟩
  refine ⟨⟨ω₁, hhist₁⟩, hfirst₁.1, ?_, ?_⟩
  · rw [← hhist₁, ← σ.stateAt_path ω₁ p.1]
    exact hfirst₁.2.1
  · intro ω hω
    have hEqm : σ.hist ω p.1 = σ.hist ω₁ p.1 := hω.trans hhist₁.symm
    have hEq_le : ∀ u, u ≤ p.1 → σ.hist ω u = σ.hist ω₁ u :=
      fun u hu => σ.hist_eq_of_hist_eq_of_le hu hEqm
    have hEqk : σ.hist ω k = h₀ := (hEq_le k hfirst₁.1).trans hfib₁
    refine ⟨hEqk, ⟨hfirst₁.1, ?_, ?_⟩, ?_⟩
    · change Q₁ ((σ.path ω).stateAt p.1)
      rw [σ.stateAt_path ω p.1, hEqm, ← σ.stateAt_path ω₁ p.1]
      exact hfirst₁.2.1
    · intro u hku hum
      change ¬ Q₁ ((σ.path ω).stateAt u)
      rw [σ.stateAt_path ω u, hEq_le u hum.le, ← σ.stateAt_path ω₁ u]
      exact hfirst₁.2.2 u hku hum
    · simpa [TimedScheduler.time, hEqm, hEq_le k hfirst₁.1] using htime₁

theorem firstHitPrefixes_pairwiseDisjoint {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h₀ : TimedHistory U)
    (B₁ : ℝ≥0) (Q₁ : Config U → Prop) :
    (firstHitPrefixes σ k h₀ B₁ Q₁).PairwiseDisjoint
      fun p => prefixFiber σ p.1 p.2 := by
  intro p₁ hp₁ p₂ hp₂ hne
  refine Set.disjoint_left.mpr fun ω hω₁ hω₂ => hne ?_
  have hf₁ := (firstHitPrefixes_mem_spec hp₁).2.2.2 ω hω₁
  have hf₂ := (firstHitPrefixes_mem_spec hp₂).2.2.2 ω hω₂
  have hm : p₁.1 = p₂.1 := firstFrom_unique hf₁.2.1 hf₂.2.1
  rcases p₁ with ⟨m₁, h₁⟩
  rcases p₂ with ⟨m₂, h₂⟩
  dsimp only at hm hω₁ hω₂
  subst hm
  have hh : h₁ = h₂ := hω₁.symm.trans hω₂
  subst hh
  rfl

theorem prefixFiber_inter_hitsWithin_eq_biUnion {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h₀ : TimedHistory U)
    (B₁ : ℝ≥0) (Q₁ : Config U → Prop) :
    prefixFiber σ k h₀ ∩ {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k B₁ Q₁} =
      ⋃ p ∈ firstHitPrefixes σ k h₀ B₁ Q₁, prefixFiber σ p.1 p.2 := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hfib, ⟨m, hkm, hQ, htime⟩⟩
    obtain ⟨m₁, hfirst, hm₁m⟩ := exists_firstFrom (p := fun u => Q₁ ((σ.path ω).stateAt u)) hkm hQ
    have htime₁ : σ.time ω m₁ ≤ σ.time ω k + B₁ :=
      le_trans (σ.time_mono ω hm₁m) htime
    exact ⟨(m₁, σ.hist ω m₁), ⟨ω, hfib, hfirst, htime₁, rfl⟩, rfl⟩
  · rintro ⟨p, hp, hω⟩
    have hspec := (firstHitPrefixes_mem_spec hp).2.2.2 ω hω
    exact ⟨hspec.1, ⟨p.1, hspec.2.1.1, hspec.2.1.2.1, hspec.2.2⟩⟩

/-- **Lemma 11.7 (Timed Conditional Composition on First-Hit Prefix Partitions).**
Lower-bounds the two-stage timed hit event on prefix fiber `(k, h₀)` by
partitioning the entire first-stage hit event into disjoint actual first-hit
observed prefixes `(m, h)` and applying the second-stage conditional estimate
on each `(m, h)` alone (without retaining any earlier favorable-coin event). -/
theorem lemma_11_7_composition {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) (h₀ : TimedHistory U)
    (B₁ B₂ : ℝ≥0) (Q₁ Q₂ : Config U → Prop) (p₁ p₂ : ENNReal)
    (hstage₁ : p₁ * coinMeasure n (prefixFiber σ k h₀) ≤
      coinMeasure n (prefixFiber σ k h₀ ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k B₁ Q₁}))
    (hstage₂ : ∀ m h, h ∈ reachableHists σ m → Q₁ h.lastState →
      p₂ * coinMeasure n (prefixFiber σ m h) ≤
        coinMeasure n (prefixFiber σ m h ∩
          {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) m B₂ Q₂})) :
    (p₁ * p₂) * coinMeasure n (prefixFiber σ k h₀) ≤
      coinMeasure n (prefixFiber σ k h₀ ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (B₁ + B₂) Q₂}) := by
  let S₁ := firstHitPrefixes σ k h₀ B₁ Q₁
  let G : Nat × TimedHistory U → Set (CoinTape n) := fun p =>
    prefixFiber σ p.1 p.2 ∩ {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) p.1 B₂ Q₂}
  have hS₁_count : S₁.Countable := firstHitPrefixes_countable σ k h₀ B₁ Q₁
  have hS₁_disj : S₁.PairwiseDisjoint (fun p => prefixFiber σ p.1 p.2) :=
    firstHitPrefixes_pairwiseDisjoint σ k h₀ B₁ Q₁
  have hG_disj : S₁.PairwiseDisjoint G := by
    intro p₁ hp₁ p₂ hp₂ hne
    exact (hS₁_disj hp₁ hp₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hG_meas : ∀ p ∈ S₁, MeasurableSet (G p) := fun p _ =>
    (measurableSet_prefixFiber σ p.1 p.2).inter (measurableSet_hitsWithin σ p.1 B₂ Q₂)
  have hG_sub : (⋃ p ∈ S₁, G p) ⊆
      prefixFiber σ k h₀ ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (B₁ + B₂) Q₂} := by
    intro ω hω
    simp only [Set.mem_iUnion, exists_prop, G, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨p, hp, hfibp, ⟨m₂, hpm₂, hQ₂, htime₂⟩⟩
    have hspec := (firstHitPrefixes_mem_spec hp).2.2.2 ω hfibp
    refine ⟨hspec.1, m₂, le_trans hspec.2.1.1 hpm₂, hQ₂, ?_⟩
    calc
      σ.time ω m₂ ≤ σ.time ω p.1 + B₂ := htime₂
      _ ≤ (σ.time ω k + B₁) + B₂ := add_le_add_left hspec.2.2 B₂
      _ = σ.time ω k + (B₁ + B₂) := add_assoc _ _ _
  calc
    (p₁ * p₂) * coinMeasure n (prefixFiber σ k h₀)
      = p₂ * (p₁ * coinMeasure n (prefixFiber σ k h₀)) := by
          rw [mul_comm p₁ p₂, mul_assoc]
    _ ≤ p₂ * coinMeasure n (prefixFiber σ k h₀ ∩
          {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k B₁ Q₁}) :=
          mul_le_mul' (le_refl p₂) hstage₁
    _ = p₂ * coinMeasure n (⋃ p ∈ S₁, prefixFiber σ p.1 p.2) := by
          rw [prefixFiber_inter_hitsWithin_eq_biUnion]
    _ = p₂ * ∑' p : S₁, coinMeasure n (prefixFiber σ p.1.1 p.1.2) := by
          rw [measure_biUnion hS₁_count hS₁_disj (fun p _ => measurableSet_prefixFiber σ p.1 p.2)]
    _ = ∑' p : S₁, p₂ * coinMeasure n (prefixFiber σ p.1.1 p.1.2) :=
          ENNReal.tsum_mul_left.symm
    _ ≤ ∑' p : S₁, coinMeasure n (G p.1) := by
          refine tsum_le_tsum fun p => ?_
          have hspec := firstHitPrefixes_mem_spec p.2
          exact hstage₂ p.1.1 p.1.2 hspec.1 hspec.2.2.1
    _ = coinMeasure n (⋃ p ∈ S₁, G p) :=
          (measure_biUnion hS₁_count hG_disj hG_meas).symm
    _ ≤ coinMeasure n (prefixFiber σ k h₀ ∩
          {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (B₁ + B₂) Q₂}) :=
          measure_mono hG_sub

end Lemma11_7

section Theorem11_16

private abbrev Stage12Post {n : Nat} (U : Collection (sig n)) (s : Config U) : Prop :=
  InC U s ∨ ((HasFlip s ∨ HasLeaveTry s) ∧ AllRT U s)

private abbrev Stage3Post {n : Nat} (U : Collection (sig n)) (s : Config U) : Prop :=
  InC U s ∨ HasLeaveTry s ∨ GoodPair s

/-- Stage 1+2 deterministic conditional bound: from any reached prefix with a
trying user, `Stage12Post` holds within `6ℓ` with probability `1`. -/
theorem stage12_prefix_bound {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k : Nat) (h : TimedHistory U) (hT : InT U h.lastState) :
    1 * coinMeasure n (prefixFiber σ k h) ≤
      coinMeasure n (prefixFiber σ k h ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (6 * ℓ.val) (Stage12Post U)}) := by
  rw [one_mul]
  apply measure_mono
  intro ω hω
  refine ⟨hω, ?_⟩
  have hrun := σ.timedExec htiming ω
  have hinv := σ.fullInvariant_at hn ω k
  have hTω : InT U ((σ.path ω).stateAt k) := by
    rw [σ.stateAt_path ω k, hω]
    exact hT
  exact stage12_contract (P := P) (ℓ := ℓ) hn (σ.path ω) (σ.time ω) hrun k hinv hTω

/-- Stage 3 conditional bound: from any reached prefix satisfying `Stage12Post`,
`Stage3Post` holds within `2ℓ` with relative probability at least `1/4`
(early critical hits succeed immediately with probability `1 ≥ 1/4`). -/
theorem stage3_prefix_bound {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (m : Nat) (h : TimedHistory U) (hreach : h ∈ reachableHists σ m)
    (hpre : Stage12Post U h.lastState) :
    (4 : ENNReal)⁻¹ * coinMeasure n (prefixFiber σ m h) ≤
      coinMeasure n (prefixFiber σ m h ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) m (2 * ℓ.val) (Stage3Post U)}) := by
  rcases hpre with hC | hFRT
  · refine le_trans (mul_le_mul' inv_four_le_one (le_refl _)) ?_
    rw [one_mul]
    apply measure_mono
    intro ω hω
    refine ⟨hω, m, le_refl m, Or.inl ?_, le_self_add⟩
    rw [σ.stateAt_path ω m, hω]
    exact hC
  · refine coinMeasure_prefixFiber_inter_of_honorsFlipPair σ m h hreach
      (stage3Pair hn h.lastState) _ ?_
    intro ω hω hhon
    have hrun := σ.timedExec htiming ω
    have hinv := σ.fullInvariant_at hn ω m
    have hstate : (σ.path ω).stateAt m = h.lastState := by
      rw [σ.stateAt_path ω m, hω]
    have hFRTω : (HasFlip ((σ.path ω).stateAt m) ∨ HasLeaveTry ((σ.path ω).stateAt m)) ∧
        AllRT U ((σ.path ω).stateAt m) := by
      rw [hstate]
      exact hFRT
    have hhonω : HonorsFlipPair (σ.path ω) m (stage3Pair hn ((σ.path ω).stateAt m)) := by
      rw [hstate]
      exact hhon
    exact stage3_contract (P := P) (ℓ := ℓ) hn (σ.path ω) (σ.time ω) hrun m
      hinv hFRTω hhonω

/-- Stage 4+5 conditional bound: from any reached prefix satisfying `Stage3Post`,
`InC U` holds within `6ℓ` with relative probability at least `1/4`
(early critical hits succeed immediately with probability `1 ≥ 1/4`). -/
theorem stage45_prefix_bound {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (m : Nat) (h : TimedHistory U) (hreach : h ∈ reachableHists σ m)
    (hpre : Stage3Post U h.lastState) :
    (4 : ENNReal)⁻¹ * coinMeasure n (prefixFiber σ m h) ≤
      coinMeasure n (prefixFiber σ m h ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) m (6 * ℓ.val) (InC U)}) := by
  rcases hpre with hC | hLG
  · refine le_trans (mul_le_mul' inv_four_le_one (le_refl _)) ?_
    rw [one_mul]
    apply measure_mono
    intro ω hω
    refine ⟨hω, m, le_refl m, ?_, le_self_add⟩
    rw [σ.stateAt_path ω m, hω]
    exact hC
  · refine coinMeasure_prefixFiber_inter_of_honorsFlipPair σ m h hreach
      (stage4Pair hn h.lastState) _ ?_
    intro ω hω hhon
    have hrun := σ.timedExec htiming ω
    have hinv := σ.fullInvariant_at hn ω m
    have hstate : (σ.path ω).stateAt m = h.lastState := by
      rw [σ.stateAt_path ω m, hω]
    have hLGω : HasLeaveTry ((σ.path ω).stateAt m) ∨ GoodPair ((σ.path ω).stateAt m) := by
      rw [hstate]
      exact hLG
    have hhonω : HonorsFlipPair (σ.path ω) m (stage4Pair hn ((σ.path ω).stateAt m)) := by
      rw [hstate]
      exact hhon
    exact stage45_contract (P := P) (ℓ := ℓ) hn (σ.path ω) (σ.time ω) hrun m
      hinv hLGω hhonω

/-- **Theorem 11.16 (Lynch §11.4, multiplicative form):**
For every supported prefix `(k, h)` with a trying user, some user reaches the
critical region within `14ℓ` with conditional probability at least `1/16`. -/
theorem theorem_11_16_mul {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k : Nat) (h : TimedHistory U) (hT : InT U h.lastState) :
    (16 : ENNReal)⁻¹ * coinMeasure n (prefixFiber σ k h) ≤
      coinMeasure n (prefixFiber σ k h ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (14 * ℓ.val) (InC U)}) := by
  have h123 := lemma_11_7_composition σ k h (6 * ℓ.val) (2 * ℓ.val)
    (Stage12Post U) (Stage3Post U) 1 (4 : ENNReal)⁻¹
    (stage12_prefix_bound hn σ htiming k h hT)
    (fun m h₁ hreach hpre => stage3_prefix_bound hn σ htiming m h₁ hreach hpre)
  have h8 : 6 * ℓ.val + 2 * ℓ.val = 8 * ℓ.val := by ring
  rw [one_mul, h8] at h123
  have h12345 := lemma_11_7_composition σ k h (8 * ℓ.val) (6 * ℓ.val)
    (Stage3Post U) (InC U) (4 : ENNReal)⁻¹ (4 : ENNReal)⁻¹
    h123
    (fun m h₂ hreach hpre => stage45_prefix_bound hn σ htiming m h₂ hreach hpre)
  have h14 : 8 * ℓ.val + 6 * ℓ.val = 14 * ℓ.val := by ring
  rw [inv_four_mul_inv_four, h14] at h12345
  exact h12345

/-- **Theorem 11.16 (Lynch §11.4, conditional probability ratio form):**
Conditioned on any supported prefix `(k, h)` with a trying user, the probability
of hitting `InC U` within time `14ℓ` is at least `1/16`. -/
theorem theorem_11_16 {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k : Nat) (h : TimedHistory U) (hreach : h ∈ reachableHists σ k)
    (hT : InT U h.lastState) :
    (16 : ENNReal)⁻¹ ≤
      coinMeasure n (prefixFiber σ k h ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (14 * ℓ.val) (InC U)}) /
      coinMeasure n (prefixFiber σ k h) := by
  rcases hreach with ⟨ω₀, rfl⟩
  have hpos := coinMeasure_prefixFiber_pos σ k ω₀
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl (measure_ne_top _ _))]
  exact theorem_11_16_mul hn σ htiming k (σ.hist ω₀ k) hT

/-- Complement form of Theorem 11.16: failing to hit `InC U` within `14ℓ` from a
supported trying prefix has conditional probability at most `15/16`. -/
theorem theorem_11_16_compl {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k : Nat) (h : TimedHistory U) (hT : InT U h.lastState) :
    coinMeasure n (prefixFiber σ k h \
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (14 * ℓ.val) (InC U)}) ≤
      ((15 : ENNReal) / 16) * coinMeasure n (prefixFiber σ k h) := by
  let F := prefixFiber σ k h
  let H := {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (14 * ℓ.val) (InC U)}
  have hH_meas : MeasurableSet H := measurableSet_hitsWithin σ k (14 * ℓ.val) (InC U)
  have hadd : coinMeasure n (F ∩ H) + coinMeasure n (F \ H) = coinMeasure n F :=
    measure_inter_add_sdiff F hH_meas
  have hhit : (16 : ENNReal)⁻¹ * coinMeasure n F ≤ coinMeasure n (F ∩ H) :=
    theorem_11_16_mul hn σ htiming k h hT
  have hfin : (16 : ENNReal)⁻¹ * coinMeasure n F ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ofNat_ne_zero_ennreal 16)) (measure_ne_top _ _)
  have hsum : (16 : ENNReal)⁻¹ * coinMeasure n F + coinMeasure n (F \ H) ≤
      (16 : ENNReal)⁻¹ * coinMeasure n F + ((15 : ENNReal) / 16) * coinMeasure n F := by
    calc
      (16 : ENNReal)⁻¹ * coinMeasure n F + coinMeasure n (F \ H)
        ≤ coinMeasure n (F ∩ H) + coinMeasure n (F \ H) := add_le_add_left hhit _
      _ = coinMeasure n F := hadd
      _ = 1 * coinMeasure n F := (one_mul _).symm
      _ = ((16 : ENNReal)⁻¹ + (15 : ENNReal) / 16) * coinMeasure n F := by
            rw [inv_sixteen_add_fifteen_div_sixteen]
      _ = (16 : ENNReal)⁻¹ * coinMeasure n F + ((15 : ENNReal) / 16) * coinMeasure n F :=
            add_mul _ _ _
  exact (ENNReal.add_le_add_iff_left hfin).mp hsum

/-- Theorem 11.16 specialized to `AdmissibleTimedScheduler`. -/
theorem AdmissibleTimedScheduler.theorem_11_16 {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ c : Duration}
    (hn : 3 ≤ n) (σ : AdmissibleTimedScheduler P ℓ c)
    (k : Nat) (h : TimedHistory U) (hreach : h ∈ reachableHists σ.toTimedScheduler k)
    (hT : InT U h.lastState) :
    (16 : ENNReal)⁻¹ ≤
      coinMeasure n (prefixFiber σ.toTimedScheduler k h ∩
        {ω : CoinTape n | HitsWithin (σ.toTimedScheduler.path ω) (σ.toTimedScheduler.time ω)
          k (14 * ℓ.val) (InC U)}) /
      coinMeasure n (prefixFiber σ.toTimedScheduler k h) :=
  LehmannRabin.theorem_11_16 hn σ.toTimedScheduler σ.timing k h hreach hT

/-- Theorem 11.16 at the beginning of a continuation from a reachable trying
configuration. The initial observed prefix has total measure one. -/
theorem theorem_11_16_from_reachable {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ c : Duration}
    (hn : 3 ≤ n) (σ : AdmissibleTimedScheduler P ℓ c)
    (hT : InT U σ.toTimedScheduler.start) :
    (16 : ENNReal)⁻¹ ≤ coinMeasure n
      {ω : CoinTape n | HitsWithin (σ.toTimedScheduler.path ω) (σ.toTimedScheduler.time ω)
        0 (14 * ℓ.val) (InC U)} := by
  let sched := σ.toTimedScheduler
  have allTapes : prefixFiber sched 0 (.start sched.start) = Set.univ := by
    ext ω
    simp [prefixFiber, TimedScheduler.hist]
  have bound := theorem_11_16_mul hn sched σ.timing 0 (.start sched.start) hT
  simpa [allTapes] using bound

end Theorem11_16

section RepeatedTrialsAndTheorem11_17

private lemma isSome_of_eventAt {S Act : Type} {r : Path S Act} {p : Act → Prop} {j : Nat}
    (h : r.EventAt p j) : (r.events.get? j).isSome := by
  cases hget : r.events.get? j with
  | some _ => rfl
  | none =>
    exfalso
    unfold Path.EventAt at h
    simp [hget] at h

/-- On any branch where a user is trying at `k` and no critical state occurs at
or after `k`, active deadlines forbid finite stopping and clock divergence
guarantees a first boundary strictly beyond `σ.time ω k + B`. -/
theorem exists_crossing_of_no_hit {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (ω : CoinTape n) (k : Nat) (B : ℝ≥0)
    (hT : InT U ((σ.path ω).stateAt k))
    (hnoC : ∀ u, k ≤ u → ¬ InC U ((σ.path ω).stateAt u)) :
    ∃ m, FirstFrom (fun u => σ.time ω k + B < σ.time ω u) k m := by
  have hrun := σ.timedExec htiming ω
  have hinvk := σ.fullInvariant_at hn ω k
  obtain ⟨i, htryk⟩ := (inT_iff_exists_isTrying hinvk).mp hT
  have hinf : ∀ m : Nat, ((σ.path ω).events.get? m).isSome := by
    intro m
    let u := max m k
    have hku : k ≤ u := le_max_right m k
    have htryu : isTrying (((σ.path ω).stateAt u).1.proc i) :=
      isTrying_of_no_inC (by omega) hrun.legal hku hinvk htryk fun v hkv _ => hnoC v hkv
    have hTu : InT U ((σ.path ω).stateAt u) :=
      (inT_iff_exists_isTrying (σ.fullInvariant_at hn ω u)).mpr ⟨i, htryu⟩
    rcases hTu with ⟨j, hj⟩
    have hact : Active (At (σ.path ω) u j) := Or.inl hj
    obtain ⟨j', hj'u, hev, _⟩ := (htiming ω).2 u j hact
    have hsome : ((σ.path ω).events.get? j').isSome := isSome_of_eventAt hev
    have hmj' : m ≤ j' := le_trans (le_max_left m k) hj'u
    rcases eq_or_lt_of_le hmj' with rfl | hlt
    · exact hsome
    · exact (σ.path ω).events.noHoles hlt hsome
  obtain ⟨n₀, hn₀⟩ := (htiming ω).1.diverges hinf (σ.time ω k + B + 1)
  have hlt : σ.time ω k + B < σ.time ω (max k (n₀ + 1)) := by
    have h1 : σ.time ω k + B < σ.time ω k + B + 1 := lt_add_of_pos_right _ zero_lt_one
    have h2 : σ.time ω (n₀ + 1) ≤ σ.time ω (max k (n₀ + 1)) :=
      σ.time_mono ω (le_max_right k (n₀ + 1))
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 hn₀) h2
  obtain ⟨m, hfirst, _⟩ := exists_firstFrom (p := fun u => σ.time ω k + B < σ.time ω u) (le_max_left k (n₀ + 1)) hlt
  exact ⟨m, hfirst⟩

/-- Event that a trial starting at boundary `k` with window `B` fails and first
crosses strictly past `σ.time ω k + B` at boundary `m`, with no critical hit on
`[k, m]`. -/
def TrialFailedAt {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (B : ℝ≥0) (k m : Nat) (ω : CoinTape n) : Prop :=
  FirstFrom (fun u => σ.time ω k + B < σ.time ω u) k m ∧
    ∀ u, k ≤ u → u ≤ m → ¬ InC U ((σ.path ω).stateAt u)

/-- Observed prefixes at the first boundary strictly beyond `σ.time ω k + B`
along failed branches extending `(k, h)`. -/
def nextTrialPrefixes {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (B : ℝ≥0) (k : Nat) (h : TimedHistory U) :
    Set (Nat × TimedHistory U) :=
  {q | ∃ ω : CoinTape n, ω ∈ prefixFiber σ k h ∧ TrialFailedAt σ B k q.1 ω ∧ σ.hist ω q.1 = q.2}

theorem nextTrialPrefixes_countable {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (B : ℝ≥0) (k : Nat) (h : TimedHistory U) :
    (nextTrialPrefixes σ B k h).Countable := by
  have hsub : nextTrialPrefixes σ B k h ⊆
      ⋃ m : Nat, ({m} : Set Nat) ×ˢ reachableHists σ m := by
    rintro ⟨m, h'⟩ ⟨ω, _, _, hhist⟩
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_singleton m, ⟨ω, hhist⟩⟩
  refine (Set.countable_iUnion fun m => ?_).mono hsub
  exact (Set.countable_singleton m).prod (reachableHists_finite σ m).countable

theorem nextTrialPrefixes_mem_spec {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (B : ℝ≥0) (k : Nat) (h : TimedHistory U) (hT : InT U h.lastState)
    {q : Nat × TimedHistory U} (hq : q ∈ nextTrialPrefixes σ B k h) :
    q.2 ∈ reachableHists σ q.1 ∧ k ≤ q.1 ∧ InT U q.2.lastState ∧
      ∀ ω ∈ prefixFiber σ q.1 q.2, ω ∈ prefixFiber σ k h ∧ TrialFailedAt σ B k q.1 ω := by
  rcases hq with ⟨ω₁, hfib₁, ⟨hfirst₁, hnoC₁⟩, hhist₁⟩
  have hrun₁ := σ.timedExec htiming ω₁
  have hinvk := σ.fullInvariant_at hn ω₁ k
  have hT₁ : InT U ((σ.path ω₁).stateAt k) := by
    rw [σ.stateAt_path ω₁ k, hfib₁]
    exact hT
  obtain ⟨i, htryk⟩ := (inT_iff_exists_isTrying hinvk).mp hT₁
  have htrym : isTrying (((σ.path ω₁).stateAt q.1).1.proc i) :=
    isTrying_of_no_inC (by omega) hrun₁.legal hfirst₁.1 hinvk htryk hnoC₁
  have hTm : InT U q.2.lastState := by
    rw [← hhist₁, ← σ.stateAt_path ω₁ q.1]
    exact (inT_iff_exists_isTrying (σ.fullInvariant_at hn ω₁ q.1)).mpr ⟨i, htrym⟩
  refine ⟨⟨ω₁, hhist₁⟩, hfirst₁.1, hTm, ?_⟩
  intro ω hω
  have hEqm : σ.hist ω q.1 = σ.hist ω₁ q.1 := hω.trans hhist₁.symm
  have hEq_le : ∀ u, u ≤ q.1 → σ.hist ω u = σ.hist ω₁ u :=
    fun u hu => σ.hist_eq_of_hist_eq_of_le hu hEqm
  have hEqk : σ.hist ω k = h := (hEq_le k hfirst₁.1).trans hfib₁
  refine ⟨hEqk, ⟨⟨hfirst₁.1, ?_, ?_⟩, ?_⟩⟩
  · simpa [TimedScheduler.time, hEqm, hEq_le k hfirst₁.1] using hfirst₁.2.1
  · intro u hku huq
    simpa [TimedScheduler.time, hEq_le u huq.le, hEq_le k hfirst₁.1] using hfirst₁.2.2 u hku huq
  · intro u hku huq
    rw [σ.stateAt_path ω u, hEq_le u huq, ← σ.stateAt_path ω₁ u]
    exact hnoC₁ u hku huq

theorem nextTrialPrefixes_pairwiseDisjoint {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (B : ℝ≥0) (k : Nat) (h : TimedHistory U) (hT : InT U h.lastState) :
    (nextTrialPrefixes σ B k h).PairwiseDisjoint fun q => prefixFiber σ q.1 q.2 := by
  intro q₁ hq₁ q₂ hq₂ hne
  refine Set.disjoint_left.mpr fun ω hω₁ hω₂ => hne ?_
  have hs₁ := (nextTrialPrefixes_mem_spec hn σ htiming B k h hT hq₁).2.2.2 ω hω₁
  have hs₂ := (nextTrialPrefixes_mem_spec hn σ htiming B k h hT hq₂).2.2.2 ω hω₂
  have hm : q₁.1 = q₂.1 := firstFrom_unique hs₁.2.1 hs₂.2.1
  rcases q₁ with ⟨m₁, h₁⟩
  rcases q₂ with ⟨m₂, h₂⟩
  dsimp only at hm hω₁ hω₂
  subst hm
  have hh : h₁ = h₂ := hω₁.symm.trans hω₂
  subst hh
  rfl

theorem nextTrialPrefixes_biUnion_subset {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (B : ℝ≥0) (k : Nat) (h : TimedHistory U) (hT : InT U h.lastState) :
    (⋃ q ∈ nextTrialPrefixes σ B k h, prefixFiber σ q.1 q.2) ⊆
      prefixFiber σ k h \ {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k B (InC U)} := by
  intro ω hω
  simp only [Set.mem_iUnion, exists_prop] at hω
  rcases hω with ⟨q, hq, hfibq⟩
  have hspec := (nextTrialPrefixes_mem_spec hn σ htiming B k h hT hq).2.2.2 ω hfibq
  refine ⟨hspec.1, ?_⟩
  rintro ⟨u, hku, hCu, htimeu⟩
  rcases le_or_gt u q.1 with huq | hqu
  · exact hspec.2.2 u hku huq hCu
  · have hlt : σ.time ω k + B < σ.time ω u :=
      lt_of_lt_of_le hspec.2.1.2.1 (σ.time_mono ω hqu.le)
    exact not_lt_of_ge htimeu hlt

/-- Active failure frontier after `t` consecutive `B`-length trials starting
from `(k₀, h₀)`. -/
def trialFailureFrontier {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (B : ℝ≥0) (k₀ : Nat) (h₀ : TimedHistory U) :
    Nat → Set (Nat × TimedHistory U)
  | 0 => {(k₀, h₀)}
  | t + 1 => ⋃ p ∈ trialFailureFrontier σ B k₀ h₀ t, nextTrialPrefixes σ B p.1 p.2

/-- Event that no critical state is reached at or after boundary `k`. -/
def NoHitFrom {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) (k : Nat) : Set (CoinTape n) :=
  {ω : CoinTape n | ∀ m, k ≤ m → ¬ InC U ((σ.path ω).stateAt m)}

theorem trialFailureFrontier_invariants {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k₀ : Nat) (h₀ : TimedHistory U) (hreach₀ : h₀ ∈ reachableHists σ k₀)
    (hT₀ : InT U h₀.lastState) (t : Nat) :
    let F := trialFailureFrontier σ (14 * ℓ.val) k₀ h₀ t
    F.Countable ∧
    (∀ p ∈ F, p.2 ∈ reachableHists σ p.1 ∧ k₀ ≤ p.1 ∧ InT U p.2.lastState) ∧
    F.PairwiseDisjoint (fun p => prefixFiber σ p.1 p.2) ∧
    (prefixFiber σ k₀ h₀ ∩ NoHitFrom σ k₀ ⊆ ⋃ p ∈ F, prefixFiber σ p.1 p.2) ∧
    coinMeasure n (⋃ p ∈ F, prefixFiber σ p.1 p.2) ≤
      ((15 : ENNReal) / 16) ^ t * coinMeasure n (prefixFiber σ k₀ h₀) := by
  induction t with
  | zero =>
    dsimp only [trialFailureFrontier]
    have hU : (⋃ p ∈ ({(k₀, h₀)} : Set (Nat × TimedHistory U)), prefixFiber σ p.1 p.2) =
        prefixFiber σ k₀ h₀ := by
      ext ω
      simp
    refine ⟨Set.countable_singleton _, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨hreach₀, le_refl k₀, hT₀⟩
    · intro p₁ hp₁ p₂ hp₂ hne
      simp only [Set.mem_singleton_iff] at hp₁ hp₂
      exact absurd (hp₁.trans hp₂.symm) hne
    · rw [hU]
      exact Set.inter_subset_left
    · rw [hU, pow_zero, one_mul]
  | succ t ih =>
    rcases ih with ⟨hF_count, hF_inv, hF_disj, hF_cov, hF_bound⟩
    let F := trialFailureFrontier σ (14 * ℓ.val) k₀ h₀ t
    let B := 14 * ℓ.val
    let N : Nat × TimedHistory U → Set (Nat × TimedHistory U) :=
      fun p => nextTrialPrefixes σ B p.1 p.2
    let G : Nat × TimedHistory U → Set (CoinTape n) :=
      fun p => ⋃ q ∈ N p, prefixFiber σ q.1 q.2
    have hcount' : (⋃ p ∈ F, N p).Countable :=
      hF_count.biUnion fun p _ => nextTrialPrefixes_countable σ B p.1 p.2
    have hinv' : ∀ q ∈ ⋃ p ∈ F, N p,
        q.2 ∈ reachableHists σ q.1 ∧ k₀ ≤ q.1 ∧ InT U q.2.lastState := by
      intro q hq
      simp only [Set.mem_iUnion, exists_prop] at hq
      rcases hq with ⟨p, hp, hqp⟩
      have hp_inv := hF_inv p hp
      have hspec := nextTrialPrefixes_mem_spec hn σ htiming B p.1 p.2 hp_inv.2.2 hqp
      exact ⟨hspec.1, le_trans hp_inv.2.1 hspec.2.1, hspec.2.2.1⟩
    have hdisj' : (⋃ p ∈ F, N p).PairwiseDisjoint (fun q => prefixFiber σ q.1 q.2) := by
      intro q₁ hq₁ q₂ hq₂ hne
      simp only [Set.mem_iUnion, exists_prop] at hq₁ hq₂
      rcases hq₁ with ⟨p₁, hp₁, hq₁p⟩
      rcases hq₂ with ⟨p₂, hp₂, hq₂p⟩
      refine Set.disjoint_left.mpr fun ω hω₁ hω₂ => hne ?_
      have hp₁_inv := hF_inv p₁ hp₁
      have hp₂_inv := hF_inv p₂ hp₂
      have hs₁ := (nextTrialPrefixes_mem_spec hn σ htiming B p₁.1 p₁.2 hp₁_inv.2.2 hq₁p).2.2.2 ω hω₁
      have hs₂ := (nextTrialPrefixes_mem_spec hn σ htiming B p₂.1 p₂.2 hp₂_inv.2.2 hq₂p).2.2.2 ω hω₂
      have hp_eq : p₁ = p₂ := by
        by_contra hpne
        exact Set.disjoint_left.mp (hF_disj hp₁ hp₂ hpne) hs₁.1 hs₂.1
      subst hp_eq
      by_contra hqne
      exact Set.disjoint_left.mp
        (nextTrialPrefixes_pairwiseDisjoint hn σ htiming B p₁.1 p₁.2 hp₁_inv.2.2 hq₁p hq₂p hqne)
        hω₁ hω₂
    have hUnionEq : (⋃ q ∈ ⋃ p ∈ F, N p, prefixFiber σ q.1 q.2) = ⋃ p ∈ F, G p := by
      ext ω
      simp only [Set.mem_iUnion, exists_prop, G]
      constructor
      · rintro ⟨q, ⟨p, hp, hqp⟩, hω⟩
        exact ⟨p, hp, q, hqp, hω⟩
      · rintro ⟨p, hp, q, hqp, hω⟩
        exact ⟨q, ⟨p, hp, hqp⟩, hω⟩
    have hcov' : prefixFiber σ k₀ h₀ ∩ NoHitFrom σ k₀ ⊆
        ⋃ q ∈ ⋃ p ∈ F, N p, prefixFiber σ q.1 q.2 := by
      rw [hUnionEq]
      intro ω hω
      have hmemF := hF_cov hω
      simp only [Set.mem_iUnion, exists_prop] at hmemF ⊢
      rcases hmemF with ⟨p, hp, hfibp⟩
      have hp_inv := hF_inv p hp
      have hTp : InT U ((σ.path ω).stateAt p.1) := by
        rw [σ.stateAt_path ω p.1, hfibp]
        exact hp_inv.2.2
      have hnoCp : ∀ u, p.1 ≤ u → ¬ InC U ((σ.path ω).stateAt u) :=
        fun u hpu => hω.2 u (le_trans hp_inv.2.1 hpu)
      obtain ⟨m, hfirst⟩ := exists_crossing_of_no_hit hn σ htiming ω p.1 B hTp hnoCp
      refine ⟨p, hp, ?_⟩
      simp only [G, Set.mem_iUnion, exists_prop]
      exact ⟨(m, σ.hist ω m), ⟨ω, hfibp, ⟨hfirst, fun u hpu _ => hnoCp u hpu⟩, rfl⟩, rfl⟩
    have hG_disj : F.PairwiseDisjoint G := by
      intro p₁ hp₁ p₂ hp₂ hne
      refine Set.disjoint_left.mpr fun ω hω₁ hω₂ => ?_
      have hsub₁ := nextTrialPrefixes_biUnion_subset hn σ htiming B p₁.1 p₁.2 (hF_inv p₁ hp₁).2.2
      have hsub₂ := nextTrialPrefixes_biUnion_subset hn σ htiming B p₂.1 p₂.2 (hF_inv p₂ hp₂).2.2
      exact Set.disjoint_left.mp (hF_disj hp₁ hp₂ hne) (hsub₁ hω₁).1 (hsub₂ hω₂).1
    have hG_meas : ∀ p ∈ F, MeasurableSet (G p) := fun p _ =>
      MeasurableSet.biUnion (nextTrialPrefixes_countable σ B p.1 p.2) fun q _ =>
        measurableSet_prefixFiber σ q.1 q.2
    have hG_bound : ∀ p ∈ F,
        coinMeasure n (G p) ≤ ((15 : ENNReal) / 16) * coinMeasure n (prefixFiber σ p.1 p.2) := by
      intro p hp
      have hTp := (hF_inv p hp).2.2
      refine le_trans (measure_mono (nextTrialPrefixes_biUnion_subset hn σ htiming B p.1 p.2 hTp)) ?_
      exact theorem_11_16_compl hn σ htiming p.1 p.2 hTp
    have hbound' : coinMeasure n (⋃ q ∈ ⋃ p ∈ F, N p, prefixFiber σ q.1 q.2) ≤
        ((15 : ENNReal) / 16) ^ (t + 1) * coinMeasure n (prefixFiber σ k₀ h₀) := by
      calc
        coinMeasure n (⋃ q ∈ ⋃ p ∈ F, N p, prefixFiber σ q.1 q.2)
          = coinMeasure n (⋃ p ∈ F, G p) := by rw [hUnionEq]
        _ = ∑' p : F, coinMeasure n (G p.1) :=
              measure_biUnion hF_count hG_disj hG_meas
        _ ≤ ∑' p : F, ((15 : ENNReal) / 16) * coinMeasure n (prefixFiber σ p.1.1 p.1.2) :=
              tsum_le_tsum fun p => hG_bound p.1 p.2
        _ = ((15 : ENNReal) / 16) * ∑' p : F, coinMeasure n (prefixFiber σ p.1.1 p.1.2) :=
              ENNReal.tsum_mul_left
        _ = ((15 : ENNReal) / 16) * coinMeasure n (⋃ p ∈ F, prefixFiber σ p.1 p.2) := by
              rw [measure_biUnion hF_count hF_disj (fun p _ => measurableSet_prefixFiber σ p.1 p.2)]
        _ ≤ ((15 : ENNReal) / 16) *
              (((15 : ENNReal) / 16) ^ t * coinMeasure n (prefixFiber σ k₀ h₀)) :=
              mul_le_mul' (le_refl _) hF_bound
        _ = ((15 : ENNReal) / 16) ^ (t + 1) * coinMeasure n (prefixFiber σ k₀ h₀) := by
              rw [← mul_assoc, ← pow_succ']
    exact ⟨hcount', hinv', hdisj', hcov', hbound'⟩

/-- Failure after `t` consecutive `14ℓ` trials has measure at most `(15/16)^t`
times the starting prefix fiber measure (and hence at most `(15/16)^t`). -/
theorem trialFailureFrontier_measure_le {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k₀ : Nat) (h₀ : TimedHistory U) (hreach₀ : h₀ ∈ reachableHists σ k₀)
    (hT₀ : InT U h₀.lastState) (t : Nat) :
    coinMeasure n (⋃ p ∈ trialFailureFrontier σ (14 * ℓ.val) k₀ h₀ t, prefixFiber σ p.1 p.2) ≤
      ((15 : ENNReal) / 16) ^ t * coinMeasure n (prefixFiber σ k₀ h₀) :=
  (trialFailureFrontier_invariants hn σ htiming k₀ h₀ hreach₀ hT₀ t).2.2.2.2

/-- **Exercise 11.12(a) (prefix level):** On every reached trying prefix
`(k₀, h₀)`, permanently avoiding the critical region has probability `0`. -/
theorem exercise_11_12a_prefix_failure_zero {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k₀ : Nat) (h₀ : TimedHistory U) (hreach₀ : h₀ ∈ reachableHists σ k₀)
    (hT₀ : InT U h₀.lastState) :
    coinMeasure n (prefixFiber σ k₀ h₀ ∩ NoHitFrom σ k₀) = 0 := by
  have hle : ∀ t : Nat,
      coinMeasure n (prefixFiber σ k₀ h₀ ∩ NoHitFrom σ k₀) ≤ ((15 : ENNReal) / 16) ^ t := by
    intro t
    have hinv := trialFailureFrontier_invariants hn σ htiming k₀ h₀ hreach₀ hT₀ t
    have hfib_le : coinMeasure n (prefixFiber σ k₀ h₀) ≤ 1 := by
      simpa only [measure_univ] using measure_mono (μ := coinMeasure n) (Set.subset_univ (prefixFiber σ k₀ h₀))
    calc
      coinMeasure n (prefixFiber σ k₀ h₀ ∩ NoHitFrom σ k₀)
        ≤ coinMeasure n (⋃ p ∈ trialFailureFrontier σ (14 * ℓ.val) k₀ h₀ t,
            prefixFiber σ p.1 p.2) := measure_mono hinv.2.2.2.1
      _ ≤ ((15 : ENNReal) / 16) ^ t * coinMeasure n (prefixFiber σ k₀ h₀) := hinv.2.2.2.2
      _ ≤ ((15 : ENNReal) / 16) ^ t * 1 := mul_le_mul' (le_refl _) hfib_le
      _ = ((15 : ENNReal) / 16) ^ t := mul_one _
  have htend : Filter.Tendsto (fun t : Nat => ((15 : ENNReal) / 16) ^ t) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one fifteen_div_sixteen_lt_one
  exact le_zero_iff.mp (ge_of_tendsto' htend hle)

/-- Global progress event: at every boundary `k` where some user is in the
trying region, some user reaches the critical region at some boundary `m ≥ k`. -/
def GlobalProgress {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) : Set (CoinTape n) :=
  {ω : CoinTape n | ∀ k : Nat, InT U ((σ.path ω).stateAt k) →
    ∃ m, k ≤ m ∧ InC U ((σ.path ω).stateAt m)}

theorem measurableSet_globalProgress {n : Nat} {U : Collection (sig n)}
    (σ : TimedScheduler U) :
    MeasurableSet (GlobalProgress σ) := by
  have hEq : GlobalProgress σ =
      ⋂ k : Nat, ({ω : CoinTape n | InT U ((σ.path ω).stateAt k)}ᶜ ∪
        ⋃ d : Nat, {ω : CoinTape n | InC U ((σ.path ω).stateAt (k + d))}) := by
    ext ω
    simp only [GlobalProgress, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro h k
      by_cases hT : InT U ((σ.path ω).stateAt k)
      · rcases h k hT with ⟨m, hkm, hCm⟩
        refine Or.inr ⟨m - k, ?_⟩
        rwa [Nat.add_sub_of_le hkm]
      · exact Or.inl hT
    · intro h k hT
      rcases h k with hnotT | ⟨d, hCd⟩
      · exact absurd hT hnotT
      · exact ⟨k + d, Nat.le_add_right k d, hCd⟩
  rw [hEq]
  refine MeasurableSet.iInter fun k => ?_
  refine (measurableSet_stateAt_pred σ k (InT U)).compl.union ?_
  exact MeasurableSet.iUnion fun d => measurableSet_stateAt_pred σ (k + d) (InC U)

/-- Countable union over all observed trying prefixes: the complement of global
progress has probability `0`. -/
theorem almost_sure_global_progress_compl_zero {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ) :
    coinMeasure n (GlobalProgress σ)ᶜ = 0 := by
  let TPref : Set (Nat × TimedHistory U) :=
    {p | p.2 ∈ reachableHists σ p.1 ∧ InT U p.2.lastState}
  have hTPref_count : TPref.Countable := by
    have hsub : TPref ⊆ ⋃ k : Nat, ({k} : Set Nat) ×ˢ reachableHists σ k := by
      rintro ⟨k, h⟩ ⟨hreach, _⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_singleton k, hreach⟩
    exact (Set.countable_iUnion fun k =>
      (Set.countable_singleton k).prod (reachableHists_finite σ k).countable).mono hsub
  have hEq : (GlobalProgress σ)ᶜ =
      ⋃ p ∈ TPref, (prefixFiber σ p.1 p.2 ∩ NoHitFrom σ p.1) := by
    ext ω
    simp only [Set.mem_compl_iff, GlobalProgress, Set.mem_ofPred_eq, not_forall, not_exists,
      not_and, Set.mem_iUnion, exists_prop, Set.mem_inter_iff, prefixFiber, NoHitFrom, TPref]
    constructor
    · rintro ⟨k, hTk, hnoC⟩
      refine ⟨(k, σ.hist ω k), ⟨⟨ω, rfl⟩, ?_⟩, rfl, hnoC⟩
      rwa [← σ.stateAt_path ω k]
    · rintro ⟨⟨k, h⟩, ⟨_, hTh⟩, hfib, hnoC⟩
      refine ⟨k, ?_, hnoC⟩
      rw [σ.stateAt_path ω k, hfib]
      exact hTh
  rw [hEq]
  exact (measure_biUnion_null_iff hTPref_count).mpr fun p hp =>
    exercise_11_12a_prefix_failure_zero hn σ htiming p.1 p.2 hp.1 hp.2

/-- Almost-sure global progress for every timed scheduler satisfying `ProcessTiming`. -/
theorem almost_sure_global_progress {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ) :
    coinMeasure n (GlobalProgress σ) = 1 := by
  have hcompl := MeasureTheory.measure_compl (μ := coinMeasure n) (measurableSet_globalProgress σ) (measure_ne_top _ _)
  rw [almost_sure_global_progress_compl_zero hn σ htiming, measure_univ] at hcompl
  have hge : 1 ≤ coinMeasure n (GlobalProgress σ) := tsub_eq_zero_iff_le.mp hcompl.symm
  have hle : coinMeasure n (GlobalProgress σ) ≤ 1 := by
    simpa only [measure_univ] using measure_mono (μ := coinMeasure n) (Set.subset_univ (GlobalProgress σ))
  exact le_antisymm hle hge

/-- **Theorem 11.17 (Lynch §11.4, Dining Philosophers):**
For `n ≥ 3` and any user collection `U`, the Lehmann–Rabin algorithm satisfies:
1. Unconditional well-formedness (`WellFormed (machine n) U`),
2. Unconditional quiescence (`Quiescent (machine n) U`),
3. Unconditional exclusion for `dpNeeds n` (`Exclusion (needsExclusion (dpNeeds n)) (machine n) U`),
4. Unconditional independent progress (`HasIndependentProgress (dpNeeds n) (machine n)`),
5. Unconditional exit progress and individual exit service on every fair
   supported run for any process task partition `P`, and
6. Almost-sure global progress (`coinMeasure n (GlobalProgress σ.toTimedScheduler) = 1`)
   for every admissible history-dependent timed scheduler `σ`. -/
theorem theorem_11_17 {n : Nat} (hn : 3 ≤ n) (U : Collection (sig n)) :
    WellFormed (machine n) U ∧
    Quiescent (machine n) U ∧
    Exclusion (needsExclusion (dpNeeds n)) (machine n) U ∧
    HasIndependentProgress (dpNeeds n) (machine n) ∧
    (∀ (P : TaskPartition (closed (machine n) U)), ProcessTasks P →
      ExitProgress P ∧ ∀ r, r.IsFairExecution P → IndividualService r .done) ∧
    (∀ (P : TaskPartition (closed (machine n) U)) (ℓ c : Duration)
      (σ : AdmissibleTimedScheduler P ℓ c),
      coinMeasure n (GlobalProgress σ.toTimedScheduler) = 1) := by
  refine ⟨wellFormed (n := n) (U := U), quiescent (n := n) (U := U),
    exclusion (U := U) hn, hasIndependentProgress hn, ?_, ?_⟩
  · intro P hclasses
    exact ⟨exitProgress (P := P) hclasses, fun r hfair => exit_service (P := P) (r := r) hclasses hfair⟩
  · intro P ℓ c σ
    exact almost_sure_global_progress hn σ.toTimedScheduler σ.timing

end RepeatedTrialsAndTheorem11_17

end DistributedAlgorithms.ResourceAllocation.LehmannRabin

import DistributedAlgorithms.SyncLubyMIS
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform

namespace DistributedAlgorithms.SyncLubyMIS

open scoped BigOperators ENNReal NNReal
open MeasureTheory

/-! ## Elementary Arithmetic and Counting Helpers -/

/-- Default priority value `0 : Priority n`, witnessing nonemptiness even when `n = 0`. -/
def defaultPriority (n : Nat) : Priority n :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 (n ^ 4))⟩

private lemma priority_nonempty (n : Nat) : Nonempty (Priority n) :=
  ⟨defaultPriority n⟩

private lemma div_mul_self_of_ne_zero {a b : ℝ} (hb : b ≠ 0) : a / b * b = a := by
  field_simp

private lemma mul_div_self_of_ne_zero {a b : ℝ} (hb : b ≠ 0) : b * a / b = a := by
  rw [mul_comm, ← div_mul_eq_mul_div, div_mul_self_of_ne_zero hb]

private lemma div_le_div_right_of_pos {a b c : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  have h1 : a / c * c = a := div_mul_self_of_ne_zero (ne_of_gt hc)
  have h2 : b / c * c = b := div_mul_self_of_ne_zero (ne_of_gt hc)
  nlinarith

private lemma div_le_div_of_mul_le {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  have h1 : a / b * (b * d) = a * d := by
    rw [← mul_assoc, div_mul_self_of_ne_zero (ne_of_gt hb)]
  have h2 : c / d * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc, div_mul_self_of_ne_zero (ne_of_gt hd)]
  have hbd : 0 < b * d := mul_pos hb hd
  nlinarith

private lemma card_eq_of_involution {α : Type*} [DecidableEq α]
    {s t : Finset α} (g : α → α) (hg : Function.Involutive g)
    (hst : ∀ x ∈ s, g x ∈ t) (hts : ∀ x ∈ t, g x ∈ s) :
    s.card = t.card := by
  have h1 : s.card ≤ t.card := by
    rw [← Finset.card_image_of_injective s hg.injective]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hst)
  have h2 : t.card ≤ s.card := by
    rw [← Finset.card_image_of_injective t hg.injective]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hts)
  exact Nat.le_antisymm h1 h2

/-! ## Remaining-Graph Counts and Uniform One-Phase Expectation -/

/-- Number of ordered (directed) edges remaining in the active induced subgraph. -/
def remainingEdgeCount {n : Nat} (edge : Fin n → Fin n → Bool) (active : Fin n → Bool) : Nat :=
  ∑ u : Fin n, ∑ v : Fin n, if remainingEdge edge active u v = true then 1 else 0

/-- Active neighbors of `v` in the remaining induced subgraph. -/
def activeNeighbors {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => remainingEdge edge active v w = true)

/-- Active degree of `v` in the remaining induced subgraph. -/
def activeDegree {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (v : Fin n) : Nat :=
  (activeNeighbors edge active v).card

/-- Union of the active neighborhoods of `v` and `u`. -/
def pairNeighborhood {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (v u : Fin n) : Finset (Fin n) :=
  activeNeighbors edge active v ∪ activeNeighbors edge active u

/-- Number of ordered remaining edges removed by a single phase with priority draw `prio`. -/
def removedEdgeCount {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) : Nat :=
  ∑ u : Fin n, ∑ v : Fin n,
    if remainingEdge edge active u v = true ∧
       remainingEdge edge (nextActive edge active prio) u v = false then 1 else 0

/-- Uniform expectation over all independent priority draws `Fin n → Priority n`
(preserving ties as real outcomes). -/
noncomputable def expectedOnePhase {n : Nat} (f : (Fin n → Priority n) → ℝ) : ℝ :=
  (∑ p : Fin n → Priority n, f p) / (Fintype.card (Fin n → Priority n) : ℝ)

private lemma mem_activeNeighbors {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (v w : Fin n) :
    w ∈ activeNeighbors edge active v ↔ remainingEdge edge active v w = true := by
  simp [activeNeighbors]

private lemma remainingEdgeCount_le_sq {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) :
    remainingEdgeCount edge active ≤ n * n := by
  unfold remainingEdgeCount
  calc
    (∑ u : Fin n, ∑ v : Fin n, if remainingEdge edge active u v = true then 1 else 0)
      ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1 : Nat) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs <;> omega
    _ = n * n := by
        simp [Finset.sum_const, smul_eq_mul]

private lemma remainingEdgeCount_eq_zero_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) :
    remainingEdgeCount edge active = 0 ↔
      ∀ u v : Fin n, remainingEdge edge active u v = false := by
  unfold remainingEdgeCount
  constructor
  · intro h u v
    cases huv : remainingEdge edge active u v with
    | false => rfl
    | true =>
      have hinner :
          1 ≤ ∑ w : Fin n, if remainingEdge edge active u w = true then 1 else 0 := by
        have hle := Finset.single_le_sum
          (f := fun w : Fin n => if remainingEdge edge active u w = true then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        simpa [huv] using hle
      have htotal :
          1 ≤ ∑ x : Fin n, ∑ w : Fin n, if remainingEdge edge active x w = true then 1 else 0 :=
        le_trans hinner (Finset.single_le_sum
          (f := fun x : Fin n => ∑ w : Fin n, if remainingEdge edge active x w = true then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
      omega
  · intro h
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    rw [h u v]
    rfl

private lemma remainingEdgeCount_eq_zero_of_le_one {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (active : Fin n → Bool) (hn : n ≤ 1) :
    remainingEdgeCount edge active = 0 := by
  rw [remainingEdgeCount_eq_zero_iff]
  intro u v
  have huv : u = v := Fin.ext (by omega)
  subst huv
  exact (remainingEdge_undirectedLoopless hG active).loopless u

private lemma two_le_of_remainingEdgeCount_pos {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) {active : Fin n → Bool}
    (hpos : 0 < remainingEdgeCount edge active) :
    2 ≤ n := by
  by_contra hlt
  have hle : n ≤ 1 := by omega
  have hzero := remainingEdgeCount_eq_zero_of_le_one hG active hle
  omega

private lemma expectedOnePhase_const {n : Nat} (c : ℝ) :
    expectedOnePhase (n := n) (fun _ => c) = c := by
  unfold expectedOnePhase
  have : Nonempty (Priority n) := priority_nonempty n
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → Priority n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_self_of_ne_zero (ne_of_gt hpos)

private lemma expectedOnePhase_add {n : Nat} (f g : (Fin n → Priority n) → ℝ) :
    expectedOnePhase (fun p => f p + g p) = expectedOnePhase f + expectedOnePhase g := by
  unfold expectedOnePhase
  rw [Finset.sum_add_distrib, add_div]

private lemma expectedOnePhase_mul_left {n : Nat} (c : ℝ) (f : (Fin n → Priority n) → ℝ) :
    expectedOnePhase (fun p => c * f p) = c * expectedOnePhase f := by
  unfold expectedOnePhase
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma expectedOnePhase_finset_sum {n : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → Priority n) → ℝ) :
    expectedOnePhase (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, expectedOnePhase (f i) := by
  unfold expectedOnePhase
  rw [Finset.sum_comm, Finset.sum_div]

private lemma expectedOnePhase_mono {n : Nat} {f g : (Fin n → Priority n) → ℝ}
    (h : ∀ p, f p ≤ g p) :
    expectedOnePhase f ≤ expectedOnePhase g := by
  unfold expectedOnePhase
  have : Nonempty (Priority n) := priority_nonempty n
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → Priority n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact div_le_div_right_of_pos hpos (Finset.sum_le_sum fun p _ => h p)

/-! ## Injectivity Union Bound and Coordinate-Swap Symmetry -/

/-- Decidable check that a priority assignment has no ties across all `Fin n`. -/
def isInjectivePrio {n : Nat} (p : Fin n → Priority n) : Bool :=
  decide (∀ a b : Fin n, p a = p b → a = b)

/-- Decidable check that `u` strictly exceeds every other vertex in `S` under `p`. -/
def isStrictTop {n : Nat} (S : Finset (Fin n)) (u : Fin n) (p : Fin n → Priority n) : Bool :=
  decide (∀ x : Fin n, x ∈ S → x ≠ u → p x < p u)

private def setCoord {n : Nat} (p : Fin n → Priority n) (a : Fin n) (q : Priority n) :
    Fin n → Priority n :=
  fun x => if x = a then q else p x

private lemma pairTie_card_mul {n : Nat} {a b : Fin n} (hab : a ≠ b) :
    (Finset.univ.filter (fun p : Fin n → Priority n => p a = p b)).card *
      Fintype.card (Priority n) = Fintype.card (Fin n → Priority n) := by
  let e : {p : Fin n → Priority n // p a = p b} × Priority n ≃ (Fin n → Priority n) :=
    { toFun := fun x => setCoord x.1.1 a x.2
      invFun := fun p =>
        (⟨setCoord p a (p b), by
          simp [setCoord, Ne.symm hab]⟩, p a)
      left_inv := fun ⟨⟨p, hp⟩, q⟩ => by
        refine Prod.ext (Subtype.ext (funext fun x => ?_)) ?_
        · simp only [setCoord]
          by_cases hxa : x = a
          · subst hxa
            rw [ite_eq_left rfl, ite_eq_right (Ne.symm hab)]
            exact hp.symm
          · rw [ite_eq_right hxa, ite_eq_right hxa]
        · simp [setCoord]
      right_inv := fun p => by
        funext x
        simp only [setCoord]
        by_cases hxa : x = a
        · subst hxa
          rw [ite_eq_left rfl]
        · rw [ite_eq_right hxa, ite_eq_right hxa] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at hcard
  exact hcard

private lemma nonInjective_card_mul_le {n : Nat} :
    (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card *
      Fintype.card (Priority n) ≤
    (n * n) * Fintype.card (Fin n → Priority n) := by
  have h1 :
      (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card ≤
        ∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b then (Finset.univ.filter (fun p : Fin n → Priority n => p a = p b)).card
          else 0 := by
    rw [Finset.card_filter]
    have hrhs :
        (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b then (Finset.univ.filter (fun p : Fin n → Priority n => p a = p b)).card
          else 0) =
        ∑ p : Fin n → Priority n, ∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b ∧ p a = p b then 1 else 0 := by
      calc
        (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b then (Finset.univ.filter (fun p : Fin n → Priority n => p a = p b)).card
          else 0)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n → Priority n,
              if a ≠ b ∧ p a = p b then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            by_cases hab : a ≠ b
            · rw [ite_eq_left hab, Finset.card_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p a = p b <;> simp [hab, hp]
            · rw [ite_eq_right hab]
              symm
              refine Finset.sum_eq_zero fun p _ => ?_
              simp [hab]
        _ = ∑ a : Fin n, ∑ p : Fin n → Priority n, ∑ b : Fin n,
              if a ≠ b ∧ p a = p b then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ p : Fin n → Priority n, ∑ a : Fin n, ∑ b : Fin n,
              if a ≠ b ∧ p a = p b then 1 else 0 := Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : isInjectivePrio p = false
    · rw [ite_eq_left h]
      have hnot : ¬ ∀ a b : Fin n, p a = p b → a = b := of_decide_eq_false h
      push Not at hnot
      rcases hnot with ⟨a, b, hpab, hab⟩
      have hterm : (1 : Nat) ≤ ∑ b' : Fin n, if a ≠ b' ∧ p a = p b' then 1 else 0 := by
        have hle := Finset.single_le_sum
          (f := fun b' : Fin n => if a ≠ b' ∧ p a = p b' then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        simpa [hab, hpab] using hle
      exact le_trans hterm (Finset.single_le_sum
        (f := fun a' : Fin n => ∑ b' : Fin n, if a' ≠ b' ∧ p a' = p b' then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  calc
    (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card *
        Fintype.card (Priority n)
      ≤ (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b then (Finset.univ.filter (fun p : Fin n → Priority n => p a = p b)).card
          else 0) * Fintype.card (Priority n) := Nat.mul_le_mul_right _ h1
    _ = ∑ a : Fin n, ∑ b : Fin n,
          (if a ≠ b then (Finset.univ.filter (fun p : Fin n → Priority n => p a = p b)).card
          else 0) * Fintype.card (Priority n) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, Fintype.card (Fin n → Priority n) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hab : a ≠ b
        · rw [ite_eq_left hab, pairTie_card_mul hab]
        · rw [ite_eq_right hab, Nat.zero_mul]
          exact Nat.zero_le _
    _ = (n * n) * Fintype.card (Fin n → Priority n) := by
        simp [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]

private lemma two_mul_injective_card_ge {n : Nat} (hn : 2 ≤ n) :
    Fintype.card (Fin n → Priority n) ≤
      2 * (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = true)).card := by
  have hQ_eq : Fintype.card (Priority n) = max 1 (n ^ 4) := Fintype.card_fin _
  have hQ_pos : 0 < Fintype.card (Priority n) := by
    rw [hQ_eq]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 (n ^ 4))
  have h2n2 : 2 * (n * n) ≤ Fintype.card (Priority n) := by
    rw [hQ_eq]
    have hn2 : 2 ≤ n * n := by nlinarith
    have hpow : 2 * (n * n) ≤ n ^ 4 := by
      have h4 : n ^ 4 = (n * n) * (n * n) := by ring
      rw [h4]
      exact Nat.mul_le_mul_right (n * n) hn2
    exact le_trans hpow (Nat.le_max_right 1 (n ^ 4))
  have hnon :
      2 * (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card ≤
        Fintype.card (Fin n → Priority n) := by
    have hmul :
        (2 * (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card) *
          Fintype.card (Priority n) ≤
        Fintype.card (Fin n → Priority n) * Fintype.card (Priority n) := by
      calc
        (2 * (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card) *
            Fintype.card (Priority n)
          = 2 * ((Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card *
              Fintype.card (Priority n)) := by rw [Nat.mul_assoc]
        _ ≤ 2 * ((n * n) * Fintype.card (Fin n → Priority n)) :=
            Nat.mul_le_mul_left 2 nonInjective_card_mul_le
        _ = (2 * (n * n)) * Fintype.card (Fin n → Priority n) := by ring
        _ ≤ Fintype.card (Priority n) * Fintype.card (Fin n → Priority n) :=
            Nat.mul_le_mul_right _ h2n2
        _ = Fintype.card (Fin n → Priority n) * Fintype.card (Priority n) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hQ_pos
  have hpart :
      (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = true)).card +
      (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = false)).card =
      Fintype.card (Fin n → Priority n) := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hsum :
        (∑ p : Fin n → Priority n,
          ((if isInjectivePrio p = true then 1 else 0) +
           (if isInjectivePrio p = false then 1 else 0))) =
        ∑ _p : Fin n → Priority n, (1 : Nat) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      cases isInjectivePrio p <;> rfl
    rw [hsum]
    simp [Finset.sum_const]
  omega

private def swapFin {n : Nat} (u w x : Fin n) : Fin n :=
  if x = u then w else if x = w then u else x

private lemma swapFin_involutive {n : Nat} (u w : Fin n) :
    Function.Involutive (swapFin u w) := by
  intro x
  unfold swapFin
  by_cases hxu : x = u
  · subst hxu
    rw [ite_eq_left rfl]
    by_cases hwu : w = x
    · subst hwu
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hwu, ite_eq_left rfl]
  · rw [ite_eq_right hxu]
    by_cases hxw : x = w
    · subst hxw
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hxw, ite_eq_right hxu, ite_eq_right hxw]

private lemma swapFin_right {n : Nat} (u w : Fin n) : swapFin u w w = u := by
  unfold swapFin
  by_cases hwu : w = u
  · subst hwu
    rw [ite_eq_left rfl]
  · rw [ite_eq_right hwu, ite_eq_left rfl]

private lemma swapFin_mem {n : Nat} {S : Finset (Fin n)} {u w x : Fin n}
    (huS : u ∈ S) (hwS : w ∈ S) (hxS : x ∈ S) :
    swapFin u w x ∈ S := by
  unfold swapFin
  split_ifs <;> assumption

private def swapCoord {n : Nat} (u w : Fin n) (p : Fin n → Priority n) :
    Fin n → Priority n :=
  fun x => p (swapFin u w x)

private lemma swapCoord_involutive {n : Nat} (u w : Fin n) :
    Function.Involutive (swapCoord u w) := by
  intro p
  funext x
  simp [swapCoord, swapFin_involutive u w x]

private lemma swapCoord_preserves_inj_strictTop {n : Nat} {S : Finset (Fin n)}
    {u w : Fin n} (huS : u ∈ S) (hwS : w ∈ S) {p : Fin n → Priority n}
    (hinj : isInjectivePrio p = true) (htop : isStrictTop S u p = true) :
    isInjectivePrio (swapCoord u w p) = true ∧ isStrictTop S w (swapCoord u w p) = true := by
  have hp : ∀ a b : Fin n, p a = p b → a = b := of_decide_eq_true hinj
  have hmax : ∀ x : Fin n, x ∈ S → x ≠ u → p x < p u := of_decide_eq_true htop
  constructor
  · apply decide_eq_true
    intro a b hab
    exact (swapFin_involutive u w).injective (hp _ _ hab)
  · apply decide_eq_true
    intro x hxS hxw
    change p (swapFin u w x) < p (swapFin u w w)
    rw [swapFin_right u w]
    have hx'S : swapFin u w x ∈ S := swapFin_mem huS hwS hxS
    have hx'ne : swapFin u w x ≠ u := by
      intro heq
      have : swapFin u w x = swapFin u w w := heq.trans (swapFin_right u w).symm
      exact hxw ((swapFin_involutive u w).injective this)
    exact hmax (swapFin u w x) hx'S hx'ne

private lemma card_inj_strictTop_eq {n : Nat} {S : Finset (Fin n)}
    {u w : Fin n} (huS : u ∈ S) (hwS : w ∈ S) :
    (Finset.univ.filter (fun p : Fin n → Priority n =>
      isInjectivePrio p = true ∧ isStrictTop S u p = true)).card =
    (Finset.univ.filter (fun p : Fin n → Priority n =>
      isInjectivePrio p = true ∧ isStrictTop S w p = true)).card := by
  refine card_eq_of_involution (swapCoord u w) (swapCoord_involutive u w) ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact swapCoord_preserves_inj_strictTop huS hwS hp.1 hp.2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hswap : swapCoord u w p = swapCoord w u p := by
      funext x
      simp only [swapCoord, swapFin]
      by_cases hxu : x = u
      · subst hxu
        by_cases hxw : x = w
        · subst hxw; simp
        · simp [hxw]
      · by_cases hxw : x = w
        · subst hxw; simp [hxu]
        · simp [hxu, hxw]
    rw [hswap]
    exact swapCoord_preserves_inj_strictTop hwS huS hp.1 hp.2

private lemma card_inj_eq_sum_strictTop {n : Nat} {S : Finset (Fin n)} (hS : S.Nonempty) :
    (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = true)).card =
      ∑ w ∈ S, (Finset.univ.filter (fun p : Fin n → Priority n =>
        isInjectivePrio p = true ∧ isStrictTop S w p = true)).card := by
  rw [Finset.card_filter]
  have hrhs :
      (∑ w ∈ S, (Finset.univ.filter (fun p : Fin n → Priority n =>
        isInjectivePrio p = true ∧ isStrictTop S w p = true)).card) =
      ∑ p : Fin n → Priority n, ∑ w ∈ S,
        if isInjectivePrio p = true ∧ isStrictTop S w p = true then 1 else 0 := by
    calc
      (∑ w ∈ S, (Finset.univ.filter (fun p : Fin n → Priority n =>
        isInjectivePrio p = true ∧ isStrictTop S w p = true)).card)
        = ∑ w ∈ S, ∑ p : Fin n → Priority n,
            if isInjectivePrio p = true ∧ isStrictTop S w p = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
      _ = ∑ p : Fin n → Priority n, ∑ w ∈ S,
            if isInjectivePrio p = true ∧ isStrictTop S w p = true then 1 else 0 :=
          Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hinj : isInjectivePrio p = true
  · rw [ite_eq_left hinj]
    have hp : ∀ a b : Fin n, p a = p b → a = b := of_decide_eq_true hinj
    obtain ⟨u₀, hu₀S, hmax⟩ := Finset.exists_max_image S p hS
    have htop₀ : isStrictTop S u₀ p = true := by
      apply decide_eq_true
      intro x hxS hxu
      exact lt_of_le_of_ne (hmax x hxS) (fun heq => hxu (hp x u₀ heq))
    symm
    rw [Finset.sum_eq_single u₀]
    · simp [hinj, htop₀]
    · intro w hwS hwu
      have hfalse : isStrictTop S w p ≠ true := by
        intro htopW
        have h1 : p u₀ < p w := of_decide_eq_true htopW u₀ hu₀S (Ne.symm hwu)
        have h2 : p w < p u₀ := of_decide_eq_true htop₀ w hwS hwu
        exact lt_asymm h1 h2
      simp [hfalse]
    · intro hnot
      exact absurd hu₀S hnot
  · rw [ite_eq_right hinj]
    symm
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [hinj]

private lemma two_mul_card_mul_strictTop_ge {n : Nat} (hn : 2 ≤ n)
    (S : Finset (Fin n)) {u : Fin n} (huS : u ∈ S) :
    Fintype.card (Fin n → Priority n) ≤
      2 * S.card *
        (Finset.univ.filter (fun p : Fin n → Priority n => isStrictTop S u p = true)).card := by
  have hpart :
      (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = true)).card =
      S.card * (Finset.univ.filter (fun p : Fin n → Priority n =>
        isInjectivePrio p = true ∧ isStrictTop S u p = true)).card := by
    rw [card_inj_eq_sum_strictTop ⟨u, huS⟩]
    have hconst :
        (∑ w ∈ S, (Finset.univ.filter (fun p : Fin n → Priority n =>
          isInjectivePrio p = true ∧ isStrictTop S w p = true)).card) =
        ∑ _w ∈ S, (Finset.univ.filter (fun p : Fin n → Priority n =>
          isInjectivePrio p = true ∧ isStrictTop S u p = true)).card := by
      refine Finset.sum_congr rfl fun w hwS => ?_
      exact (card_inj_strictTop_eq huS hwS).symm
    rw [hconst, Finset.sum_const, smul_eq_mul]
  have hsub :
      (Finset.univ.filter (fun p : Fin n → Priority n =>
        isInjectivePrio p = true ∧ isStrictTop S u p = true)).card ≤
      (Finset.univ.filter (fun p : Fin n → Priority n => isStrictTop S u p = true)).card := by
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  calc
    Fintype.card (Fin n → Priority n)
      ≤ 2 * (Finset.univ.filter (fun p : Fin n → Priority n => isInjectivePrio p = true)).card :=
        two_mul_injective_card_ge hn
    _ = 2 * (S.card * (Finset.univ.filter (fun p : Fin n → Priority n =>
          isInjectivePrio p = true ∧ isStrictTop S u p = true)).card) := by rw [hpart]
    _ = 2 * S.card * (Finset.univ.filter (fun p : Fin n → Priority n =>
          isInjectivePrio p = true ∧ isStrictTop S u p = true)).card := by rw [Nat.mul_assoc]
    _ ≤ 2 * S.card *
          (Finset.univ.filter (fun p : Fin n → Priority n => isStrictTop S u p = true)).card :=
        Nat.mul_le_mul_left _ hsub

private lemma strictTop_expected_ge {n : Nat} (hn : 2 ≤ n)
    (S : Finset (Fin n)) {u : Fin n} (huS : u ∈ S) {D : Nat} (hSD : S.card ≤ D) :
    (1 : ℝ) / (2 * (D : ℝ)) ≤
      expectedOnePhase (fun p : Fin n → Priority n => if isStrictTop S u p = true then 1 else 0) := by
  have : Nonempty (Priority n) := priority_nonempty n
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hSpos hSD)
  have h2Dpos : (0 : ℝ) < 2 * (D : ℝ) := by linarith
  have hTotPos : (0 : ℝ) < (Fintype.card (Fin n → Priority n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hNat :
      Fintype.card (Fin n → Priority n) ≤
        2 * D * (Finset.univ.filter (fun p : Fin n → Priority n => isStrictTop S u p = true)).card :=
    le_trans (two_mul_card_mul_strictTop_ge hn S huS)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hSD))
  have hReal :
      (Fintype.card (Fin n → Priority n) : ℝ) ≤
        2 * (D : ℝ) *
          ((Finset.univ.filter (fun p : Fin n → Priority n => isStrictTop S u p = true)).card : ℝ) := by
    exact_mod_cast hNat
  have hsum :
      (∑ p : Fin n → Priority n, if isStrictTop S u p = true then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun p : Fin n → Priority n => isStrictTop S u p = true)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  unfold expectedOnePhase
  rw [hsum]
  refine div_le_div_of_mul_le h2Dpos hTotPos ?_
  linarith

/-! ## One-Phase Edge Contraction -/

private lemma nextActive_false_of_strictTop {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (active : Fin n → Bool)
    (prio : Fin n → Priority n) {v u : Fin n}
    (hvu : u ∈ activeNeighbors edge active v)
    (htop : isStrictTop (pairNeighborhood edge active v u) u prio = true) :
    nextActive edge active prio v = false := by
  have hrem_vu : remainingEdge edge active v u = true :=
    (mem_activeNeighbors edge active v u).mp hvu
  have ⟨_, hAu, _⟩ := (remainingEdge_eq_true_iff edge active v u).mp hrem_vu
  have hmax : ∀ x : Fin n, x ∈ pairNeighborhood edge active v u → x ≠ u → prio x < prio u :=
    of_decide_eq_true htop
  have hWu : phaseWinner edge active prio u = true := by
    rw [phaseWinner_eq_true_iff_remainingEdge]
    refine ⟨hAu, fun w hrem_uw => ?_⟩
    have hwS : w ∈ pairNeighborhood edge active v u :=
      Finset.mem_union_right _ ((mem_activeNeighbors edge active u w).mpr hrem_uw)
    have hwu : w ≠ u := by
      intro heq
      subst heq
      rw [(remainingEdge_undirectedLoopless hG active).loopless w] at hrem_uw
      exact Bool.noConfusion hrem_uw
    exact hmax w hwS hwu
  have hLv : phaseLoser edge active prio v = true :=
    (phaseLoser_eq_true_iff_remainingEdge edge active prio v).mpr ⟨u, hrem_vu, hWu⟩
  cases hnext : nextActive edge active prio v with
  | false => rfl
  | true =>
    have hLfalse := ((nextActive_eq_true_iff edge active prio v).mp hnext).2.2
    rw [hLv] at hLfalse
    exact Bool.noConfusion hLfalse

private lemma strictTop_pairNeighborhood_disjoint {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) {v u₁ u₂ : Fin n}
    (hu₁ : u₁ ∈ activeNeighbors edge active v)
    (hu₂ : u₂ ∈ activeNeighbors edge active v)
    (hne : u₁ ≠ u₂)
    (htop₁ : isStrictTop (pairNeighborhood edge active v u₁) u₁ prio = true)
    (htop₂ : isStrictTop (pairNeighborhood edge active v u₂) u₂ prio = true) :
    False := by
  have h1 : prio u₂ < prio u₁ :=
    of_decide_eq_true htop₁ u₂ (Finset.mem_union_left _ hu₂) (Ne.symm hne)
  have h2 : prio u₁ < prio u₂ :=
    of_decide_eq_true htop₂ u₁ (Finset.mem_union_left _ hu₁) hne
  exact lt_asymm h1 h2

private lemma sum_strictTop_le_withdrawn {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (active : Fin n → Bool)
    (prio : Fin n → Priority n) (v : Fin n) :
    (∑ u ∈ activeNeighbors edge active v,
      if isStrictTop (pairNeighborhood edge active v u) u prio = true then (1 : ℝ) else 0) ≤
    if nextActive edge active prio v = false then (1 : ℝ) else 0 := by
  by_cases hex : ∃ u ∈ activeNeighbors edge active v,
      isStrictTop (pairNeighborhood edge active v u) u prio = true
  · rcases hex with ⟨u₀, hu₀, htop₀⟩
    have hv : nextActive edge active prio v = false :=
      nextActive_false_of_strictTop hG active prio hu₀ htop₀
    rw [ite_eq_left hv]
    rw [Finset.sum_eq_single u₀]
    · simp [htop₀]
    · intro u hu hne
      have hfalse : isStrictTop (pairNeighborhood edge active v u) u prio ≠ true :=
        fun htop => strictTop_pairNeighborhood_disjoint edge active prio hu₀ hu (Ne.symm hne) htop₀ htop
      simp [hfalse]
    · intro hnot
      exact absurd hu₀ hnot
  · push Not at hex
    have hzero :
        (∑ u ∈ activeNeighbors edge active v,
          if isStrictTop (pairNeighborhood edge active v u) u prio = true then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      simp [hex u hu]
    rw [hzero]
    split_ifs <;> norm_num

private lemma sum_withdrawn_degree_le_removedEdgeCount {n : Nat}
    (edge : Fin n → Fin n → Bool) (active : Fin n → Bool) (prio : Fin n → Priority n) :
    (∑ v : Fin n,
      if nextActive edge active prio v = false then activeDegree edge active v else 0) ≤
    removedEdgeCount edge active prio := by
  unfold removedEdgeCount
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : nextActive edge active prio v = false
  · rw [ite_eq_left hv, activeDegree, activeNeighbors, Finset.card_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hrem : remainingEdge edge active v w = true
    · have hnext : remainingEdge edge (nextActive edge active prio) v w = false := by
        unfold remainingEdge
        rw [hv]
        rfl
      simp [hrem, hnext]
    · simp [hrem]
  · rw [ite_eq_right hv]
    exact Nat.zero_le _

private lemma remainingEdgeCount_nextActive_add_removed {n : Nat}
    (edge : Fin n → Fin n → Bool) (active : Fin n → Bool) (prio : Fin n → Priority n) :
    remainingEdgeCount edge (nextActive edge active prio) +
      removedEdgeCount edge active prio =
    remainingEdgeCount edge active := by
  unfold remainingEdgeCount removedEdgeCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hrem : remainingEdge edge active u v with
  | false =>
    have hnext : remainingEdge edge (nextActive edge active prio) u v = false := by
      cases h2 : remainingEdge edge (nextActive edge active prio) u v with
      | false => rfl
      | true =>
        have h1 := ((remainingEdge_nextActive_eq_true_iff edge active prio u v).mp h2).1
        rw [hrem] at h1
        exact Bool.noConfusion h1
    simp [hnext]
  | true =>
    cases hnext : remainingEdge edge (nextActive edge active prio) u v <;> simp

/-- Uniform one-phase expected edge contraction on the actual strict finite-priority phase.
Every priority draw in `Fin n → Priority n` is sampled uniformly and independently (preserving ties),
and the expected number of remaining directed edges contracts by at least a constant factor `3 / 4`. -/
theorem expected_remaining_edges_contract {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (active : Fin n → Bool) :
    expectedOnePhase (fun prio =>
      (remainingEdgeCount edge (nextActive edge active prio) : ℝ)) ≤
    (3 / 4 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
  by_cases hM : remainingEdgeCount edge active = 0
  · have hzero : ∀ prio : Fin n → Priority n,
        (remainingEdgeCount edge (nextActive edge active prio) : ℝ) = 0 := by
      intro prio
      have hadd := remainingEdgeCount_nextActive_add_removed edge active prio
      have hrem0 : remainingEdgeCount edge (nextActive edge active prio) = 0 := by omega
      simp [hrem0]
    have hfun : (fun prio : Fin n → Priority n =>
        (remainingEdgeCount edge (nextActive edge active prio) : ℝ)) = fun _ => 0 :=
      funext hzero
    rw [hfun, expectedOnePhase_const, hM]
    norm_num
  · have hMpos : 0 < remainingEdgeCount edge active := Nat.pos_of_ne_zero hM
    have hn : 2 ≤ n := two_le_of_remainingEdgeCount_pos hG hMpos
    let T : ℝ :=
      ∑ v : Fin n, ∑ u ∈ activeNeighbors edge active v,
        (activeDegree edge active v : ℝ) /
          (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
    have hT1 :
        T = ∑ v : Fin n, ∑ u : Fin n,
          if remainingEdge edge active v u = true then
            (activeDegree edge active v : ℝ) /
              (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [activeNeighbors, Finset.sum_filter]
    have hT2 :
        T = ∑ v : Fin n, ∑ u : Fin n,
          if remainingEdge edge active v u = true then
            (activeDegree edge active u : ℝ) /
              (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
          else 0 := by
      rw [hT1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [(remainingEdge_undirectedLoopless hG active).symm u v,
        add_comm (activeDegree edge active u : ℝ)]
    have hT_eq : T = (1 / 4 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
      have hTadd : T + T = (1 / 2 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
        calc
          T + T =
              (∑ v : Fin n, ∑ u : Fin n,
                if remainingEdge edge active v u = true then
                  (activeDegree edge active v : ℝ) /
                    (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
                else 0) +
              (∑ v : Fin n, ∑ u : Fin n,
                if remainingEdge edge active v u = true then
                  (activeDegree edge active u : ℝ) /
                    (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
                else 0) := by rw [← hT1, ← hT2]
          _ = ∑ v : Fin n, ∑ u : Fin n,
                if remainingEdge edge active v u = true then (1 / 2 : ℝ) else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hvu : remainingEdge edge active v u = true
              · rw [ite_eq_left hvu, ite_eq_left hvu, ite_eq_left hvu, ← add_div]
                have hdv : 0 < activeDegree edge active v :=
                  Finset.card_pos.mpr ⟨u, (mem_activeNeighbors edge active v u).mpr hvu⟩
                have hsum_pos :
                    (0 : ℝ) < (activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ) := by
                  have h1 : (0 : ℝ) < (activeDegree edge active v : ℝ) := Nat.cast_pos.mpr hdv
                  have h2 : (0 : ℝ) ≤ (activeDegree edge active u : ℝ) := Nat.cast_nonneg _
                  linarith
                have hmul := div_mul_self_of_ne_zero
                  (a := (activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ))
                  (b := 2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
                  (by linarith)
                nlinarith
              · rw [ite_eq_right hvu, ite_eq_right hvu, ite_eq_right hvu, add_zero]
          _ = (1 / 2 : ℝ) * (remainingEdgeCount edge active : ℝ) := by
              unfold remainingEdgeCount
              rw [Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hvu : remainingEdge edge active v u = true <;> simp [hvu]
      linarith
    have hT_le_removed :
        T ≤ expectedOnePhase (fun prio => (removedEdgeCount edge active prio : ℝ)) := by
      have hstep1 :
          T ≤ ∑ v : Fin n, ∑ u ∈ activeNeighbors edge active v,
            (activeDegree edge active v : ℝ) *
              expectedOnePhase (fun prio =>
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u hu => ?_
        have huS : u ∈ pairNeighborhood edge active v u := Finset.mem_union_left _ hu
        have hSD : (pairNeighborhood edge active v u).card ≤
            activeDegree edge active v + activeDegree edge active u :=
          Finset.card_union_le _ _
        have hprob := strictTop_expected_ge hn (pairNeighborhood edge active v u) huS hSD
        rw [Nat.cast_add] at hprob
        have hdv_nonneg : (0 : ℝ) ≤ (activeDegree edge active v : ℝ) := Nat.cast_nonneg _
        calc
          (activeDegree edge active v : ℝ) /
              (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))
            = (activeDegree edge active v : ℝ) *
                ((1 : ℝ) /
                  (2 * ((activeDegree edge active v : ℝ) + (activeDegree edge active u : ℝ)))) := by
                rw [mul_one_div]
          _ ≤ (activeDegree edge active v : ℝ) *
                expectedOnePhase (fun prio =>
                  if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) :=
                mul_le_mul_of_nonneg_left hprob hdv_nonneg
      have hstep2 :
          (∑ v : Fin n, ∑ u ∈ activeNeighbors edge active v,
            (activeDegree edge active v : ℝ) *
              expectedOnePhase (fun prio =>
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0)) =
          expectedOnePhase (fun prio =>
            ∑ v : Fin n, (activeDegree edge active v : ℝ) *
              ∑ u ∈ activeNeighbors edge active v,
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) := by
        rw [expectedOnePhase_finset_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [expectedOnePhase_mul_left, expectedOnePhase_finset_sum, Finset.mul_sum]
      have hstep3 :
          expectedOnePhase (fun prio =>
            ∑ v : Fin n, (activeDegree edge active v : ℝ) *
              ∑ u ∈ activeNeighbors edge active v,
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0) ≤
          expectedOnePhase (fun prio => (removedEdgeCount edge active prio : ℝ)) := by
        refine expectedOnePhase_mono fun prio => ?_
        calc
          (∑ v : Fin n, (activeDegree edge active v : ℝ) *
              ∑ u ∈ activeNeighbors edge active v,
                if isStrictTop (pairNeighborhood edge active v u) u prio = true then 1 else 0)
            ≤ ∑ v : Fin n, (activeDegree edge active v : ℝ) *
                (if nextActive edge active prio v = false then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun v _ => ?_
              exact mul_le_mul_of_nonneg_left
                (sum_strictTop_le_withdrawn hG active prio v) (Nat.cast_nonneg _)
          _ = ((∑ v : Fin n,
                if nextActive edge active prio v = false then activeDegree edge active v else 0 : Nat) : ℝ) := by
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              split_ifs <;> simp
          _ ≤ (removedEdgeCount edge active prio : ℝ) := by
              exact_mod_cast sum_withdrawn_degree_le_removedEdgeCount edge active prio
      exact le_trans hstep1 (by rw [hstep2]; exact hstep3)
    have hbal :
        expectedOnePhase (fun prio =>
            (remainingEdgeCount edge (nextActive edge active prio) : ℝ)) +
          expectedOnePhase (fun prio => (removedEdgeCount edge active prio : ℝ)) =
        (remainingEdgeCount edge active : ℝ) := by
      rw [← expectedOnePhase_add]
      have hfun :
          (fun prio : Fin n → Priority n =>
            (remainingEdgeCount edge (nextActive edge active prio) : ℝ) +
              (removedEdgeCount edge active prio : ℝ)) =
          fun _ => (remainingEdgeCount edge active : ℝ) := by
        funext prio
        exact_mod_cast remainingEdgeCount_nextActive_add_removed edge active prio
      rw [hfun, expectedOnePhase_const]
    linarith

/-! ## Infinite Product Sampling and Observable Completion -/

private abbrev PrioritySlice (n : ℕ) := Fin n → Priority n

/-- The finite uniform law jointly draws all priorities in one round. -/
noncomputable def uniformPrioritySlice (n : ℕ) : Measure (PrioritySlice n) :=
  Measure.uniformOfFinset Finset.univ

instance (n : ℕ) : IsProbabilityMeasure (uniformPrioritySlice n) := by
  constructor
  rw [uniformPrioritySlice, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp) (by simp)

/-- The uniform law for a single process priority. -/
noncomputable def uniformPriority (n : ℕ) : Measure (Priority n) :=
  Measure.uniformOfFinset Finset.univ

private instance (n : ℕ) : IsProbabilityMeasure (uniformPriority n) := by
  constructor
  rw [uniformPriority, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp) (by simp)

/-- The joint uniform law is the product of independent uniform local priorities. -/
theorem uniformPrioritySlice_eq_pi (n : ℕ) :
    uniformPrioritySlice n = Measure.pi (fun _ : Fin n => uniformPriority n) := by
  apply Measure.ext_of_singleton
  intro p
  rw [← Set.univ_pi_singleton p, Measure.pi_pi, Set.univ_pi_singleton]
  simp [uniformPrioritySlice, uniformPriority, ENNReal.inv_pow]

/-- The tape independently draws a uniform priority slice at each round. -/
noncomputable def uniformPriorityTape (n : ℕ) : Measure (Tape n) :=
  Measure.infinitePi fun _ : ℕ => uniformPrioritySlice n

instance (n : ℕ) : IsProbabilityMeasure (uniformPriorityTape n) := by
  unfold uniformPriorityTape
  infer_instance

private def sampledRounds (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun j => 3 * j)

@[simp] private theorem sampledRounds_succ (k : ℕ) :
    sampledRounds (k + 1) = insert (3 * k) (sampledRounds k) := by
  simp [sampledRounds, Finset.range_add_one]

private theorem current_not_sampledRounds (k : ℕ) : 3 * k ∉ sampledRounds k := by
  simp only [sampledRounds, Finset.mem_image, Finset.mem_range, not_exists]
  rintro j ⟨hj, h⟩
  omega

private theorem depends_on_sampledRounds {n : ℕ} (edge : Fin n → Fin n → Bool)
    (k : ℕ) {x y : Tape n} (h : ∀ i ∈ sampledRounds k, x i = y i) :
    activeAt edge x k = activeAt edge y k := by
  apply activeAt_congr_round1
  intro j hj
  exact h (3 * j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

private theorem measurable_sampledRounds {n : ℕ} {A : Type*} [MeasurableSpace A]
    (s : Finset ℕ) (f : Tape n → A)
    (hf : ∀ x y : Tape n, (∀ i ∈ s, x i = y i) → f x = f y) :
    Measurable[Filtration.piFinset s] f := by
  let z : Tape n := fun _ _ => defaultPriority n
  let g : (↑s → PrioritySlice n) → A := fun p => f (Function.updateFinset z s p)
  have hfactor : f = g ∘ s.restrict := by
    funext x
    apply hf
    intro i hi
    simp [Function.updateFinset, hi, Finset.restrict]
  have hr : Measurable[Filtration.piFinset s]
      (s.restrict : Tape n → (↑s → PrioritySlice n)) := measurable_iff_comap_le.mpr le_rfl
  rw [hfactor]
  exact (measurable_of_countable g).comp hr

private theorem integral_sampledRounds {n : ℕ} (s : Finset ℕ) (f : Tape n → ℝ≥0∞)
    (hf : ∀ x y : Tape n, (∀ i ∈ s, x i = y i) → f x = f y) (x : Tape n) :
    (∫⁻ y, f y ∂uniformPriorityTape n) =
      (∫⋯∫⁻_s, f ∂fun _ => uniformPrioritySlice n) x := by
  apply lintegral_infinitePi_of_piFinset
  exact measurable_sampledRounds s f hf

private theorem expected_weight_step {n : ℕ} (edge : Fin n → Fin n → Bool)
    (weight : (Fin n → Bool) → ℝ≥0∞) (q : ℝ≥0∞)
    (hcontract : ∀ a : Fin n → Bool,
      (∫⁻ p, weight (nextActive edge a p) ∂uniformPrioritySlice n) ≤ q * weight a)
    (k : ℕ) :
    (∫⁻ t, weight (activeAt edge t (k + 1)) ∂uniformPriorityTape n) ≤
      q * (∫⁻ t, weight (activeAt edge t k) ∂uniformPriorityTape n) := by
  let x : Tape n := fun _ _ => defaultPriority n
  let f (j : ℕ) (t : Tape n) := weight (activeAt edge t j)
  have hdep (j : ℕ) : ∀ y z : Tape n, (∀ i ∈ sampledRounds j, y i = z i) → f j y = f j z :=
    fun y z h => congrArg weight (depends_on_sampledRounds edge j h)
  change (∫⁻ t, f (k + 1) t ∂uniformPriorityTape n) ≤
    q * (∫⁻ t, f k t ∂uniformPriorityTape n)
  rw [integral_sampledRounds (sampledRounds (k + 1)) (f (k + 1)) (hdep _) x,
    integral_sampledRounds (sampledRounds k) (f k) (hdep _) x,
    sampledRounds_succ, lmarginal_insert' _ ((measurable_sampledRounds _ _ (hdep _)).mono
      (Filtration.piFinset.le _) le_rfl) (current_not_sampledRounds k)]
  change (∫⁻ y, (∫⁻ p, f (k + 1)
    (Function.update (Function.updateFinset x (sampledRounds k) y) (3 * k) p)
      ∂uniformPrioritySlice n) ∂Measure.pi (fun _ : sampledRounds k => uniformPrioritySlice n)) ≤
    q * (∫⁻ y, f k (Function.updateFinset x (sampledRounds k) y)
      ∂Measure.pi (fun _ : sampledRounds k => uniformPrioritySlice n))
  have hmeas : Measurable (fun y => f k (Function.updateFinset x (sampledRounds k) y)) :=
    measurable_of_countable _
  rw [← lintegral_const_mul _ hmeas]
  apply lintegral_mono
  intro y
  let t := Function.updateFinset x (sampledRounds k) y
  have hupdate (p : PrioritySlice n) : activeAt edge (Function.update t (3 * k) p) k =
      activeAt edge t k := by
    apply depends_on_sampledRounds
    intro i hi
    have hne : i ≠ 3 * k := fun he => current_not_sampledRounds k (he ▸ hi)
    simp [Function.update_of_ne hne]
  calc
    _ = ∫⁻ p, weight (nextActive edge (activeAt edge t k) p) ∂uniformPrioritySlice n := by
      apply lintegral_congr
      intro p
      change weight (nextActive edge (activeAt edge (Function.update t (3 * k) p) k)
        (Function.update t (3 * k) p (3 * k))) = _
      rw [hupdate, Function.update_self]
    _ ≤ _ := hcontract _

private theorem expected_weight_geometric {n : ℕ} (edge : Fin n → Fin n → Bool)
    (weight : (Fin n → Bool) → ℝ≥0∞) (q : ℝ≥0∞)
    (hcontract : ∀ a : Fin n → Bool,
      (∫⁻ p, weight (nextActive edge a p) ∂uniformPrioritySlice n) ≤ q * weight a)
    (k : ℕ) :
    (∫⁻ t, weight (activeAt edge t k) ∂uniformPriorityTape n) ≤
      weight (fun _ => true) * q ^ k := by
  induction k with
  | zero => simp [activeAt, phaseSpec, initSpec]
  | succ k ih =>
    calc
      _ ≤ q * (∫⁻ t, weight (activeAt edge t k) ∂uniformPriorityTape n) :=
        expected_weight_step edge weight q hcontract k
      _ ≤ q * (weight (fun _ => true) * q ^ k) := mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ]; ac_rfl

/-- Tapes with a process that still has no output at round `3 * k`. -/
def unfinishedAt {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ) : Set (Tape n) :=
  {t | ∃ v, decision edge t (3 * k) v = none}

private theorem measurable_unfinishedAt {n : ℕ} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (k : ℕ) : MeasurableSet (unfinishedAt edge k) := by
  have heq : unfinishedAt edge k = {t | ∃ v, activeAt edge t k v = true} := by
    ext t
    simp only [unfinishedAt, Set.mem_ofPred_eq, decision_boundary_eq_spec hG,
      specDecisionAt, activeAt, (phaseSpec_invariant hG t k).dec_none_iff_active]
  rw [heq]
  let f : Tape n → Bool := fun t => decide (∃ v, activeAt edge t k v = true)
  have hm : Measurable f :=
    (measurable_sampledRounds (sampledRounds k) f
      (fun _ _ h => by dsimp [f]; rw [depends_on_sampledRounds edge k h])).mono
      (Filtration.piFinset.le _) le_rfl
  have heq' : {t | ∃ v, activeAt edge t k v = true} = f ⁻¹' {true} := by
    ext t
    simp [f]
  rw [heq']
  exact hm (MeasurableSet.singleton true)

private theorem unfinished_probability_le_expected_edges {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) (k : ℕ) :
    uniformPriorityTape n (unfinishedAt edge (k + 1)) ≤
      ∫⁻ t, (remainingEdgeCount edge (activeAt edge t k) : ℝ≥0∞) ∂uniformPriorityTape n := by
  rw [← lintegral_indicator_one (measurable_unfinishedAt hG (k + 1))]
  apply lintegral_mono
  intro t
  by_cases ht : t ∈ unfinishedAt edge (k + 1)
  · rw [Set.indicator_of_mem ht]
    change (1 : ℝ≥0∞) ≤ ↑(remainingEdgeCount edge (activeAt edge t k))
    have hn : remainingEdgeCount edge (activeAt edge t k) ≠ 0 := by
      intro hz
      have h := (all_decided_of_remainingEdge_empty hG t k
        ((remainingEdgeCount_eq_zero_iff edge _).mp hz)).1
      obtain ⟨v, hv⟩ := ht
      have h' := h v
      simp [hv] at h'
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  · simp [Set.indicator_of_notMem ht]

private theorem priority_tail_sum_bound (m s : ℕ) (q : ℝ≥0∞)
    (hhalf : q ^ s ≤ (2 : ℝ≥0∞)⁻¹) (p : ℕ → ℝ≥0∞)
    (hunit : ∀ k, p k ≤ 1) (htail : ∀ k, p (k + 1) ≤ (m : ℝ≥0∞) * q ^ k) :
    ∑' k, p k ≤ (↑(s * Nat.clog 2 m + 1) : ℝ≥0∞) + (1 - q)⁻¹ := by
  let L := Nat.clog 2 m
  let K := s * L
  have hm : (m : ℝ≥0∞) ≤ 2 ^ L := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) m)
  have hlarge : (m : ℝ≥0∞) * q ^ K ≤ 1 := by
    rw [show K = s * L from rfl, pow_mul]
    calc
      (m : ℝ≥0∞) * (q ^ s) ^ L ≤ 2 ^ L * ((2 : ℝ≥0∞)⁻¹) ^ L :=
        mul_le_mul' hm (pow_le_pow_left' hhalf _)
      _ = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hfin : ∑ k ∈ Finset.range (K + 1), p k ≤ (↑(K + 1) : ℝ≥0∞) := by
    simpa using (Finset.sum_le_sum fun k (_ : k ∈ Finset.range (K + 1)) => hunit k)
  have hinf : ∑' k : ℕ, p (k + (K + 1)) ≤ (1 - q)⁻¹ := by
    rw [← ENNReal.tsum_geometric]
    apply tsum_le_tsum
    intro k
    change p (k + (K + 1)) ≤ q ^ k
    rw [← Nat.add_assoc]
    calc
      p (k + K + 1) ≤ (m : ℝ≥0∞) * q ^ (k + K) := htail (k + K)
      _ = ((m : ℝ≥0∞) * q ^ K) * q ^ k := by rw [pow_add]; ac_rfl
      _ ≤ q ^ k := by simpa using mul_le_mul' hlarge (le_refl (q ^ k))
  rw [← (CompleteLattice.summable (f := fun k : ℕ => p (k + (K + 1)))).sum_add_tsum_nat_add' (k := K + 1)]
  exact add_le_add hfin hinf

/-- The number of synchronous rounds until every process has decided, with infinite
cost for a tape that leaves some process undecided forever. Each unfinished boundary
starts three additional rounds, since decisions only change at the next boundary. -/
noncomputable def terminationRounds {n : ℕ} (edge : Fin n → Fin n → Bool)
    (t : Tape n) : ℝ≥0∞ :=
  3 * ∑' k, (unfinishedAt edge k).indicator (fun _ => 1) t

theorem terminationRounds_eq_first_finish {n : ℕ} {edge : Fin n → Fin n → Bool}
    (t : Tape n) (k : ℕ) (hfinish : ∀ v, decision edge t (3 * k) v ≠ none)
    (hfirst : ∀ j < k, ∃ v, decision edge t (3 * j) v = none) :
    terminationRounds edge t = 3 * (k : ℝ≥0∞) := by
  have hafter (j : ℕ) (hj : k ≤ j) : t ∉ unfinishedAt edge j := by
    rintro ⟨v, hv⟩
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hfinish v)
    have hp := decision_persistent edge t (by omega : 3 * k ≤ 3 * j) v b hb
    simp [hp] at hv
  unfold terminationRounds
  congr 1
  rw [tsum_eq_sum (s := Finset.range k)]
  · calc
      _ = ∑ _j ∈ Finset.range k, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Set.indicator_of_mem (hfirst j (Finset.mem_range.mp hj)) _
      _ = _ := by simp
  · intro j hj
    exact Set.indicator_of_notMem (hafter j (by simpa using hj)) _

theorem terminationRounds_eq_top_of_no_finish {n : ℕ}
    {edge : Fin n → Fin n → Bool} (t : Tape n)
    (h : ∀ k, ∃ v, decision edge t (3 * k) v = none) : terminationRounds edge t = ⊤ := by
  unfold terminationRounds
  have heq : (fun k => (unfinishedAt edge k).indicator (fun _ => (1 : ℝ≥0∞)) t) =
      (fun _ : ℕ => 1) := by
    funext k
    exact Set.indicator_of_mem (h k) _
  rw [heq, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  simp

private theorem expected_rounds_eq_tail_sum {n : ℕ} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) :
    (∫⁻ t, terminationRounds edge t ∂uniformPriorityTape n) =
      3 * ∑' k, uniformPriorityTape n (unfinishedAt edge k) := by
  have hmeas (k : ℕ) : Measurable ((unfinishedAt edge k).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurable_unfinishedAt hG k)
  simp only [terminationRounds]
  rw [lintegral_const_mul _ (Measurable.tsum hmeas),
    lintegral_tsum (fun k => (hmeas k).aemeasurable)]
  congr 1
  apply tsum_congr
  intro k
  exact lintegral_indicator_one (measurable_unfinishedAt hG k)

private theorem succeeds_almost_surely_of_tail {n : ℕ} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (q : ℝ≥0∞) (hq : q < 1) (m : ℕ)
    (htail : ∀ k, uniformPriorityTape n (unfinishedAt edge (k + 1)) ≤ (m : ℝ≥0∞) * q ^ k) :
    ∀ᵐ t ∂uniformPriorityTape n, ∃ k,
      (∀ v, decision edge t (3 * k) v ≠ none) ∧
      IsMaximalIndependentSet edge (selectedAt edge t (3 * k)) := by
  have hz : (uniformPriorityTape n)
      {t | ¬ ∃ k, ∀ v, decision edge t (3 * k) v ≠ none} = 0 := by
    let B : Set (Tape n) := {t | ¬ ∃ k, ∀ v, decision edge t (3 * k) v ≠ none}
    have hb (k : ℕ) : B ⊆ unfinishedAt edge (k + 1) := by
      intro t ht
      simp only [B, Set.mem_ofPred_eq] at ht
      simp only [unfinishedAt, Set.mem_ofPred_eq]
      push Not at ht
      exact ht (k + 1)
    apply le_antisymm _ bot_le
    have hlim : Filter.Tendsto (fun k : ℕ => (m : ℝ≥0∞) * q ^ k)
        Filter.atTop (nhds 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
        (a := (m : ℝ≥0∞)) (Or.inr (by simp))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun k => (measure_mono (hb k)).trans (htail k))
  filter_upwards [ae_iff.mpr hz] with t ht
  obtain ⟨k, hk⟩ := ht
  exact ⟨k, hk, decision_boundary_maximal_independent_of_ne_none hG t k hk⟩

private theorem clog_square_le (n : ℕ) : Nat.clog 2 (n * n) ≤ 2 * Nat.clog 2 n := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm 2, pow_mul, pow_two]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) n) (Nat.le_pow_clog (by decide) n)

/-- A single phase leaves at most this fraction of the directed edges in expectation. -/
noncomputable def edgeContractionFactor : ℝ≥0∞ := ((3 / 4 : ℝ≥0) : ℝ≥0∞)

private theorem decay_lt_one : edgeContractionFactor < 1 := by
  unfold edgeContractionFactor
  exact_mod_cast (show (3 / 4 : ℝ≥0) < 1 by norm_num)

private theorem decay_block : edgeContractionFactor ^ 3 ≤ (2 : ℝ≥0∞)⁻¹ := by
  unfold edgeContractionFactor
  have h : ((3 / 4 : ℝ≥0) ^ 3) ≤ (2 : ℝ≥0)⁻¹ := by
    exact_mod_cast (show (3 / 4 : ℝ) ^ 3 ≤ (2 : ℝ)⁻¹ by norm_num)
  rw [← ENNReal.coe_pow]
  simpa using ENNReal.coe_le_coe.mpr h

private theorem decay_tail_total : (1 - edgeContractionFactor)⁻¹ = 4 := by
  unfold edgeContractionFactor
  have hle : (3 / 4 : ℝ≥0) ≤ 1 := by
    exact_mod_cast (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  have hsub : (1 : ℝ≥0) - 3 / 4 = 4⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_sub hle]
    norm_num
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hsub, ENNReal.coe_inv, inv_inv]
  all_goals norm_num

private theorem geometric_tail_of_contraction {n : ℕ} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    (hcontract : ∀ a : Fin n → Bool,
      (∫⁻ p, (remainingEdgeCount edge (nextActive edge a p) : ℝ≥0∞) ∂uniformPrioritySlice n) ≤
        edgeContractionFactor * (remainingEdgeCount edge a : ℝ≥0∞))
    (k : ℕ) :
    uniformPriorityTape n (unfinishedAt edge (k + 1)) ≤ (↑(n * n) : ℝ≥0∞) * edgeContractionFactor ^ k :=
  (unfinished_probability_le_expected_edges hG k).trans
    ((expected_weight_geometric edge (fun a => remainingEdgeCount edge a) edgeContractionFactor hcontract k).trans
      (mul_le_mul' (by exact_mod_cast remainingEdgeCount_le_sq edge (fun _ => true)) le_rfl))

private theorem expected_rounds_log_of_tail {n : ℕ} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    (htail : ∀ k, uniformPriorityTape n (unfinishedAt edge (k + 1)) ≤ (↑(n * n) : ℝ≥0∞) * edgeContractionFactor ^ k) :
    (∫⁻ t, terminationRounds edge t ∂uniformPriorityTape n) ≤
      3 * ((↑(6 * Nat.clog 2 n + 1) : ℝ≥0∞) + 4) := by
  rw [expected_rounds_eq_tail_sum hG]
  apply mul_le_mul' le_rfl
  have h := priority_tail_sum_bound (n * n) 3 edgeContractionFactor decay_block
    (fun k => uniformPriorityTape n (unfinishedAt edge k)) (fun _ => prob_le_one) htail
  rw [decay_tail_total] at h
  apply h.trans
  refine add_le_add ?_ le_rfl
  exact_mod_cast (show 3 * Nat.clog 2 (n * n) + 1 ≤ 6 * Nat.clog 2 n + 1 by
    have := clog_square_le n
    omega)

private theorem lintegral_edgeCount_eq_ofReal {n : ℕ} (f : PrioritySlice n → ℕ) :
    (∫⁻ p, (f p : ℝ≥0∞) ∂uniformPrioritySlice n) =
      ENNReal.ofReal (expectedOnePhase (fun p => f p)) := by
  have : Nonempty (Priority n) := priority_nonempty n
  have hpos : (0 : ℝ) < Fintype.card (PrioritySlice n) := by positivity
  rw [lintegral_fintype, expectedOnePhase, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  simp only [uniformPrioritySlice, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ,
    ite_true, Finset.card_univ, ENNReal.ofReal_natCast, Finset.sum_mul, div_eq_mul_inv]

/-- The finite contraction lifted to the one-round slice of the independent tape law. -/
theorem expected_remaining_edges_contract_measure {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) (a : Fin n → Bool) :
    (∫⁻ p, (remainingEdgeCount edge (nextActive edge a p) : ℝ≥0∞) ∂uniformPrioritySlice n) ≤
      edgeContractionFactor * (remainingEdgeCount edge a : ℝ≥0∞) := by
  rw [lintegral_edgeCount_eq_ofReal]
  have h := ENNReal.ofReal_le_ofReal (expected_remaining_edges_contract hG a)
  rw [ENNReal.ofReal_mul (by norm_num)] at h
  have hcoef : ENNReal.ofReal (3 / 4) = edgeContractionFactor := by
    unfold ENNReal.ofReal edgeContractionFactor
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  simpa only [hcoef, ENNReal.ofReal_natCast] using h

/-- After one last phase for isolated survivors, the chance of an unfinished run
is bounded by a geometrically decreasing multiple of the square of the roster size. -/
theorem undecided_probability_bound {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) (k : ℕ) :
    uniformPriorityTape n (unfinishedAt edge (k + 1)) ≤ (↑(n * n) : ℝ≥0∞) * edgeContractionFactor ^ k :=
  geometric_tail_of_contraction hG (expected_remaining_edges_contract_measure hG) k

/-- With independent uniform finite priorities, almost every tape eventually
produces decisions at all nodes and a maximal independent set. -/
theorem almost_sure_maximal_independent_set {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) :
    ∀ᵐ t ∂uniformPriorityTape n, ∃ k,
      (∀ v, decision edge t (3 * k) v ≠ none) ∧
      IsMaximalIndependentSet edge (selectedAt edge t (3 * k)) :=
  succeeds_almost_surely_of_tail hG edgeContractionFactor decay_lt_one (n * n)
    (undecided_probability_bound hG)

/-- Expected physical rounds are at most `3 * (6 * ⌈log₂ n⌉ + 5)`. -/
theorem expected_rounds_log_bound {n : ℕ}
    {edge : Fin n → Fin n → Bool} (hG : UndirectedLoopless edge) :
    (∫⁻ t, terminationRounds edge t ∂uniformPriorityTape n) ≤
      3 * ((↑(6 * Nat.clog 2 n + 1) : ℝ≥0∞) + 4) :=
  expected_rounds_log_of_tail hG (undecided_probability_bound hG)

end DistributedAlgorithms.SyncLubyMIS

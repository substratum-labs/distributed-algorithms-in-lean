import DistributedAlgorithms.NetworkCoordination
import DistributedAlgorithms.CausalClipping
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Probabilistic Coordination Tradeoffs over Arbitrary Tape Spaces

This module formalizes fixed-horizon Boolean-input coordination experiments over an
arbitrary measurable tape space `(Ω, μ)` with a probability law `[IsProbabilityMeasure μ]`.
The private Boolean input vector and receive-omission `Mask n` are fixed outside `Ω`,
and each tape `ω : Ω` selects a deterministic protocol and local terminal decision rule.

Reusing the deterministic prefix-edit lemmas `first_edit`, `second_edit`,
`Coordination.blocked_locality`, and `Coordination.mask_prefix` tape-by-tape, we establish
fixed-world tradeoffs between the probability of unanimous `true` output on the reliable
all-one run and any uniform upper bound `ε : ℝ≥0∞` on the actual disagreement probability
across fixed worlds `(input, mask)`:
* `weak_tradeoff`: at most `((e.horizon + 1 : Nat) : ℝ≥0∞) * ε` under pointwise all-zero
  validity;
* `veto_tradeoff`: at most `(e.horizon : ℝ≥0∞) * ε` under pointwise veto validity.
-/

universe u

namespace DistributedAlgorithms.CoordinationProbability
open DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission
open DistributedAlgorithms.NetworkCoordination
open MeasureTheory
open scoped ENNReal

variable {n : Nat} {Ω : Type u} [MeasurableSpace Ω] {S M : Type}

/-- A fixed-horizon tape experiment for `n` nodes over an arbitrary measurable tape space `Ω`.
Each tape selects a deterministic protocol and a local terminal Boolean output map, while
the Boolean input vector and receive-omission `Mask n` are supplied outside `Ω`. Every
individual true-vote event is required to be measurable. -/
structure Experiment (n : Nat) (Ω : Type u) (S M : Type) [MeasurableSpace Ω] where
  protocol : Ω → Protocol n Bool S M
  output : Ω → Fin n → S → Bool
  horizon : Nat
  measurable_vote : ∀ (input : Fin n → Bool) (mask : Mask n) (v : Fin n),
    MeasurableSet {ω | output ω v (Omission.run (protocol ω) input mask horizon v) = true}

/-- Terminal Boolean vote of node `v` on tape `ω` in a fixed world `(input, mask)`. -/
def vote (e : Experiment n Ω S M) (input : Fin n → Bool) (mask : Mask n)
    (ω : Ω) (v : Fin n) : Bool :=
  e.output ω v (Omission.run (e.protocol ω) input mask e.horizon v)

/-- Event that node `v` outputs `true` at the experiment's horizon. -/
def voteEvent (e : Experiment n Ω S M) (input : Fin n → Bool) (mask : Mask n)
    (v : Fin n) : Set Ω :=
  {ω | vote e input mask ω v = true}

/-- Measure of node `v`'s true-vote event in a fixed world `(input, mask)`. -/
def voteProb (μ : Measure Ω) (e : Experiment n Ω S M) (input : Fin n → Bool)
    (mask : Mask n) (v : Fin n) : ℝ≥0∞ :=
  μ (voteEvent e input mask v)

/-- Event that two nodes emit unequal terminal votes in a fixed world `(input, mask)`. -/
def disagreementEvent (e : Experiment n Ω S M) (input : Fin n → Bool)
    (mask : Mask n) : Set Ω :=
  {ω | ∃ a b : Fin n, vote e input mask ω a ≠ vote e input mask ω b}

/-- Measure of the actual disagreement event in a fixed world `(input, mask)`. -/
def disagreementProb (μ : Measure Ω) (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) : ℝ≥0∞ :=
  μ (disagreementEvent e input mask)

/-- Event that every node outputs `true` at the experiment's horizon. -/
def allTrueEvent (e : Experiment n Ω S M) (input : Fin n → Bool)
    (mask : Mask n) : Set Ω :=
  {ω | ∀ v : Fin n, vote e input mask ω v = true}

/-- Measure of unanimous `true` output in a fixed world `(input, mask)`. -/
def allTrueProb (μ : Measure Ω) (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) : ℝ≥0∞ :=
  μ (allTrueEvent e input mask)

/-- Every individual true-vote event is measurable. -/
theorem measurableSet_voteEvent (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) (v : Fin n) :
    MeasurableSet (voteEvent e input mask v) :=
  e.measurable_vote input mask v

/-- Unanimous `true` output is a finite intersection of true-vote events, hence measurable. -/
theorem measurableSet_allTrueEvent (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) :
    MeasurableSet (allTrueEvent e input mask) := by
  have heq : allTrueEvent e input mask = ⋂ v : Fin n, voteEvent e input mask v := by
    ext ω
    simp [allTrueEvent, voteEvent]
  rw [heq]
  exact MeasurableSet.iInter (fun v => measurableSet_voteEvent e input mask v)

/-- Actual disagreement is the event that some node votes `true` while some node votes
`false`, hence measurable as a finite Boolean combination of true-vote events. -/
theorem measurableSet_disagreementEvent (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) :
    MeasurableSet (disagreementEvent e input mask) := by
  have heq : disagreementEvent e input mask =
      (⋃ a : Fin n, voteEvent e input mask a) ∩
        (⋃ b : Fin n, (voteEvent e input mask b)ᶜ) := by
    ext ω
    simp only [disagreementEvent, voteEvent, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨a, b, hab⟩
      cases ha : vote e input mask ω a <;> cases hb : vote e input mask ω b
      · exact False.elim (hab (ha.trans hb.symm))
      · exact ⟨⟨b, hb⟩, ⟨a, by simp [ha]⟩⟩
      · exact ⟨⟨a, ha⟩, ⟨b, by simp [hb]⟩⟩
      · exact False.elim (hab (ha.trans hb.symm))
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨a, b, ?_⟩
      intro h
      exact hb (h.symm.trans ha)
  rw [heq]
  exact (MeasurableSet.iUnion (fun a => measurableSet_voteEvent e input mask a)).inter
    (MeasurableSet.iUnion (fun b => (measurableSet_voteEvent e input mask b).compl))

/-- Pointwise all-zero validity: on the all-`false` input, every node votes `false`
on every tape and under every receive-omission mask. -/
def WeakValid (e : Experiment n Ω S M) : Prop :=
  ∀ mask ω v, vote e (fun _ => false) mask ω v = false

/-- Pointwise veto validity: whenever any node holds input `false`, every node votes
`false` on every tape and under every receive-omission mask. -/
def Veto (e : Experiment n Ω S M) : Prop :=
  ∀ input mask ω v w, input w = false → vote e input mask ω v = false

/-- Event inclusion `A ⊆ B ∪ D` implies `μ A ≤ μ B + μ D` by monotonicity and finite
subadditivity. -/
private theorem measure_le_add_of_subset_union (μ : Measure Ω) {A B D : Set Ω}
    (h : A ⊆ B ∪ D) : μ A ≤ μ B + μ D :=
  calc μ A ≤ μ (B ∪ D) := measure_mono h
    _ ≤ μ B + μ D := measure_union_le B D

/-- Every tape on which `a` votes `true` either also has `b` voting `true` or witnesses
actual disagreement between `a` and `b`. -/
theorem voteEvent_subset_union_disagreement (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) (a b : Fin n) :
    voteEvent e input mask a ⊆
      voteEvent e input mask b ∪ disagreementEvent e input mask := by
  intro ω ha
  by_cases hb : vote e input mask ω b = true
  · exact Or.inl hb
  · refine Or.inr ⟨a, b, ?_⟩
    intro h
    exact hb (h.symm.trans ha)

/-- Node `a`'s true-vote measure exceeds node `b`'s by at most the actual disagreement
measure in the same fixed world. -/
theorem marginal_le (μ : Measure Ω) (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) (a b : Fin n) :
    voteProb μ e input mask a ≤
      voteProb μ e input mask b + disagreementProb μ e input mask :=
  measure_le_add_of_subset_union μ (voteEvent_subset_union_disagreement e input mask a b)

/-- Unanimous `true` output is contained in every individual node's true-vote event. -/
theorem allTrueEvent_subset_voteEvent (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) (v : Fin n) :
    allTrueEvent e input mask ⊆ voteEvent e input mask v :=
  fun _ h => h v

/-- The unanimous `true` measure is bounded above by any individual node's true-vote
measure. -/
theorem allTrueProb_le_voteProb (μ : Measure Ω) (e : Experiment n Ω S M)
    (input : Fin n → Bool) (mask : Mask n) (v : Fin n) :
    allTrueProb μ e input mask ≤ voteProb μ e input mask v :=
  measure_mono (allTrueEvent_subset_voteEvent e input mask v)

private theorem voteEvent_eq (e : Experiment n Ω S M) (x y : Fin n → Bool)
    (m k : Mask n) (v : Fin n) (h : ∀ ω, vote e x m ω v = vote e y k ω v) :
    voteEvent e x m v = voteEvent e y k v := by
  ext ω
  show vote e x m ω v = true ↔ vote e y k ω v = true
  rw [h ω]

private theorem roundPrefix_zero : roundPrefix (n := n) 0 = allBlocked := by
  funext t u v
  simp [roundPrefix, allBlocked]

private theorem cut_step (μ : Measure Ω) (e : Experiment n Ω S M)
    (h : Nat) (a b : Fin n) (hab : a ≠ b) :
    voteProb μ e (fun _ => true) (roundPrefix (h + 1)) a ≤
      voteProb μ e (fun _ => true) (roundPrefix h) b +
        disagreementProb μ e (fun _ => true) (midpoint h a) := by
  have h1 : voteEvent e (fun _ => true) (roundPrefix (h + 1)) a =
      voteEvent e (fun _ => true) (midpoint h a) a := by
    apply voteEvent_eq
    intro ω
    unfold vote
    rw [first_edit (e.protocol ω) (fun _ => true) h a e.horizon]
  have h2 : voteEvent e (fun _ => true) (midpoint h a) b =
      voteEvent e (fun _ => true) (roundPrefix h) b := by
    apply voteEvent_eq
    intro ω
    unfold vote
    rw [second_edit (e.protocol ω) (fun _ => true) h a b hab e.horizon]
  unfold voteProb
  rw [h1, ← h2]
  exact marginal_le μ e (fun _ => true) (midpoint h a) a b

private theorem base_weak (μ : Measure Ω) (e : Experiment n Ω S M)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε)
    (a b : Fin n) (hab : a ≠ b) :
    voteProb μ e (fun _ => true) (roundPrefix 0) a ≤ ε := by
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have ha : voteEvent e (fun _ => true) allBlocked a = voteEvent e mixed allBlocked a := by
    apply voteEvent_eq
    intro ω
    unfold vote
    rw [Coordination.blocked_locality (e.protocol ω) (fun _ => true) mixed a
      (by simp [mixed]) e.horizon]
  have hb : voteEvent e mixed allBlocked b = ∅ := by
    ext ω
    simp only [voteEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hv : vote e mixed allBlocked ω b = false := by
      unfold vote
      rw [Coordination.blocked_locality (e.protocol ω) mixed (fun _ => false) b
        (by simp [mixed, Ne.symm hab]) e.horizon]
      exact valid allBlocked ω b
    rw [hv]
    exact Bool.false_ne_true
  rw [roundPrefix_zero]
  have hm := marginal_le μ e mixed allBlocked a b
  unfold voteProb at hm ⊢
  rw [ha]
  rw [hb, measure_empty, zero_add] at hm
  exact hm.trans (bound mixed allBlocked)

private theorem base_veto (μ : Measure Ω) (e : Experiment n Ω S M)
    (veto : Veto e) (a b : Fin n) (hab : a ≠ b) :
    voteProb μ e (fun _ => true) (roundPrefix 0) a = 0 := by
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have h : voteEvent e (fun _ => true) allBlocked a = ∅ := by
    ext ω
    simp only [voteEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hv : vote e (fun _ => true) allBlocked ω a = false := by
      unfold vote
      rw [Coordination.blocked_locality (e.protocol ω) (fun _ => true) mixed a
        (by simp [mixed]) e.horizon]
      exact veto mixed allBlocked ω a b (by simp [mixed, Ne.symm hab])
    rw [hv]
    exact Bool.false_ne_true
  rw [roundPrefix_zero]
  unfold voteProb
  rw [h, measure_empty]

private theorem descend (μ : Measure Ω) (e : Experiment n Ω S M)
    (ε base : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε)
    (a b : Fin n) (hab : a ≠ b)
    (ha0 : voteProb μ e (fun _ => true) (roundPrefix 0) a ≤ base)
    (hb0 : voteProb μ e (fun _ => true) (roundPrefix 0) b ≤ base) :
    ∀ h : Nat,
      voteProb μ e (fun _ => true) (roundPrefix h) a ≤ base + (h : ℝ≥0∞) * ε ∧
      voteProb μ e (fun _ => true) (roundPrefix h) b ≤ base + (h : ℝ≥0∞) * ε := by
  intro h
  induction h with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨ha0, hb0⟩
  | succ h ih =>
    have hstep : (base + (h : ℝ≥0∞) * ε) + ε = base + ((h + 1 : Nat) : ℝ≥0∞) * ε := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
    constructor
    · calc voteProb μ e (fun _ => true) (roundPrefix (h + 1)) a
        _ ≤ voteProb μ e (fun _ => true) (roundPrefix h) b +
            disagreementProb μ e (fun _ => true) (midpoint h a) :=
          cut_step μ e h a b hab
        _ ≤ (base + (h : ℝ≥0∞) * ε) + ε :=
          add_le_add ih.2 (bound (fun _ => true) (midpoint h a))
        _ = base + ((h + 1 : Nat) : ℝ≥0∞) * ε := hstep
    · calc voteProb μ e (fun _ => true) (roundPrefix (h + 1)) b
        _ ≤ voteProb μ e (fun _ => true) (roundPrefix h) a +
            disagreementProb μ e (fun _ => true) (midpoint h b) :=
          cut_step μ e h b a (Ne.symm hab)
        _ ≤ (base + (h : ℝ≥0∞) * ε) + ε :=
          add_le_add ih.1 (bound (fun _ => true) (midpoint h b))
        _ = base + ((h + 1 : Nat) : ℝ≥0∞) * ε := hstep

private theorem voteProb_roundPrefix_horizon (μ : Measure Ω) (e : Experiment n Ω S M)
    (a : Fin n) :
    voteProb μ e (fun _ => true) (roundPrefix e.horizon) a =
      voteProb μ e (fun _ => true) allOpen a := by
  unfold voteProb
  congr 1
  apply voteEvent_eq
  intro ω
  unfold vote
  rw [Coordination.mask_prefix (e.protocol ω) (fun _ => true)
    (roundPrefix e.horizon) allOpen e.horizon
    (by intro t ht u v; simp [roundPrefix, allOpen, ht])]

/-- Fixed-world tradeoff under pointwise all-zero validity for any pair of distinct nodes
`a ≠ b`: unanimous `true` probability on the reliable all-one run is bounded by
`((e.horizon + 1 : Nat) : ℝ≥0∞) * ε`. -/
theorem weak_tradeoff_of_distinct (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Experiment n Ω S M) (a b : Fin n) (hab : a ≠ b)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε) :
    allTrueProb μ e (fun _ => true) allOpen ≤ ((e.horizon + 1 : Nat) : ℝ≥0∞) * ε := by
  have hdesc :=
    (descend μ e ε ε bound a b hab
      (base_weak μ e valid ε bound a b hab)
      (base_weak μ e valid ε bound b a (Ne.symm hab))
      e.horizon).1
  calc allTrueProb μ e (fun _ => true) allOpen
    _ ≤ voteProb μ e (fun _ => true) allOpen a :=
      allTrueProb_le_voteProb μ e (fun _ => true) allOpen a
    _ = voteProb μ e (fun _ => true) (roundPrefix e.horizon) a :=
      (voteProb_roundPrefix_horizon μ e a).symm
    _ ≤ ε + (e.horizon : ℝ≥0∞) * ε := hdesc
    _ = ((e.horizon + 1 : Nat) : ℝ≥0∞) * ε := by
      rw [add_comm ε, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Fixed-world tradeoff under pointwise veto validity for any pair of distinct nodes
`a ≠ b`: unanimous `true` probability on the reliable all-one run is bounded by
`(e.horizon : ℝ≥0∞) * ε`. -/
theorem veto_tradeoff_of_distinct (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Experiment n Ω S M) (a b : Fin n) (hab : a ≠ b)
    (veto : Veto e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε) :
    allTrueProb μ e (fun _ => true) allOpen ≤ (e.horizon : ℝ≥0∞) * ε := by
  have hdesc :=
    (descend μ e ε 0 bound a b hab
      (le_of_eq (base_veto μ e veto a b hab))
      (le_of_eq (base_veto μ e veto b a (Ne.symm hab)))
      e.horizon).1
  calc allTrueProb μ e (fun _ => true) allOpen
    _ ≤ voteProb μ e (fun _ => true) allOpen a :=
      allTrueProb_le_voteProb μ e (fun _ => true) allOpen a
    _ = voteProb μ e (fun _ => true) (roundPrefix e.horizon) a :=
      (voteProb_roundPrefix_horizon μ e a).symm
    _ ≤ 0 + (e.horizon : ℝ≥0∞) * ε := hdesc
    _ = (e.horizon : ℝ≥0∞) * ε := zero_add _

/-- Fixed-world tradeoff under pointwise all-zero validity for `n ≥ 2` nodes: the
probability of unanimous `true` output on the reliable all-one run is at most
`((e.horizon + 1 : Nat) : ℝ≥0∞) * ε`. -/
theorem weak_tradeoff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε) :
    allTrueProb μ e (fun _ => true) allOpen ≤ ((e.horizon + 1 : Nat) : ℝ≥0∞) * ε := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  exact weak_tradeoff_of_distinct μ e ⟨0, by omega⟩ ⟨1, by omega⟩ h01 valid ε bound

/-- Fixed-world tradeoff under pointwise veto validity for `n ≥ 2` nodes: the
probability of unanimous `true` output on the reliable all-one run is at most
`(e.horizon : ℝ≥0∞) * ε`. -/
theorem veto_tradeoff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (veto : Veto e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε) :
    allTrueProb μ e (fun _ => true) allOpen ≤ (e.horizon : ℝ≥0∞) * ε := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  exact veto_tradeoff_of_distinct μ e ⟨0, by omega⟩ ⟨1, by omega⟩ h01 veto ε bound

/-- With a topology fixed across tapes, clipping changes one fixed world into another
while preserving the target's true-vote event. -/
theorem voteEvent_clip (e : Experiment n Ω S M) (edge : Fin n → Fin n → Bool)
    (fixedEdge : ∀ ω, (e.protocol ω).edge = edge) (input : Fin n → Bool)
    (mask : Mask n) (target : Fin n) :
    voteEvent e (CausalClipping.clipInput edge mask e.horizon target input)
      (CausalClipping.clipMask edge mask e.horizon target) target =
      voteEvent e input mask target := by
  ext ω
  have same := CausalClipping.run_clip (e.protocol ω) input mask e.horizon target
  rw [fixedEdge ω] at same
  change (vote e _ _ ω target = true) ↔ (vote e input mask ω target = true)
  simp only [vote, same]

/-- If no true input belongs to the target's cone, all-zero validity forces its
true-vote probability to be zero. The topology and world are fixed across tapes. -/
theorem voteProb_eq_zero_of_no_signal (μ : Measure Ω) (e : Experiment n Ω S M)
    (edge : Fin n → Fin n → Bool) (fixedEdge : ∀ ω, (e.protocol ω).edge = edge)
    (valid : WeakValid e) (input : Fin n → Bool) (mask : Mask n) (target : Fin n)
    (noSignal : ∀ source, CausalClipping.inCone edge mask e.horizon target 0 source = true →
      input source = false) :
    voteProb μ e input mask target = 0 := by
  have clipped : CausalClipping.clipInput edge mask e.horizon target input = fun _ => false := by
    funext source
    cases h : CausalClipping.inCone edge mask e.horizon target 0 source with
    | false => simp [CausalClipping.clipInput, h]
    | true => simp [CausalClipping.clipInput, h, noSignal source h]
  have events := voteEvent_clip e edge fixedEdge input mask target
  rw [clipped] at events
  have empty : voteEvent e (fun _ => false)
      (CausalClipping.clipMask edge mask e.horizon target) target = ∅ := by
    ext ω
    simp [voteEvent, valid _ ω target]
  unfold voteProb
  rw [← events, empty, measure_empty]

end DistributedAlgorithms.CoordinationProbability

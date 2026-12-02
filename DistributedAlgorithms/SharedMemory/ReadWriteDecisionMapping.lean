import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import DistributedAlgorithms.SharedMemory.SetAgreement

/-!
# Lynch §12.5.3: Theorem 12.15 and Supporting Exercise 12.17

This module formalizes Lynch, *Distributed Algorithms* (1996), §12.5.3, Theorem 12.15
(p. 391) and its supporting proof in Exercise 12.17 (p. 395) for deterministic
asynchronous atomic MWMR read/write programs (`ReadWriteWaitFree.Program`) at the
general observable `SetAgreement.DecisionMapping` contract with at most one stopping
failure.

Key results:
- `schedule_contract`: reduces observable trace safety and 1-failure fair termination
  for an arbitrary `DecisionMapping n V` to scheduled safety and progress.
- `attainedMapping`: defines the submapping `D'` of decision vectors attained in
  finite input-first executions.
- `coupling_agreeExcept`: couples two finite prefixes whose configurations and
  prior decisions agree outside one port `e`, yielding attainable outputs agreeing
  outside `e`.
- `exercise_12_17_disconnected_extension`: analogue of Lemma 12.7 showing that any
  disconnected prefix extends to a disconnected prefix ending in any designated actor `i`.
- `theorem_12_15`: obtains `D' ⊆ D` satisfying single-coordinate input adjacency and
  Hamming-1 fiber connectivity for all populations `n` (including `n = 0` and `n = 1`).
-/

namespace DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping

open IOA ReadWriteWaitFree
open SetAgreement (DecisionMapping TraceDecisionSafety)
open StoppingRMWAgreement (AllInit FFailureTermination UserWellFormed)
open StoppingSchedule.Machine (finiteCuts)

/-! ## 1. Vector Adjacency and the Hamming-1 Graph (Lynch §12.5.3, p. 391) -/

section VectorGraph

variable {n : Nat} {V : Type}

/-- Two length-`n` vectors agree on every coordinate except possibly `i`. -/
def AgreeExcept (i : Fin n) (x y : Fin n → V) : Prop :=
  ∀ j : Fin n, j ≠ i → x j = y j

/-- Two length-`n` vectors differ in exactly one coordinate (an edge of the
Hamming-1 graph of Lynch §12.5.3, p. 391). -/
def DiffersAtOne (x y : Fin n → V) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ AgreeExcept i x y

/-- Two length-`n` vectors differ in at most one coordinate. -/
def DiffersAtMostOne (x y : Fin n → V) : Prop :=
  x = y ∨ ∃ i : Fin n, AgreeExcept i x y

theorem agreeExcept_refl (i : Fin n) (x : Fin n → V) : AgreeExcept i x x :=
  fun _ _ => rfl

theorem agreeExcept_symm {i : Fin n} {x y : Fin n → V} (h : AgreeExcept i x y) :
    AgreeExcept i y x :=
  fun j hj => (h j hj).symm

theorem agreeExcept_trans {i : Fin n} {x y z : Fin n → V}
    (hxy : AgreeExcept i x y) (hyz : AgreeExcept i y z) :
    AgreeExcept i x z :=
  fun j hj => (hxy j hj).trans (hyz j hj)

theorem differsAtOne_symm {x y : Fin n → V} (h : DiffersAtOne x y) :
    DiffersAtOne y x := by
  obtain ⟨i, hi, hagree⟩ := h
  exact ⟨i, hi.symm, agreeExcept_symm hagree⟩

theorem differsAtOne_irrefl (x : Fin n → V) : ¬ DiffersAtOne x x := by
  rintro ⟨_, hi, _⟩
  exact hi rfl

theorem differsAtMostOne_refl (x : Fin n → V) : DiffersAtMostOne x x :=
  Or.inl rfl

theorem differsAtMostOne_symm {x y : Fin n → V} (h : DiffersAtMostOne x y) :
    DiffersAtMostOne y x := by
  rcases h with rfl | ⟨i, hagree⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, agreeExcept_symm hagree⟩

theorem differsAtMostOne_of_differsAtOne {x y : Fin n → V} (h : DiffersAtOne x y) :
    DiffersAtMostOne x y := by
  obtain ⟨i, _, hagree⟩ := h
  exact Or.inr ⟨i, hagree⟩

theorem differsAtMostOne_iff_eq_or_differsAtOne {x y : Fin n → V} :
    DiffersAtMostOne x y ↔ x = y ∨ DiffersAtOne x y := by
  constructor
  · rintro (rfl | ⟨i, hagree⟩)
    · exact Or.inl rfl
    · by_cases hi : x i = y i
      · refine Or.inl (funext fun j => ?_)
        by_cases hji : j = i
        · subst hji; exact hi
        · exact hagree j hji
      · exact Or.inr ⟨i, hi, hagree⟩
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact differsAtMostOne_of_differsAtOne h

/-- Vectors differing in two distinct coordinates do not share a Hamming-1 graph edge. -/
theorem not_differsAtOne_of_two_coords {x y : Fin n → V} {i j : Fin n}
    (hne : i ≠ j) (hi : x i ≠ y i) (hj : x j ≠ y j) :
    ¬ DiffersAtOne x y := by
  rintro ⟨k, _, hagree⟩
  by_cases hik : i = k
  · subst hik
    exact hj (hagree j hne.symm)
  · exact hi (hagree i hik)

/-- Vectors differing in two distinct coordinates do not differ in at most one coordinate. -/
theorem not_differsAtMostOne_of_two_coords {x y : Fin n → V} {i j : Fin n}
    (hne : i ≠ j) (hi : x i ≠ y i) (hj : x j ≠ y j) :
    ¬ DiffersAtMostOne x y := by
  rintro (rfl | ⟨k, hagree⟩)
  · exact hi rfl
  · by_cases hik : i = k
    · subst hik
      exact hj (hagree j hne.symm)
    · exact hi (hagree i hik)

/-- Finite path reachability in the Hamming-1 graph induced by `S`:
every vertex along the path lies in `S` and consecutive vertices differ in
exactly one coordinate. -/
inductive VectorReach (S : (Fin n → V) → Prop) :
    (Fin n → V) → (Fin n → V) → Prop where
  | refl {x : Fin n → V} (hx : S x) : VectorReach S x x
  | step {x y z : Fin n → V} (hxy : VectorReach S x y)
      (hz : S z) (hedge : DiffersAtOne y z) : VectorReach S x z

theorem VectorReach.left_mem {S : (Fin n → V) → Prop} {x y : Fin n → V}
    (h : VectorReach S x y) : S x := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem VectorReach.right_mem {S : (Fin n → V) → Prop} {x y : Fin n → V}
    (h : VectorReach S x y) : S y := by
  induction h with
  | refl hx => exact hx
  | step _ hz _ _ => exact hz

theorem VectorReach.trans {S : (Fin n → V) → Prop} {x y z : Fin n → V}
    (hxy : VectorReach S x y) (hyz : VectorReach S y z) :
    VectorReach S x z := by
  induction hyz with
  | refl _ => exact hxy
  | step _ hw hedge ih => exact VectorReach.step ih hw hedge

theorem VectorReach.symm {S : (Fin n → V) → Prop} {x y : Fin n → V}
    (h : VectorReach S x y) : VectorReach S y x := by
  induction h with
  | refl hx => exact VectorReach.refl hx
  | step hxy hz hedge ih =>
      exact (VectorReach.step (VectorReach.refl hz) hxy.right_mem (differsAtOne_symm hedge)).trans ih

theorem VectorReach.mono {S₁ S₂ : (Fin n → V) → Prop}
    (hsub : ∀ x, S₁ x → S₂ x) {x y : Fin n → V}
    (h : VectorReach S₁ x y) : VectorReach S₂ x y := by
  induction h with
  | refl hx => exact VectorReach.refl (hsub _ hx)
  | step _ hz hedge ih => exact VectorReach.step ih (hsub _ hz) hedge

theorem VectorReach.of_differsAtMostOne {S : (Fin n → V) → Prop} {x y : Fin n → V}
    (hx : S x) (hy : S y) (h : DiffersAtMostOne x y) :
    VectorReach S x y := by
  rcases differsAtMostOne_iff_eq_or_differsAtOne.mp h with rfl | hedge
  · exact VectorReach.refl hx
  · exact VectorReach.step (VectorReach.refl hx) hy hedge

/-- The Hamming-1 graph induced by `S` is connected. -/
def VectorGraphConnected (S : (Fin n → V) → Prop) : Prop :=
  ∀ x y : Fin n → V, S x → S y → VectorReach S x y

/-- Trivial connectivity for populations `n = 0` and `n = 1`:
any two vectors of length `n ≤ 1` are either equal or differ at the sole coordinate. -/
theorem vectorGraphConnected_of_le_one (hn : n ≤ 1) (S : (Fin n → V) → Prop) :
    VectorGraphConnected S := by
  intro x y hx hy
  by_cases hxy : x = y
  · subst hxy
    exact VectorReach.refl hx
  · have hdiff : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      apply hxy
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    obtain ⟨i, hi⟩ := hdiff
    refine VectorReach.step (VectorReach.refl hx) hy ⟨i, hi, ?_⟩
    intro j hj
    have hji : j = i := by
      apply Fin.ext
      have hjlt := j.isLt
      have hilt := i.isLt
      omega
    exact absurd hji hj

end VectorGraph

/-! ## 2. Observable Trace Contract and Scheduled Semantics -/

section ScheduledContract

variable {n : Nat} {Addr Val Local V : Type} [DecidableEq Addr]

/-- The observable §12.5.3 decision task `D` over deterministic atomic MWMR
read/write registers with ordinary trace safety and fair 1-failure termination.
The trace adapter uses a default value for indexing words. Quantifying over
that choice allows the scheduled theorem to draw the default from any actual input. -/
def Solves (D : DecisionMapping n V) (P : Program n Addr Val Local V) : Prop :=
  ∀ [Inhabited V],
    (∀ w, IsTrace P.stoppingMachine.system w → UserWellFormed w →
      TraceDecisionSafety D w) ∧
    (∀ w, IsFairTrace P.stoppingMachine.tasks w → UserWellFormed w →
      FFailureTermination 1 w)

/-- Input-first scheduled contract extracted from `Solves D P`:
every scheduled run extends to an allowed decision vector of `D`, and whenever
at most one port fails to be scheduled cofinally, every cofinal port decides. -/
structure ScheduledSolution (D : DecisionMapping n V) (P : Program n Addr Val Local V) : Prop where
  safety : ∀ (u : Fin n → V) (σ : Schedule n),
    ∃ d : Fin n → V, D.allowed u d ∧
      ∀ r v, P.execDecision u σ r = some v → d (σ r) = v
  progress : ∀ (u : Fin n → V) (σ : Schedule n) (stopped : Finset (Fin n)),
    stopped.card ≤ 1 → (∀ i, i ∉ stopped → Cofinal σ i) →
    ∀ i, Cofinal σ i → ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v

/-- Observable safety and 1-failure fair termination imply `ScheduledSolution D P`. -/
theorem schedule_contract (D : DecisionMapping n V) (P : Program n Addr Val Local V)
    (solution : Solves D P) : ScheduledSolution D P := by
  have run (u : Fin n → V) (σ : Schedule n) :
      (∃ d : Fin n → V, D.allowed u d ∧
        ∀ r v, P.execDecision u σ r = some v → d (σ r) = v) ∧
      (∀ stopped : Finset (Fin n), stopped.card ≤ 1 →
        (∀ i, i ∉ stopped → Cofinal σ i) →
        ∀ i, Cofinal σ i →
          ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v) := by
    letI : Inhabited V := ⟨u (σ 0)⟩
    have traceSolution := @solution inferInstance
    let M := P.stoppingMachine
    let cuts := finiteCuts σ
    let w := M.trace u cuts
    have wellFormed : UserWellFormed w := M.trace_wellFormed u cuts
    have allInit : AllInit w := by
      intro i
      obtain ⟨r, hr⟩ := M.trace_has_input u cuts i
      exact ⟨r, u i, hr⟩
    constructor
    · have safety := traceSolution.1 w (M.trace_isTrace u cuts) wellFormed
      obtain ⟨d, hd, decisionAgreement⟩ :=
        safety.2 allInit u (fun h => (M.trace_input_value u cuts h).symm)
      refine ⟨d, hd, ?_⟩
      intro r v hr
      have step : M.output (M.config u σ r) (σ r) = some v := by
        rw [P.stoppingMachine_config]
        exact hr
      obtain ⟨j, hj⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, step⟩
      exact decisionAgreement hj
    · intro stopped bound cofinal i hi
      have count : StoppingRMWAgreement.stoppedCount w ≤ 1 := by
        refine (Finset.card_le_card ?_).trans bound
        intro j hj
        by_contra hn
        exact M.cofinal_survives u cuts (cofinal j hn)
          (StoppingRMWAgreement.mem_stoppedPorts.mp hj)
      have term := traceSolution.2 w (M.trace_isFairTrace u cuts) wellFormed
      obtain ⟨j, v, hj⟩ := term allInit count i (M.cofinal_survives u cuts hi)
      obtain ⟨r, hr, hv⟩ := (M.trace_decision_iff u cuts).1 ⟨j, hj⟩
      have step : M.output (M.config u σ r) (σ r) = some v := hr.symm ▸ hv
      rw [P.stoppingMachine_config] at step
      exact ⟨r, hr, v, step⟩
  exact ⟨fun u σ => (run u σ).1, fun u σ => (run u σ).2⟩

end ScheduledContract

/-! ## 3. Finite Prefixes, Attained Outputs, and Atomic Coupling -/

section AttainedOutputs

variable {n : Nat} {Addr Val Local V : Type} [DecidableEq Addr]
variable {D : DecisionMapping n V} {P : Program n Addr Val Local V}

private theorem configAgreeExcept_symm {i : Fin n}
    {c₁ c₂ : Config n Addr Val Local} (h : ConfigAgreeExcept i c₁ c₂) :
    ConfigAgreeExcept i c₂ c₁ :=
  ⟨h.1.symm, fun k hk => (h.2 k hk).symm⟩

private theorem configAgreeExcept_trans {i : Fin n}
    {c₁ c₂ c₃ : Config n Addr Val Local}
    (h₁₂ : ConfigAgreeExcept i c₁ c₂) (h₂₃ : ConfigAgreeExcept i c₂ c₃) :
    ConfigAgreeExcept i c₁ c₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun k hk => (h₁₂.2 k hk).trans (h₂₃.2 k hk)⟩

private theorem stepConfig_locals_ne (P : Program n Addr Val Local V)
    (c : Config n Addr Val Local) {k m : Fin n} (h : m ≠ k) :
    (P.stepConfig c k).locals m = c.locals m := by
  unfold Program.stepConfig
  cases P.stepOp k (c.locals k) <;> simp [Function.update_of_ne h]

private theorem stepConfig_nonWrite_agreeExcept_comm (P : Program n Addr Val Local V)
    (c : Config n Addr Val Local) {i j : Fin n} (hne : i ≠ j)
    (hnonwrite : (P.stepOp i (c.locals i)).isWrite = false) :
    ConfigAgreeExcept i (P.stepConfig (P.stepConfig c i) j)
      (P.stepConfig (P.stepConfig c j) i) := by
  have h1 : ConfigAgreeExcept i c (P.stepConfig c i) :=
    P.stepConfig_nonWrite_agreeExcept c i hnonwrite
  have h2 : ConfigAgreeExcept i (P.stepConfig c j) (P.stepConfig (P.stepConfig c i) j) :=
    P.stepConfig_agreeExcept hne.symm h1
  have hloc : (P.stepConfig c j).locals i = c.locals i :=
    stepConfig_locals_ne P c hne
  have h3 : ConfigAgreeExcept i (P.stepConfig c j) (P.stepConfig (P.stepConfig c j) i) :=
    P.stepConfig_nonWrite_agreeExcept (P.stepConfig c j) i (by rw [hloc]; exact hnonwrite)
  exact configAgreeExcept_trans (configAgreeExcept_symm h2) h3

private def maxUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (maxUpTo f m) (f m)

private theorem le_maxUpTo (f : ℕ → ℕ) : ∀ m r : ℕ, r < m → f r ≤ maxUpTo f m
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, r, hr => by
      change f r ≤ max (maxUpTo f m) (f m)
      by_cases h : r = m
      · subst h
        exact Nat.le_max_right _ _
      · have hlt : r < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) h
        exact Nat.le_trans (le_maxUpTo f m r hlt) (Nat.le_max_left _ _)

private theorem exists_transition {Q : ℕ → Prop} :
    ∀ m : ℕ, Q 0 → ¬ Q m → ∃ k : ℕ, k < m ∧ Q k ∧ ¬ Q (k + 1)
  | 0, h0, hnot => False.elim (hnot h0)
  | m + 1, h0, hnot => by
      by_cases hm : Q m
      · exact ⟨m, Nat.lt_succ_self m, hm, hnot⟩
      · obtain ⟨k, hk, hqk, hqnext⟩ := exists_transition m h0 hm
        exact ⟨k, Nat.lt_succ_of_lt hk, hqk, hqnext⟩

private def roundRobin {n : ℕ} (hn : 0 < n) : Schedule n :=
  fun k => ⟨k % n, Nat.mod_lt k hn⟩

private theorem roundRobin_cofinal {n : ℕ} (hn : 0 < n) (i : Fin n) :
    Cofinal (roundRobin hn) i := by
  intro k
  refine ⟨i.val + k * n, ?_, ?_⟩
  · have hmul : k ≤ k * n := Nat.le_mul_of_pos_right k hn
    omega
  · apply Fin.ext
    change (i.val + k * n) % n = i.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Fair infinite schedule over all actors except `e`, valid whenever `2 ≤ n`. -/
private def omitSchedule {n : ℕ} (hn : 2 ≤ n) (e : Fin n) : Schedule n :=
  fun k =>
    let r := k % (n - 1)
    if h : r < e.val then
      ⟨r, by
        have hr : r < n - 1 := Nat.mod_lt k (by omega)
        omega⟩
    else
      ⟨r + 1, by
        have hr : r < n - 1 := Nat.mod_lt k (by omega)
        omega⟩

private theorem omitSchedule_ne {n : ℕ} (hn : 2 ≤ n) (e : Fin n) (k : ℕ) :
    omitSchedule hn e k ≠ e := by
  unfold omitSchedule
  dsimp only
  split
  · rename_i h
    intro heq
    have hv : k % (n - 1) = e.val := congrArg Fin.val heq
    omega
  · rename_i h
    intro heq
    have hv : k % (n - 1) + 1 = e.val := congrArg Fin.val heq
    omega

private theorem omitSchedule_cofinal {n : ℕ} (hn : 2 ≤ n) (e : Fin n)
    {j : Fin n} (hje : j ≠ e) :
    Cofinal (omitSchedule hn e) j := by
  have hpos : 0 < n - 1 := by omega
  intro m
  by_cases hlt : j.val < e.val
  · have hjlt : j.val < n - 1 := by
      have := e.isLt
      omega
    refine ⟨j.val + m * (n - 1), ?_, ?_⟩
    · have hmul : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right m hpos
      omega
    · have hmod : (j.val + m * (n - 1)) % (n - 1) = j.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjlt]
      apply Fin.ext
      unfold omitSchedule
      dsimp only
      split
      · exact hmod
      · rename_i hnot
        omega
  · have hne : j.val ≠ e.val := fun h => hje (Fin.ext h)
    have hjlt : j.val - 1 < n - 1 := by
      have := j.isLt
      omega
    have hge : ¬ (j.val - 1 < e.val) := by omega
    refine ⟨(j.val - 1) + m * (n - 1), ?_, ?_⟩
    · have hmul : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right m hpos
      omega
    · have hmod : ((j.val - 1) + m * (n - 1)) % (n - 1) = j.val - 1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjlt]
      apply Fin.ext
      unfold omitSchedule
      dsimp only
      split
      · rename_i hlt'
        omega
      · dsimp only
        omega

/-- Actor `i` emits decision value `v` during the finite step prefix `π` from input `u`. -/
def PrefixDecidedFor (P : Program n Addr Val Local V) (u : Fin n → V)
    (π : List (Fin n)) (i : Fin n) (v : V) : Prop :=
  ∃ e ∈ P.runEvents (P.initConfig u) π, e.decisionOf? i = some v

/-- Every actor `i` has emitted `y i` during the finite step prefix `π` from input `u`. -/
def PrefixDecidesVector (P : Program n Addr Val Local V) (u : Fin n → V)
    (π : List (Fin n)) (y : Fin n → V) : Prop :=
  ∀ i : Fin n, PrefixDecidedFor P u π i (y i)

/-- Output vector `y` is attainable from finite step prefix `π` starting from input `u`. -/
def AttainedAfter (P : Program n Addr Val Local V) (u : Fin n → V)
    (π : List (Fin n)) (y : Fin n → V) : Prop :=
  ∃ τ : List (Fin n), PrefixDecidesVector P u (π ++ τ) y

/-- Output vector `y` is attained in some finite input-first execution from input `u`. -/
def Attained (P : Program n Addr Val Local V) (u : Fin n → V) (y : Fin n → V) : Prop :=
  ∃ π : List (Fin n), PrefixDecidesVector P u π y

theorem attainedAfter_nil_iff (P : Program n Addr Val Local V) (u y : Fin n → V) :
    AttainedAfter P u [] y ↔ Attained P u y := by
  simp [AttainedAfter, Attained]

theorem attained_of_attainedAfter (P : Program n Addr Val Local V)
    {u y : Fin n → V} {π : List (Fin n)} (h : AttainedAfter P u π y) :
    Attained P u y := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨π ++ τ, hτ⟩

theorem attainedAfter_of_append (P : Program n Addr Val Local V)
    {u y : Fin n → V} {π τ : List (Fin n)} (h : AttainedAfter P u (π ++ τ) y) :
    AttainedAfter P u π y := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨τ ++ ρ, by rwa [← List.append_assoc]⟩

theorem prefixDecidedFor_append_left (P : Program n Addr Val Local V)
    {u : Fin n → V} {π₁ π₂ : List (Fin n)} {i : Fin n} {v : V}
    (h : PrefixDecidedFor P u π₁ i v) :
    PrefixDecidedFor P u (π₁ ++ π₂) i v := by
  obtain ⟨e, he, hdec⟩ := h
  refine ⟨e, ?_, hdec⟩
  rw [P.runEvents_append, List.mem_append]
  exact Or.inl he

theorem prefixDecidesVector_append_left (P : Program n Addr Val Local V)
    {u y : Fin n → V} {π₁ π₂ : List (Fin n)} (h : PrefixDecidesVector P u π₁ y) :
    PrefixDecidesVector P u (π₁ ++ π₂) y :=
  fun i => prefixDecidedFor_append_left P (h i)

theorem prefixDecidedFor_append_iff (P : Program n Addr Val Local V)
    (u : Fin n → V) (π₁ π₂ : List (Fin n)) (i : Fin n) (v : V) :
    PrefixDecidedFor P u (π₁ ++ π₂) i v ↔
      PrefixDecidedFor P u π₁ i v ∨
      ∃ e ∈ P.runEvents (P.runConfig (P.initConfig u) π₁) π₂, e.decisionOf? i = some v := by
  unfold PrefixDecidedFor
  rw [P.runEvents_append]
  constructor
  · rintro ⟨e, he, hdec⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl ⟨e, h1, hdec⟩
    · exact Or.inr ⟨e, h2, hdec⟩
  · rintro (⟨e, h1, hdec⟩ | ⟨e, h2, hdec⟩)
    · exact ⟨e, List.mem_append.mpr (Or.inl h1), hdec⟩
    · exact ⟨e, List.mem_append.mpr (Or.inr h2), hdec⟩

theorem prefixDecidedFor_nil_iff (P : Program n Addr Val Local V)
    (u : Fin n → V) (i : Fin n) (v : V) :
    PrefixDecidedFor P u [] i v ↔ False := by
  simp [PrefixDecidedFor, Program.runEvents]

private theorem execEvent_decisionOf?_of_execDecision
    (P : Program n Addr Val Local V) (u : Fin n → V) (σ : Schedule n)
    {r : ℕ} {i : Fin n} {v : V}
    (hact : σ r = i) (hdec : P.execDecision u σ r = some v) :
    (P.execEvent u σ r).decisionOf? i = some v := by
  obtain ⟨j, hj⟩ := (Event.decisionVal?_eq_some_iff (P.execEvent u σ r) v).mp hdec
  have hji : j = i := by
    have h1 : (P.execEvent u σ r).actor = j := by rw [hj]; rfl
    rw [P.execEvent_actor] at h1
    exact h1.symm.trans hact
  subst hji
  exact (Event.decisionOf?_eq_some_iff _ _ _).mpr hj

private theorem execDecision_of_execEvent_decisionOf?
    (P : Program n Addr Val Local V) (u : Fin n → V) (σ : Schedule n)
    {r : ℕ} {i : Fin n} {v : V}
    (h : (P.execEvent u σ r).decisionOf? i = some v) :
    σ r = i ∧ P.execDecision u σ r = some v := by
  have heq := (Event.decisionOf?_eq_some_iff (P.execEvent u σ r) i v).mp h
  constructor
  · have hact : (P.execEvent u σ r).actor = i := by rw [heq]; rfl
    rw [P.execEvent_actor] at hact
    exact hact
  · exact Event.decisionVal?_of_decisionOf? h

private theorem stepEvent_decisionOf?_self (P : Program n Addr Val Local V)
    (c : Config n Addr Val Local) (i : Fin n) :
    (P.stepEvent c i).decisionOf? i = (P.stepOp i (c.locals i)).decision? := by
  unfold Program.stepEvent
  cases P.stepOp i (c.locals i) <;> simp [Event.decisionOf?, Op.decision?]

private theorem stepEvent_decisionOf?_ne (P : Program n Addr Val Local V)
    (c : Config n Addr Val Local) {a k : Fin n} (h : k ≠ a) :
    (P.stepEvent c a).decisionOf? k = none := by
  unfold Program.stepEvent
  cases P.stepOp a (c.locals a) <;> simp [Event.decisionOf?, h.symm]

private theorem stepEvent_decisionOf?_eq_of_locals_eq (P : Program n Addr Val Local V)
    {c₁ c₂ : Config n Addr Val Local} {a k : Fin n}
    (hloc : c₁.locals a = c₂.locals a) :
    (P.stepEvent c₁ a).decisionOf? k = (P.stepEvent c₂ a).decisionOf? k := by
  by_cases hka : k = a
  · subst hka
    rw [stepEvent_decisionOf?_self, stepEvent_decisionOf?_self, hloc]
  · rw [stepEvent_decisionOf?_ne P c₁ hka, stepEvent_decisionOf?_ne P c₂ hka]

/-- Swapping two distinct actors `i ≠ j` preserves the set of decisions emitted by
every actor (because each actor's next action kind and decision value depend only
on its own local state). -/
private theorem prefixDecidedFor_swap_iff (P : Program n Addr Val Local V)
    (u : Fin n → V) (π : List (Fin n)) {i j : Fin n} (hne : i ≠ j)
    (k : Fin n) (v : V) :
    PrefixDecidedFor P u (π ++ [i] ++ [j]) k v ↔
      PrefixDecidedFor P u (π ++ [j] ++ [i]) k v := by
  let c := P.runConfig (P.initConfig u) π
  have hci : P.runConfig (P.initConfig u) (π ++ [i]) = P.stepConfig c i := by
    rw [P.runConfig_append]; rfl
  have hcj : P.runConfig (P.initConfig u) (π ++ [j]) = P.stepConfig c j := by
    rw [P.runConfig_append]; rfl
  have hdi : (P.stepEvent (P.stepConfig c j) i).decisionOf? k =
      (P.stepEvent c i).decisionOf? k :=
    stepEvent_decisionOf?_eq_of_locals_eq P (stepConfig_locals_ne P c hne)
  have hdj : (P.stepEvent (P.stepConfig c i) j).decisionOf? k =
      (P.stepEvent c j).decisionOf? k :=
    stepEvent_decisionOf?_eq_of_locals_eq P (stepConfig_locals_ne P c hne.symm)
  rw [prefixDecidedFor_append_iff, prefixDecidedFor_append_iff,
      prefixDecidedFor_append_iff, prefixDecidedFor_append_iff]
  rw [hci, hcj]
  simp only [Program.runEvents_singleton, List.mem_singleton, exists_eq_left, hdi, hdj]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)

/-- Prepending a write step by `j ≠ i` before a step by `i` does not change which
decisions have been emitted by any actor. -/
private theorem prefixDecidedFor_write_overwrite_iff (P : Program n Addr Val Local V)
    (u : Fin n → V) (π : List (Fin n)) {i j : Fin n} (hne : i ≠ j)
    {a : Addr} {vⱼ : Val} {nextⱼ : Local}
    (hj : P.stepOp j ((P.runConfig (P.initConfig u) π).locals j) = .write a vⱼ nextⱼ)
    (k : Fin n) (v : V) :
    PrefixDecidedFor P u (π ++ [i]) k v ↔
      PrefixDecidedFor P u (π ++ [j] ++ [i]) k v := by
  let c := P.runConfig (P.initConfig u) π
  have hcj : P.runConfig (P.initConfig u) (π ++ [j]) = P.stepConfig c j := by
    rw [P.runConfig_append]; rfl
  have hdi : (P.stepEvent (P.stepConfig c j) i).decisionOf? k =
      (P.stepEvent c i).decisionOf? k :=
    stepEvent_decisionOf?_eq_of_locals_eq P (stepConfig_locals_ne P c hne)
  have hdj : (P.stepEvent c j).decisionOf? k = none := by
    rw [P.stepEvent_of_write c j hj]
    rfl
  rw [prefixDecidedFor_append_iff, prefixDecidedFor_append_iff,
      (prefixDecidedFor_append_iff P u π [j] k v)]
  rw [hcj]
  dsimp only [c] at hdj
  simp only [Program.runEvents_singleton, List.mem_singleton, exists_eq_left, hdi, hdj]
  simp [c]

/-- Every decision emitted in a finite prefix extends to a single allowed vector of `D`. -/
theorem prefix_decisions_extend
    (sol : ScheduledSolution D P) (hn : 0 < n) (u : Fin n → V) (π : List (Fin n)) :
    ∃ d : Fin n → V, D.allowed u d ∧
      ∀ i v, PrefixDecidedFor P u π i v → d i = v := by
  let σ : Schedule n := Schedule.prepend π (Schedule.const ⟨0, hn⟩)
  obtain ⟨d, hd, hagree⟩ := sol.safety u σ
  refine ⟨d, hd, ?_⟩
  intro i v ⟨e, he, hdec⟩
  have htake : Schedule.take σ π.length = π := Schedule.take_prepend_length π _
  rw [← htake] at he
  obtain ⟨r, _, rfl⟩ := (P.mem_runEvents_take_iff u σ e π.length).mp he
  obtain ⟨hact, hval⟩ := execDecision_of_execEvent_decisionOf? P u σ hdec
  have h := hagree r v hval
  rwa [hact] at h

/-- Safety forces every port to have at most one decision value in a finite prefix. -/
theorem prefix_decision_unique
    (sol : ScheduledSolution D P) (hn : 0 < n) (u : Fin n → V) (π : List (Fin n))
    {i : Fin n} {v₁ v₂ : V}
    (h₁ : PrefixDecidedFor P u π i v₁) (h₂ : PrefixDecidedFor P u π i v₂) :
    v₁ = v₂ := by
  obtain ⟨d, _, hd⟩ := prefix_decisions_extend sol hn u π
  exact (hd i v₁ h₁).symm.trans (hd i v₂ h₂)

/-- By all-fair completion, every finite prefix has at least one attainable output vector. -/
theorem exists_attainedAfter
    (sol : ScheduledSolution D P) (hn : 0 < n) (u : Fin n → V) (π : List (Fin n)) :
    ∃ y : Fin n → V, AttainedAfter P u π y := by
  let σ : Schedule n := Schedule.prepend π (roundRobin hn)
  have hfair : ∀ i : Fin n, Cofinal σ i :=
    fun i => cofinal_prepend π (roundRobin_cofinal hn i)
  have hdec : ∀ i : Fin n, ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v :=
    fun i => sol.progress u σ ∅ (by simp) (fun j _ => hfair j) i (hfair i)
  let M : ℕ := maxUpTo (fun r =>
    if hr : r < n then Classical.choose (hdec ⟨r, hr⟩) + 1 else 0) n
  let τ : List (Fin n) := Schedule.take (roundRobin hn) M
  let y : Fin n → V := fun i =>
    Classical.choose (Classical.choose_spec (hdec i)).2
  refine ⟨y, τ, ?_⟩
  intro i
  let rᵢ : ℕ := Classical.choose (hdec i)
  have hrᵢ_spec := Classical.choose_spec (hdec i)
  have hact : σ rᵢ = i := hrᵢ_spec.1
  have hval : P.execDecision u σ rᵢ = some (y i) := Classical.choose_spec hrᵢ_spec.2
  have hle : rᵢ + 1 ≤ M := by
    have hbound := le_maxUpTo (fun r =>
      if hr : r < n then Classical.choose (hdec ⟨r, hr⟩) + 1 else 0) n i.val i.isLt
    rw [dite_eq_left i.isLt] at hbound
    exact hbound
  have hlt : rᵢ < π.length + M := by omega
  have hmem : P.execEvent u σ rᵢ ∈
      P.runEvents (P.initConfig u) (Schedule.take σ (π.length + M)) :=
    P.execEvent_mem_runEvents_take u σ hlt
  rw [Schedule.take_prepend_add π (roundRobin hn) M] at hmem
  exact ⟨P.execEvent u σ rᵢ, hmem,
    execEvent_decisionOf?_of_execDecision P u σ hact hval⟩

/-- Every attained decision vector belongs to `D.allowed u` (including `n = 0`). -/
theorem attained_subset
    (sol : ScheduledSolution D P) (u y : Fin n → V) (hy : Attained P u y) :
    D.allowed u y := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨d, hd⟩ := D.nonempty u
    have hyd : y = d := funext fun i => Fin.elim0 i
    rwa [hyd]
  · obtain ⟨π, hπ⟩ := hy
    obtain ⟨d, hd, hagree⟩ := prefix_decisions_extend sol (Nat.pos_of_ne_zero hn) u π
    have hyd : y = d := funext fun i => (hagree i (y i) (hπ i)).symm
    rwa [hyd]

/-- Every input vector has at least one attained decision vector (including `n = 0`). -/
theorem attained_nonempty
    (sol : ScheduledSolution D P) (u : Fin n → V) :
    ∃ y : Fin n → V, Attained P u y := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨Fin.elim0, [], fun i => Fin.elim0 i⟩
  · obtain ⟨y, hy⟩ := exists_attainedAfter sol (Nat.pos_of_ne_zero hn) u []
    exact ⟨y, (attainedAfter_nil_iff P u y).mp hy⟩

/-- The submapping `D'` of Lynch Exercise 12.17: for each input vector `u`,
`D'(u)` is the set of decision vectors attained in finite input-first executions
of `P` with input `u`. -/
def attainedMapping (sol : ScheduledSolution D P) : DecisionMapping n V where
  allowed := Attained P
  nonempty := attained_nonempty sol

/-- **Single-exception coupling lemma.**
Given two finite prefixes `(u₁, π₁)` and `(u₂, π₂)` whose resulting configurations
agree everywhere except port `e` and whose emitted decisions agree for every port `k ≠ e`,
running a common fair suffix omitting `e` forces all ports `k ≠ e` to decide identically
in both runs; completing each prefix independently then yields attainable decision
vectors `y₁` and `y₂` agreeing on every coordinate `k ≠ e`. -/
theorem coupling_agreeExcept
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    {u₁ u₂ : Fin n → V} {π₁ π₂ : List (Fin n)} {e : Fin n}
    (hcfg : ConfigAgreeExcept e
      (P.runConfig (P.initConfig u₁) π₁)
      (P.runConfig (P.initConfig u₂) π₂))
    (hdec_eq : ∀ k : Fin n, k ≠ e → ∀ v : V,
      PrefixDecidedFor P u₁ π₁ k v ↔ PrefixDecidedFor P u₂ π₂ k v) :
    ∃ y₁ y₂ : Fin n → V,
      AttainedAfter P u₁ π₁ y₁ ∧
      AttainedAfter P u₂ π₂ y₂ ∧
      AgreeExcept e y₁ y₂ := by
  have hn0 : 0 < n := Nat.le_of_succ_le hn
  let σ_omit : Schedule n := omitSchedule hn e
  let σ₁ : Schedule n := Schedule.prepend π₁ σ_omit
  have hcof₁ : ∀ k : Fin n, k ≠ e → Cofinal σ₁ k :=
    fun k hk => cofinal_prepend π₁ (omitSchedule_cofinal hn e hk)
  have hdec₁ : ∀ k : Fin n, k ≠ e →
      ∃ r, σ₁ r = k ∧ ∃ v, P.execDecision u₁ σ₁ r = some v := by
    intro k hk
    refine sol.progress u₁ σ₁ {e} (by simp) ?_ k (hcof₁ k hk)
    intro j hj
    have hje : j ≠ e := by simpa using hj
    exact hcof₁ j hje
  let M : ℕ := maxUpTo (fun r =>
    if hr : r < n then
      if hne : (⟨r, hr⟩ : Fin n) ≠ e then Classical.choose (hdec₁ ⟨r, hr⟩ hne) + 1
      else 0
    else 0) n
  let τ : List (Fin n) := Schedule.take σ_omit M
  have hτ_ne : ∀ a ∈ τ, a ≠ e := by
    intro a ha
    obtain ⟨t, ht⟩ := Schedule.take_mem ha
    rw [← ht]
    exact omitSchedule_ne hn e t
  have hrun_eq :
      P.runEvents (P.runConfig (P.initConfig u₁) π₁) τ =
        P.runEvents (P.runConfig (P.initConfig u₂) π₂) τ :=
    P.runEvents_agreeExcept hcfg hτ_ne
  have hdec_ext : ∀ k : Fin n, k ≠ e → ∀ v : V,
      PrefixDecidedFor P u₁ (π₁ ++ τ) k v ↔ PrefixDecidedFor P u₂ (π₂ ++ τ) k v := by
    intro k hk v
    rw [prefixDecidedFor_append_iff, prefixDecidedFor_append_iff, hrun_eq, hdec_eq k hk v]
  have hdec_tau : ∀ k : Fin n, k ≠ e → ∃ v : V, PrefixDecidedFor P u₁ (π₁ ++ τ) k v := by
    intro k hk
    let r₁ : ℕ := Classical.choose (hdec₁ k hk)
    have hr₁_spec := Classical.choose_spec (hdec₁ k hk)
    obtain ⟨v, hval⟩ := hr₁_spec.2
    have hle : r₁ + 1 ≤ M := by
      have hbound := le_maxUpTo (fun r =>
        if hr : r < n then
          if hne : (⟨r, hr⟩ : Fin n) ≠ e then Classical.choose (hdec₁ ⟨r, hr⟩ hne) + 1
          else 0
        else 0) n k.val k.isLt
      have hk' : (⟨k.val, k.isLt⟩ : Fin n) ≠ e := hk
      rw [dite_eq_left k.isLt, dite_eq_left hk'] at hbound
      exact hbound
    have hlt : r₁ < π₁.length + M := by omega
    have hmem : P.execEvent u₁ σ₁ r₁ ∈
        P.runEvents (P.initConfig u₁) (Schedule.take σ₁ (π₁.length + M)) :=
      P.execEvent_mem_runEvents_take u₁ σ₁ hlt
    rw [Schedule.take_prepend_add π₁ σ_omit M] at hmem
    exact ⟨v, P.execEvent u₁ σ₁ r₁, hmem,
      execEvent_decisionOf?_of_execDecision P u₁ σ₁ hr₁_spec.1 hval⟩
  obtain ⟨y₁, hy₁_ext⟩ := exists_attainedAfter sol hn0 u₁ (π₁ ++ τ)
  obtain ⟨y₂, hy₂_ext⟩ := exists_attainedAfter sol hn0 u₂ (π₂ ++ τ)
  refine ⟨y₁, y₂, attainedAfter_of_append P hy₁_ext, attainedAfter_of_append P hy₂_ext, ?_⟩
  intro k hk
  obtain ⟨v, hv₁⟩ := hdec_tau k hk
  have hv₂ : PrefixDecidedFor P u₂ (π₂ ++ τ) k v := (hdec_ext k hk v).mp hv₁
  obtain ⟨ρ₁, hρ₁⟩ := hy₁_ext
  obtain ⟨ρ₂, hρ₂⟩ := hy₂_ext
  have h1 : y₁ k = v :=
    prefix_decision_unique sol hn0 u₁ ((π₁ ++ τ) ++ ρ₁)
      (hρ₁ k) (prefixDecidedFor_append_left P hv₁)
  have h2 : y₂ k = v :=
    prefix_decision_unique sol hn0 u₂ ((π₂ ++ τ) ++ ρ₂)
      (hρ₂ k) (prefixDecidedFor_append_left P hv₂)
  exact h1.trans h2.symm

/-- **Theorem 12.15, Part 1** (Lynch 1996, p. 391):
Input vectors at Hamming distance one have two sets of attainable outputs.
One output from each set can be paired at Hamming distance at most one.
The statement holds for every population size, including zero and one. -/
theorem attained_adjacent
    (sol : ScheduledSolution D P) {w w' : Fin n → V}
    (hadj : DiffersAtOne w w') :
    ∃ y y' : Fin n → V,
      Attained P w y ∧ Attained P w' y' ∧ DiffersAtMostOne y y' := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨e, _, hagree⟩ := hadj
    have hcfg : ConfigAgreeExcept e (P.initConfig w) (P.initConfig w') := by
      refine ⟨rfl, ?_⟩
      intro k hk
      exact congrArg (P.initState k) (hagree k hk)
    have hdec : ∀ k : Fin n, k ≠ e → ∀ v : V,
        PrefixDecidedFor P w [] k v ↔ PrefixDecidedFor P w' [] k v := by
      intro k _ v
      simp [prefixDecidedFor_nil_iff]
    obtain ⟨y, y', hy, hy', hye⟩ := coupling_agreeExcept sol hn2 hcfg hdec
    exact ⟨y, y', (attainedAfter_nil_iff P w y).mp hy,
      (attainedAfter_nil_iff P w' y').mp hy', Or.inr ⟨e, hye⟩⟩
  · obtain ⟨y, hy⟩ := attained_nonempty sol w
    obtain ⟨y', hy'⟩ := attained_nonempty sol w'
    refine ⟨y, y', hy, hy', ?_⟩
    obtain ⟨e, _, _⟩ := hadj
    refine Or.inr ⟨e, ?_⟩
    intro k hk
    have hke : k = e := by
      apply Fin.ext
      have hklt := k.isLt
      have helt := e.isLt
      omega
    exact absurd hke hk

end AttainedOutputs

/-! ## 4. Bichromatic / Disconnected Extensions (Exercise 12.17) and Connectivity -/

section Connectivity

variable {n : Nat} {Addr Val Local V : Type} [DecidableEq Addr]
variable {D : DecisionMapping n V} {P : Program n Addr Val Local V}

/-- All output vectors attainable from prefix `π` satisfy `InComp` iff `b = true`. -/
def Mono (P : Program n Addr Val Local V) (u : Fin n → V)
    (InComp : (Fin n → V) → Prop) (π : List (Fin n)) (b : Bool) : Prop :=
  ∀ y : Fin n → V, AttainedAfter P u π y → (InComp y ↔ b = true)

/-- Both `InComp` and `¬ InComp` output vectors remain attainable from prefix `π`. -/
def Bichromatic (P : Program n Addr Val Local V) (u : Fin n → V)
    (InComp : (Fin n → V) → Prop) (π : List (Fin n)) : Prop :=
  (∃ y : Fin n → V, AttainedAfter P u π y ∧ InComp y) ∧
  (∃ y : Fin n → V, AttainedAfter P u π y ∧ ¬ InComp y)

private theorem mono_append {u : Fin n → V} {InComp : (Fin n → V) → Prop}
    {π τ : List (Fin n)} {b : Bool} (h : Mono P u InComp π b) :
    Mono P u InComp (π ++ τ) b :=
  fun y hy => h y (attainedAfter_of_append P hy)

private theorem mono_not_opp (sol : ScheduledSolution D P) (hn : 0 < n)
    {u : Fin n → V} {InComp : (Fin n → V) → Prop} {π : List (Fin n)} {b : Bool}
    (hb : Mono P u InComp π b) (hnb : Mono P u InComp π (!b)) : False := by
  obtain ⟨y, hy⟩ := exists_attainedAfter sol hn u π
  have h1 := hb y hy
  have h2 := hnb y hy
  cases b with
  | false =>
      have h1' : ¬ InComp y := by simpa using h1
      have h2' : InComp y := by simpa using h2
      exact h1' h2'
  | true =>
      have h1' : InComp y := by simpa using h1
      have h2' : ¬ InComp y := by simpa using h2
      exact h2' h1'

private theorem dichotomy_bichromatic_or_mono (P : Program n Addr Val Local V)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop) (π : List (Fin n)) :
    Bichromatic P u InComp π ∨ ∃ b : Bool, Mono P u InComp π b := by
  by_cases ht : ∃ y, AttainedAfter P u π y ∧ InComp y
  · by_cases hf : ∃ y, AttainedAfter P u π y ∧ ¬ InComp y
    · exact Or.inl ⟨ht, hf⟩
    · refine Or.inr ⟨true, fun y hy => ?_⟩
      constructor
      · intro _; rfl
      · intro _
        by_contra hny
        exact hf ⟨y, hy, hny⟩
  · refine Or.inr ⟨false, fun y hy => ?_⟩
    constructor
    · intro hiy
      exact False.elim (ht ⟨y, hy, hiy⟩)
    · intro h
      cases h

private theorem not_bichromatic_of_prefixDecidesVector
    (sol : ScheduledSolution D P) (hn : 0 < n)
    {u y : Fin n → V} {InComp : (Fin n → V) → Prop} {π : List (Fin n)}
    (hdec : PrefixDecidesVector P u π y) :
    ¬ Bichromatic P u InComp π := by
  rintro ⟨⟨y₁, ⟨τ₁, hτ₁⟩, h1⟩, ⟨y₂, ⟨τ₂, hτ₂⟩, h2⟩⟩
  have hy₁ : y₁ = y := funext fun i =>
    prefix_decision_unique sol hn u (π ++ τ₁) (hτ₁ i) (prefixDecidedFor_append_left P (hdec i))
  have hy₂ : y₂ = y := funext fun i =>
    prefix_decision_unique sol hn u (π ++ τ₂) (hτ₂ i) (prefixDecidedFor_append_left P (hdec i))
  subst hy₁
  subst hy₂
  exact h2 h1

private theorem mono_of_prefixDecidesVector
    (sol : ScheduledSolution D P) (hn : 0 < n)
    {u y : Fin n → V} {InComp : (Fin n → V) → Prop} {π : List (Fin n)} {b : Bool}
    (hdec : PrefixDecidesVector P u π y) (hcol : InComp y ↔ b = true) :
    Mono P u InComp π b := by
  intro y' ⟨τ, hτ⟩
  have heq : y' = y := funext fun i =>
    prefix_decision_unique sol hn u (π ++ τ) (hτ i) (prefixDecidedFor_append_left P (hdec i))
  rwa [heq]

private theorem contra_of_opp_mono_agreeExcept
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    {u : Fin n → V} {InComp : (Fin n → V) → Prop} {π₀ π₁ π₂ : List (Fin n)}
    {b : Bool} {e : Fin n}
    (hclosed : ∀ a b, AttainedAfter P u π₀ a → AttainedAfter P u π₀ b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hsub₁ : ∀ y, AttainedAfter P u π₁ y → AttainedAfter P u π₀ y)
    (hsub₂ : ∀ y, AttainedAfter P u π₂ y → AttainedAfter P u π₀ y)
    (hm₁ : Mono P u InComp π₁ b) (hm₂ : Mono P u InComp π₂ (!b))
    (hcfg : ConfigAgreeExcept e
      (P.runConfig (P.initConfig u) π₁)
      (P.runConfig (P.initConfig u) π₂))
    (hdec : ∀ k : Fin n, k ≠ e → ∀ v : V,
      PrefixDecidedFor P u π₁ k v ↔ PrefixDecidedFor P u π₂ k v) :
    False := by
  obtain ⟨y₁, y₂, hy₁, hy₂, hye⟩ := coupling_agreeExcept sol hn hcfg hdec
  have hiff := hclosed y₁ y₂ (hsub₁ y₁ hy₁) (hsub₂ y₂ hy₂) (Or.inr ⟨e, hye⟩)
  have h1 := hm₁ y₁ hy₁
  have h2 := hm₂ y₂ hy₂
  cases b with
  | false =>
      have h1' : ¬ InComp y₁ := by simpa using h1
      have h2' : InComp y₂ := by simpa using h2
      exact h1' (hiff.mpr h2')
  | true =>
      have h1' : InComp y₁ := by simpa using h1
      have h2' : ¬ InComp y₂ := by simpa using h2
      exact h2' (hiff.mp h1')

/-- Generalized Lemma 12.7 step for arbitrary component colorings `InComp` that are
closed under Hamming-1 edges on `AttainedAfter P u π`: any bichromatic prefix `π`
extends to a bichromatic prefix ending in any designated actor `i`. -/
theorem bichromatic_extension
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    {u : Fin n → V} {InComp : (Fin n → V) → Prop} {π : List (Fin n)}
    (hclosed : ∀ a b, AttainedAfter P u π a → AttainedAfter P u π b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hbich : Bichromatic P u InComp π) (i : Fin n) :
    ∃ τ : List (Fin n), Bichromatic P u InComp (π ++ τ ++ [i]) := by
  have hn0 : 0 < n := Nat.le_of_succ_le hn
  by_contra hno
  have hmono : ∀ τ : List (Fin n), ∃ b : Bool, Mono P u InComp (π ++ τ ++ [i]) b := by
    intro τ
    rcases dichotomy_bichromatic_or_mono P u InComp (π ++ τ ++ [i]) with hb | hm
    · exact False.elim (hno ⟨τ, hb⟩)
    · exact hm
  obtain ⟨b₀, hb₀⟩ := hmono []
  have h_base : Mono P u InComp (π ++ [i]) b₀ := by
    simpa using hb₀
  have h_opp_exists : ∃ y : Fin n → V,
      AttainedAfter P u π y ∧ (InComp y ↔ (!b₀) = true) := by
    cases b₀ with
    | false =>
        obtain ⟨y, hy, hiy⟩ := hbich.1
        exact ⟨y, hy, by simp [hiy]⟩
    | true =>
        obtain ⟨y, hy, hny⟩ := hbich.2
        exact ⟨y, hy, by simp [hny]⟩
  obtain ⟨y_opp, ⟨ρ, hρ⟩, hy_col⟩ := h_opp_exists
  have h_end_opp : Mono P u InComp (π ++ ρ ++ [i]) (!b₀) :=
    mono_of_prefixDecidesVector sol hn0 (prefixDecidesVector_append_left P hρ) hy_col
  have h_not_end : ¬ Mono P u InComp (π ++ ρ.take ρ.length ++ [i]) b₀ := by
    rw [List.take_length]
    intro hm
    exact mono_not_opp sol hn0 hm h_end_opp
  have h_start : Mono P u InComp (π ++ ρ.take 0 ++ [i]) b₀ := by
    simpa using h_base
  obtain ⟨k, hk, hqk, hqnext⟩ :=
    exists_transition (Q := fun m => Mono P u InComp (π ++ ρ.take m ++ [i]) b₀)
      ρ.length h_start h_not_end
  let π' : List (Fin n) := π ++ ρ.take k
  let j : Fin n := ρ[k]'hk
  have h_i : Mono P u InComp (π' ++ [i]) b₀ := hqk
  have htake_eq : π ++ ρ.take (k + 1) = π' ++ [j] := by
    rw [List.take_succ_eq_append_getElem hk, ← List.append_assoc]
  have h_ji : Mono P u InComp (π' ++ [j] ++ [i]) (!b₀) := by
    obtain ⟨b₁, hb₁⟩ := hmono (ρ.take (k + 1))
    have hne : b₁ ≠ b₀ := by
      intro heq
      subst heq
      exact hqnext hb₁
    have hb₁_eq : b₁ = !b₀ := by
      cases b₁ <;> cases b₀ <;> first | rfl | exact False.elim (hne rfl)
    subst hb₁_eq
    rwa [htake_eq] at hb₁
  -- Case 1: intervening step is by `i` itself (contradicted by monotonicity of `Mono`).
  by_cases hji : i = j
  · rw [← hji] at h_ji
    have h_ii : Mono P u InComp (π' ++ [i] ++ [i]) b₀ := mono_append h_i
    exact mono_not_opp sol hn0 h_ii h_ji
  -- Case 2: `i ≠ j`.
  have h_ij : Mono P u InComp (π' ++ [i] ++ [j]) b₀ := mono_append h_i
  have hsub_i : ∀ y, AttainedAfter P u (π' ++ [i]) y → AttainedAfter P u π y :=
    fun _ hy => attainedAfter_of_append P (attainedAfter_of_append P hy)
  have hsub_ij : ∀ y, AttainedAfter P u (π' ++ [i] ++ [j]) y → AttainedAfter P u π y :=
    fun _ hy => hsub_i _ (attainedAfter_of_append P hy)
  have hsub_ji : ∀ y, AttainedAfter P u (π' ++ [j] ++ [i]) y → AttainedAfter P u π y :=
    fun _ hy => attainedAfter_of_append P
      (attainedAfter_of_append P (attainedAfter_of_append P hy))
  let c : Config n Addr Val Local := P.runConfig (P.initConfig u) π'
  have hci_eq : P.runConfig (P.initConfig u) (π' ++ [i]) = P.stepConfig c i := by
    rw [P.runConfig_append]; rfl
  have hcj_eq : P.runConfig (P.initConfig u) (π' ++ [j]) = P.stepConfig c j := by
    rw [P.runConfig_append]; rfl
  have hcij_eq : P.runConfig (P.initConfig u) (π' ++ [i] ++ [j]) =
      P.stepConfig (P.stepConfig c i) j := by
    rw [P.runConfig_append, hci_eq]; rfl
  have hcji_eq : P.runConfig (P.initConfig u) (π' ++ [j] ++ [i]) =
      P.stepConfig (P.stepConfig c j) i := by
    rw [P.runConfig_append, hcj_eq]; rfl
  have hdec_swap : ∀ k : Fin n, k ≠ i → ∀ v : V,
      PrefixDecidedFor P u (π' ++ [i] ++ [j]) k v ↔
        PrefixDecidedFor P u (π' ++ [j] ++ [i]) k v :=
    fun k _ v => prefixDecidedFor_swap_iff P u π' hji k v
  have hdec_swap_symm : ∀ k : Fin n, k ≠ j → ∀ v : V,
      PrefixDecidedFor P u (π' ++ [j] ++ [i]) k v ↔
        PrefixDecidedFor P u (π' ++ [i] ++ [j]) k v :=
    fun k _ v => (prefixDecidedFor_swap_iff P u π' hji k v).symm
  -- Atomic case split on `op_i` and `op_j`: non-write (read/decide/noop), distinct writes, or overwrite.
  cases hopi : P.stepOp i (c.locals i) with
  | read _ _ =>
      have hnw : (P.stepOp i (c.locals i)).isWrite = false := by rw [hopi]; rfl
      have hagree : ConfigAgreeExcept i
          (P.runConfig (P.initConfig u) (π' ++ [i] ++ [j]))
          (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i])) := by
        rw [hcij_eq, hcji_eq]
        exact stepConfig_nonWrite_agreeExcept_comm P c hji hnw
      exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_ij hsub_ji h_ij h_ji hagree hdec_swap
  | decide _ _ =>
      have hnw : (P.stepOp i (c.locals i)).isWrite = false := by rw [hopi]; rfl
      have hagree : ConfigAgreeExcept i
          (P.runConfig (P.initConfig u) (π' ++ [i] ++ [j]))
          (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i])) := by
        rw [hcij_eq, hcji_eq]
        exact stepConfig_nonWrite_agreeExcept_comm P c hji hnw
      exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_ij hsub_ji h_ij h_ji hagree hdec_swap
  | noop _ =>
      have hnw : (P.stepOp i (c.locals i)).isWrite = false := by rw [hopi]; rfl
      have hagree : ConfigAgreeExcept i
          (P.runConfig (P.initConfig u) (π' ++ [i] ++ [j]))
          (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i])) := by
        rw [hcij_eq, hcji_eq]
        exact stepConfig_nonWrite_agreeExcept_comm P c hji hnw
      exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_ij hsub_ji h_ij h_ji hagree hdec_swap
  | write aᵢ vᵢ nextᵢ =>
      have h_ij' : Mono P u InComp (π' ++ [i] ++ [j]) (!(!b₀)) := by
        cases b₀ <;> exact h_ij
      cases hopj : P.stepOp j (c.locals j) with
      | read _ _ =>
          have hnw : (P.stepOp j (c.locals j)).isWrite = false := by rw [hopj]; rfl
          have hagree : ConfigAgreeExcept j
              (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i]))
              (P.runConfig (P.initConfig u) (π' ++ [i] ++ [j])) := by
            rw [hcji_eq, hcij_eq]
            exact stepConfig_nonWrite_agreeExcept_comm P c (Ne.symm hji) hnw
          exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_ji hsub_ij
            h_ji h_ij' hagree hdec_swap_symm
      | decide _ _ =>
          have hnw : (P.stepOp j (c.locals j)).isWrite = false := by rw [hopj]; rfl
          have hagree : ConfigAgreeExcept j
              (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i]))
              (P.runConfig (P.initConfig u) (π' ++ [i] ++ [j])) := by
            rw [hcji_eq, hcij_eq]
            exact stepConfig_nonWrite_agreeExcept_comm P c (Ne.symm hji) hnw
          exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_ji hsub_ij
            h_ji h_ij' hagree hdec_swap_symm
      | noop _ =>
          have hnw : (P.stepOp j (c.locals j)).isWrite = false := by rw [hopj]; rfl
          have hagree : ConfigAgreeExcept j
              (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i]))
              (P.runConfig (P.initConfig u) (π' ++ [i] ++ [j])) := by
            rw [hcji_eq, hcij_eq]
            exact stepConfig_nonWrite_agreeExcept_comm P c (Ne.symm hji) hnw
          exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_ji hsub_ij
            h_ji h_ij' hagree hdec_swap_symm
      | write aⱼ vⱼ nextⱼ =>
          by_cases ha : aᵢ = aⱼ
          · subst ha
            have hagree : ConfigAgreeExcept j
                (P.runConfig (P.initConfig u) (π' ++ [i]))
                (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i])) := by
              rw [hci_eq, hcji_eq]
              exact P.stepConfig_write_overwrite c (Ne.symm hji) hopj hopi
            have hdec_ow : ∀ k : Fin n, k ≠ j → ∀ v : V,
                PrefixDecidedFor P u (π' ++ [i]) k v ↔
                  PrefixDecidedFor P u (π' ++ [j] ++ [i]) k v :=
              fun k _ v => prefixDecidedFor_write_overwrite_iff P u π' hji hopj k v
            exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_i hsub_ji
              h_i h_ji hagree hdec_ow
          · have hcomm : P.stepConfig (P.stepConfig c i) j =
                P.stepConfig (P.stepConfig c j) i :=
              P.stepConfig_write_comm c hji ha hopi hopj
            have hagree : ConfigAgreeExcept i
                (P.runConfig (P.initConfig u) (π' ++ [i] ++ [j]))
                (P.runConfig (P.initConfig u) (π' ++ [j] ++ [i])) := by
              rw [hcij_eq, hcji_eq, hcomm]
              exact ⟨rfl, fun _ _ => rfl⟩
            exact contra_of_opp_mono_agreeExcept sol hn hclosed hsub_ij hsub_ji
              h_ij h_ji hagree hdec_swap

/-- **Exercise 12.17 supporting lemma** (Lynch 1996, p. 395, analogue of Lemma 12.7):
any finite prefix whose set of attainable decision vectors is disconnected can be
extended to a disconnected prefix ending with a step of any given process `i`. -/
theorem exercise_12_17_disconnected_extension
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    {u : Fin n → V} {π : List (Fin n)}
    (hdisc : ¬ VectorGraphConnected (AttainedAfter P u π)) (i : Fin n) :
    ∃ τ : List (Fin n), ¬ VectorGraphConnected (AttainedAfter P u (π ++ τ ++ [i])) := by
  have hex : ∃ y₀ y₁ : Fin n → V,
      AttainedAfter P u π y₀ ∧ AttainedAfter P u π y₁ ∧
      ¬ VectorReach (AttainedAfter P u π) y₀ y₁ := by
    by_contra hall
    apply hdisc
    intro x y hx hy
    by_contra hnr
    exact hall ⟨x, y, hx, hy, hnr⟩
  obtain ⟨y₀, y₁, hy₀, hy₁, hnr⟩ := hex
  let InComp : (Fin n → V) → Prop := VectorReach (AttainedAfter P u π) y₀
  have hclosed : ∀ a b, AttainedAfter P u π a → AttainedAfter P u π b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b) := by
    intro a b ha hb hadj
    have hab := VectorReach.of_differsAtMostOne ha hb hadj
    exact ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩
  have hbich : Bichromatic P u InComp π :=
    ⟨⟨y₀, hy₀, VectorReach.refl hy₀⟩, ⟨y₁, hy₁, hnr⟩⟩
  obtain ⟨τ, hτ⟩ := bichromatic_extension sol hn hclosed hbich i
  refine ⟨τ, ?_⟩
  intro hconn
  obtain ⟨⟨z₀, hz₀, hc₀⟩, ⟨z₁, hz₁, hc₁⟩⟩ := hτ
  have hreach_sub : VectorReach (AttainedAfter P u (π ++ τ ++ [i])) z₀ z₁ :=
    hconn z₀ z₁ hz₀ hz₁
  have hreach_top : VectorReach (AttainedAfter P u π) z₀ z₁ :=
    hreach_sub.mono (fun _ hz => attainedAfter_of_append P (attainedAfter_of_append P hz))
  exact hc₁ (hc₀.trans hreach_top)

private noncomputable def bichromaticChain
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop)
    (hclosed : ∀ a b, Attained P u a → Attained P u b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hinit : Bichromatic P u InComp []) :
    ℕ → { π : List (Fin n) // Bichromatic P u InComp π }
  | 0 => ⟨[], hinit⟩
  | k + 1 =>
      let prev := bichromaticChain sol hn u InComp hclosed hinit k
      let req := roundRobin (Nat.le_of_succ_le hn) k
      let hclosed_prev : ∀ a b, AttainedAfter P u prev.1 a → AttainedAfter P u prev.1 b →
          DiffersAtMostOne a b → (InComp a ↔ InComp b) :=
        fun a b ha hb hadj =>
          hclosed a b (attained_of_attainedAfter P ha) (attained_of_attainedAfter P hb) hadj
      let h := bichromatic_extension sol hn hclosed_prev prev.2 req
      ⟨prev.1 ++ Classical.choose h ++ [req], Classical.choose_spec h⟩

private theorem bichromaticChain_succ
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop)
    (hclosed : ∀ a b, Attained P u a → Attained P u b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hinit : Bichromatic P u InComp []) (k : ℕ) :
    ∃ τ : List (Fin n),
      (bichromaticChain sol hn u InComp hclosed hinit (k + 1)).1 =
        (bichromaticChain sol hn u InComp hclosed hinit k).1 ++ τ ++
          [roundRobin (Nat.le_of_succ_le hn) k] := by
  let prev := bichromaticChain sol hn u InComp hclosed hinit k
  let hclosed_prev : ∀ a b, AttainedAfter P u prev.1 a → AttainedAfter P u prev.1 b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b) :=
    fun a b ha hb hadj =>
      hclosed a b (attained_of_attainedAfter P ha) (attained_of_attainedAfter P hb) hadj
  exact ⟨Classical.choose (bichromatic_extension sol hn hclosed_prev prev.2
    (roundRobin (Nat.le_of_succ_le hn) k)), rfl⟩

private theorem bichromaticChain_length_lt_succ
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop)
    (hclosed : ∀ a b, Attained P u a → Attained P u b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hinit : Bichromatic P u InComp []) (k : ℕ) :
    (bichromaticChain sol hn u InComp hclosed hinit k).1.length <
      (bichromaticChain sol hn u InComp hclosed hinit (k + 1)).1.length := by
  obtain ⟨τ, hτ⟩ := bichromaticChain_succ sol hn u InComp hclosed hinit k
  rw [hτ, List.length_append, List.length_append]
  simp only [List.length_singleton]
  omega

private theorem bichromaticChain_length_mono
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop)
    (hclosed : ∀ a b, Attained P u a → Attained P u b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hinit : Bichromatic P u InComp []) {k m : ℕ} (hkm : k ≤ m) :
    (bichromaticChain sol hn u InComp hclosed hinit k).1.length ≤
      (bichromaticChain sol hn u InComp hclosed hinit m).1.length := by
  induction m with
  | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0
      exact Nat.le_refl _
  | succ m ih =>
      by_cases h : k = m + 1
      · subst h
        exact Nat.le_refl _
      · have hle : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkm h)
        exact Nat.le_trans (ih hle)
          (Nat.le_of_lt (bichromaticChain_length_lt_succ sol hn u InComp hclosed hinit m))

private theorem le_bichromaticChain_length
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop)
    (hclosed : ∀ a b, Attained P u a → Attained P u b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hinit : Bichromatic P u InComp []) (k : ℕ) :
    k ≤ (bichromaticChain sol hn u InComp hclosed hinit k).1.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hlt := bichromaticChain_length_lt_succ sol hn u InComp hclosed hinit k
      omega

private theorem bichromaticChain_getElem_succ
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop)
    (hclosed : ∀ a b, Attained P u a → Attained P u b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hinit : Bichromatic P u InComp []) (k t : ℕ)
    (ht : t < (bichromaticChain sol hn u InComp hclosed hinit k).1.length)
    (ht' : t < (bichromaticChain sol hn u InComp hclosed hinit (k + 1)).1.length) :
    (bichromaticChain sol hn u InComp hclosed hinit (k + 1)).1[t]'ht' =
      (bichromaticChain sol hn u InComp hclosed hinit k).1[t]'ht := by
  obtain ⟨τ, hτ⟩ := bichromaticChain_succ sol hn u InComp hclosed hinit k
  have h1 : (bichromaticChain sol hn u InComp hclosed hinit (k + 1)).1 =
      (bichromaticChain sol hn u InComp hclosed hinit k).1 ++
        (τ ++ [roundRobin (Nat.le_of_succ_le hn) k]) := by
    rw [hτ, List.append_assoc]
  exact (List.getElem_of_eq h1 ht').trans (List.getElem_append_left ht)

private theorem bichromaticChain_getElem_le
    (sol : ScheduledSolution D P) (hn : 2 ≤ n)
    (u : Fin n → V) (InComp : (Fin n → V) → Prop)
    (hclosed : ∀ a b, Attained P u a → Attained P u b →
      DiffersAtMostOne a b → (InComp a ↔ InComp b))
    (hinit : Bichromatic P u InComp []) {k m t : ℕ} (hkm : k ≤ m)
    (ht : t < (bichromaticChain sol hn u InComp hclosed hinit k).1.length)
    (ht' : t < (bichromaticChain sol hn u InComp hclosed hinit m).1.length) :
    (bichromaticChain sol hn u InComp hclosed hinit m).1[t]'ht' =
      (bichromaticChain sol hn u InComp hclosed hinit k).1[t]'ht := by
  induction m with
  | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0
      rfl
  | succ m ih =>
      by_cases h : k = m + 1
      · subst h
        rfl
      · have hle : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkm h)
        have htm : t < (bichromaticChain sol hn u InComp hclosed hinit m).1.length :=
          Nat.lt_of_lt_of_le ht (bichromaticChain_length_mono sol hn u InComp hclosed hinit hle)
        exact (bichromaticChain_getElem_succ sol hn u InComp hclosed hinit m t htm ht').trans
          (ih hle htm)

/-- **Theorem 12.15, Part 2** (Lynch 1996, p. 391):
for every input vector `u`, the Hamming-1 graph induced by `Attained P u` is connected
(faithfully covering `n = 0`, `n = 1`, and `n ≥ 2`). -/
theorem attained_connected
    (sol : ScheduledSolution D P) (u : Fin n → V) :
    VectorGraphConnected (Attained P u) := by
  by_cases hn2 : 2 ≤ n
  · have hn0 : 0 < n := Nat.le_of_succ_le hn2
    by_contra hdisc
    have hex : ∃ y₀ y₁ : Fin n → V,
        Attained P u y₀ ∧ Attained P u y₁ ∧ ¬ VectorReach (Attained P u) y₀ y₁ := by
      by_contra hall
      apply hdisc
      intro x y hx hy
      by_contra hnr
      exact hall ⟨x, y, hx, hy, hnr⟩
    obtain ⟨y₀, y₁, hy₀, hy₁, hnr⟩ := hex
    let InComp : (Fin n → V) → Prop := VectorReach (Attained P u) y₀
    have hclosed : ∀ a b, Attained P u a → Attained P u b →
        DiffersAtMostOne a b → (InComp a ↔ InComp b) := by
      intro a b ha hb hadj
      have hab := VectorReach.of_differsAtMostOne ha hb hadj
      exact ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩
    have hinit : Bichromatic P u InComp [] :=
      ⟨⟨y₀, (attainedAfter_nil_iff P u y₀).mpr hy₀, VectorReach.refl hy₀⟩,
       ⟨y₁, (attainedAfter_nil_iff P u y₁).mpr hy₁, hnr⟩⟩
    let chain := bichromaticChain sol hn2 u InComp hclosed hinit
    let σ : Schedule n := fun t =>
      (chain (t + 1)).1[t]'(
        Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
          (le_bichromaticChain_length sol hn2 u InComp hclosed hinit (t + 1)))
    have hσ_get : ∀ (k t : ℕ) (ht : t < (chain k).1.length),
        σ t = (chain k).1[t]'ht := by
      intro k t ht
      have ht1 : t < (chain (t + 1)).1.length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
          (le_bichromaticChain_length sol hn2 u InComp hclosed hinit (t + 1))
      rcases Nat.le_total (t + 1) k with hle | hle
      · exact (bichromaticChain_getElem_le sol hn2 u InComp hclosed hinit hle ht1 ht).symm
      · exact bichromaticChain_getElem_le sol hn2 u InComp hclosed hinit hle ht ht1
    have hσ_take_le : ∀ (k r : ℕ) (hr : r ≤ (chain k).1.length),
        Schedule.take σ r = (chain k).1.take r := by
      intro k r
      induction r with
      | zero =>
          intro _
          rfl
      | succ r ih =>
          intro hr
          have hlt : r < (chain k).1.length := hr
          change Schedule.take σ r ++ [σ r] = (chain k).1.take (r + 1)
          rw [ih (Nat.le_of_succ_le hr), hσ_get k r hlt]
          exact (List.take_succ_eq_append_getElem hlt).symm
    have hσ_take : ∀ k : ℕ, Schedule.take σ (chain k).1.length = (chain k).1 := by
      intro k
      rw [hσ_take_le k _ (Nat.le_refl _), List.take_length]
    have hfair : ∀ j : Fin n, Cofinal σ j := by
      intro j m
      let k : ℕ := j.val + m * n
      obtain ⟨τ, hτ⟩ := bichromaticChain_succ sol hn2 u InComp hclosed hinit k
      let t : ℕ := ((chain k).1 ++ τ).length
      have hreq : roundRobin hn0 k = j := by
        apply Fin.ext
        change (j.val + m * n) % n = j.val
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have ht_ge : t ≥ m := by
        have hmk : m ≤ k := by
          have hmul : m ≤ m * n := Nat.le_mul_of_pos_right m hn0
          omega
        have hklen : k ≤ (chain k).1.length :=
          le_bichromaticChain_length sol hn2 u InComp hclosed hinit k
        have hlen_le : (chain k).1.length ≤ t := by
          change (chain k).1.length ≤ ((chain k).1 ++ τ).length
          rw [List.length_append]
          exact Nat.le_add_right _ _
        exact Nat.le_trans (Nat.le_trans hmk hklen) hlen_le
      have ht_lt : t < (chain (k + 1)).1.length := by
        rw [hτ, List.length_append]
        simp only [List.length_singleton]
        exact Nat.lt_succ_self t
      refine ⟨t, ht_ge, ?_⟩
      rw [hσ_get (k + 1) t ht_lt]
      have ht_lt' : t < (((chain k).1 ++ τ) ++ [roundRobin hn0 k]).length := by
        rw [← hτ]
        exact ht_lt
      rw [List.getElem_of_eq hτ ht_lt, List.getElem_concat_length rfl ht_lt', hreq]
    have hdec : ∀ i : Fin n, ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v :=
      fun i => sol.progress u σ ∅ (by simp) (fun j _ => hfair j) i (hfair i)
    let T : ℕ := maxUpTo (fun r =>
      if hr : r < n then Classical.choose (hdec ⟨r, hr⟩) + 1 else 0) n
    let y : Fin n → V := fun i =>
      Classical.choose (Classical.choose_spec (hdec i)).2
    have hfull : PrefixDecidesVector P u (chain T).1 y := by
      intro i
      let rᵢ : ℕ := Classical.choose (hdec i)
      have hrᵢ_spec := Classical.choose_spec (hdec i)
      have hact : σ rᵢ = i := hrᵢ_spec.1
      have hval : P.execDecision u σ rᵢ = some (y i) := Classical.choose_spec hrᵢ_spec.2
      have hle : rᵢ + 1 ≤ T := by
        have hbound := le_maxUpTo (fun r =>
          if hr : r < n then Classical.choose (hdec ⟨r, hr⟩) + 1 else 0) n i.val i.isLt
        rw [dite_eq_left i.isLt] at hbound
        exact hbound
      have hTlen : T ≤ (chain T).1.length :=
        le_bichromaticChain_length sol hn2 u InComp hclosed hinit T
      have hlt : rᵢ < (chain T).1.length := by omega
      have hmem : P.execEvent u σ rᵢ ∈
          P.runEvents (P.initConfig u) (Schedule.take σ (chain T).1.length) :=
        P.execEvent_mem_runEvents_take u σ hlt
      rw [hσ_take T] at hmem
      exact ⟨P.execEvent u σ rᵢ, hmem,
        execEvent_decisionOf?_of_execDecision P u σ hact hval⟩
    exact not_bichromatic_of_prefixDecidesVector sol hn0 hfull (chain T).2
  · exact vectorGraphConnected_of_le_one (by omega) (Attained P u)

end Connectivity

/-! ## 5. Main Result: Theorem 12.15 (Lynch 1996, §12.5.3, p. 391) -/

section MainTheorem

variable {n : Nat} {Addr Val Local V : Type} [DecidableEq Addr]

/-- Scheduled form of **Theorem 12.15** (Lynch 1996, §12.5.3, p. 391). -/
theorem scheduled_theorem_12_15
    (D : DecisionMapping n V) (P : Program n Addr Val Local V)
    (sol : ScheduledSolution D P) :
    ∃ D' : DecisionMapping n V,
      (∀ w y, D'.allowed w y → D.allowed w y) ∧
      (∀ w w', DiffersAtOne w w' →
        ∃ y y', D'.allowed w y ∧ D'.allowed w' y' ∧ DiffersAtMostOne y y') ∧
      (∀ w, VectorGraphConnected (D'.allowed w)) := by
  refine ⟨attainedMapping sol, ?_, ?_, ?_⟩
  · intro w y hy
    exact attained_subset sol w y hy
  · intro w w' hadj
    exact attained_adjacent sol hadj
  · intro w
    exact attained_connected sol w

/-- **Theorem 12.15** (Lynch 1996, §12.5.3, p. 391; proved via Exercise 12.17, p. 395):
if a general decision mapping `D` over arbitrary port values `V` is solvable with
1-failure termination by a deterministic asynchronous atomic MWMR read/write program `P`,
then there exists a nonempty submapping `D'` with `D'(w) ⊆ D(w)` for every `w` such that:
1. whenever input vectors `w` and `w'` differ in exactly one coordinate, there exist
   `y ∈ D'(w)` and `y' ∈ D'(w')` differing in at most one coordinate; and
2. for every input vector `w`, the Hamming-1 graph defined by `D'(w)` is connected. -/
theorem theorem_12_15
    (D : DecisionMapping n V) (P : Program n Addr Val Local V)
    (hsol : Solves D P) :
    ∃ D' : DecisionMapping n V,
      (∀ w y, D'.allowed w y → D.allowed w y) ∧
      (∀ w w', DiffersAtOne w w' →
        ∃ y y', D'.allowed w y ∧ D'.allowed w' y' ∧ DiffersAtMostOne y y') ∧
      (∀ w, VectorGraphConnected (D'.allowed w)) :=
  scheduled_theorem_12_15 D P (schedule_contract D P hsol)

end MainTheorem

end DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping

import DistributedAlgorithms.SharedMemory.FischerS
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Partial Synchrony Progress and Sharpness for `FischerS` and Inner `S`

This module builds on the untimed operational semantics in
`DistributedAlgorithms.SharedMemory.FischerS` and formalizes the partial-synchrony
timed operational model, invariants, progress theorems, and strict negative controls
for both the standalone inner protocol `S` and the three-register combined protocol
`FischerS`.

## Timing Model

* Real-valued global time `now : ℝ` and per-process last-action timestamps
  `last : Fin n → ℝ`, wrapping the exact untimed `State n` (and `InnerState n`)
  and `Step` (and `InnerStep`) without altering action granularity.
* Timing parameters `TimingParams` specify `[checkLower, checkUpper]` for the outer
  ownership check (`checkTurn`) and `[regularLower, regularUpper]` for all other
  protocol-controlled actions. Only environment inputs `req` and `exit` are
  uncontrolled.
* `TimingParams.WellFormed` requires positive lower bounds and ordered intervals
  (`0 < regularLower ≤ regularUpper`, `0 < checkLower ≤ checkUpper`).
* `TimingParams.ProgressValid` adds the exact separation `regularUpper < checkLower`.
* Infinite timed executions start from an initial state (with arbitrary `n : Nat`
  and arbitrary initial `x : Option (Fin n)`) and have unbounded time (no extra
  fairness hypotheses).

## Main Results

1. **Generic Time-Divergence Machinery**: deadline well-formedness and a reusable
   `generic_must_step` lemma forcing any controlled task to execute before its upper
   deadline.
2. **Standalone Inner Protocol `S`**: explicit transferable inner rank descent
   lemmas (`inner_tryRank_step`, `inner_exitRank_step`) under `SoloInnerInv`, plus
   standalone one-concurrent timed trying progress (`inner_solo_trying_progress`,
   within `5 * regularUpper`) and unconditional timed exit progress
   (`inner_exit_progress`, within `2 * regularUpper`).
3. **Outer Protected Ownership & Inner Exclusivity**: under `ProgressValid`, phases
   `writeX` through `clearTurn` hold `turn = some i`, exclude all poised writers at
   `writeTurn`, enforce at most one active inner process, track `y = true` iff the
   holder is in `checkX / ready / crit / clearY`, and track `x = some i` across
   `readY .. ready`.
4. **Per-Process Exit Progress**: every exiting process reaches `rem` within
   `3 * regularUpper`, requiring only `WellFormed` and no bound on critical-section
   duration (`exit_progress`, `exit_progress_bounded`).
5. **Collective Trying Progress with Quantitative Early Horizon**: from any busy
   outer state without an inner/clear holder, all initial poised writers drain within
   `regularUpper` and the last writer checks successfully within `checkUpper`
   (`busy_turn_to_writeX_bounded`), yielding collective `trying_progress` (and
   quantitative `trying_progress_bounded` within `10 * regularUpper + 2 * checkUpper`).
6. **Strict Negative Controls & Sharpness**: mutual exclusion holds for all timing
   parameters (`timed_mutual_exclusion`), whereas whenever `WellFormed` and
   `checkLower ≤ regularUpper` (including the exact boundary `checkLower = regularUpper`),
   the exact 17-step `trapTrace` occurs as a valid finite timed execution
   (`timed_trapTrace_reachable`) and extends to an infinite time-divergent timed
   execution permanently trapped without any critical-section entry
   (`timed_trap_infinite_exec`, `twoProcess_sharp_boundary_counterexample`).
-/

namespace DistributedAlgorithms.SharedMemory.FischerS.Timed

/-! ## Section 1: Timing Parameters and Generic Time-Divergence Machinery -/

section TimingCore

/-- Timing bounds for the partial-synchrony wrapper:
`[checkLower, checkUpper]` for outer `checkTurn`, and
`[regularLower, regularUpper]` for all other locally controlled actions. -/
structure TimingParams where
  regularLower : ℝ
  regularUpper : ℝ
  checkLower : ℝ
  checkUpper : ℝ

/-- Basic parameter well-formedness: positive lower bounds and ordered intervals. -/
def TimingParams.WellFormed (p : TimingParams) : Prop :=
  0 < p.regularLower ∧ p.regularLower ≤ p.regularUpper ∧
  0 < p.checkLower ∧ p.checkLower ≤ p.checkUpper

/-- Strict partial-synchrony progress hypothesis: well-formed bounds together with
the exact separation `regularUpper < checkLower`. -/
def TimingParams.ProgressValid (p : TimingParams) : Prop :=
  p.WellFormed ∧ p.regularUpper < p.checkLower

theorem TimingParams.regularUpper_pos {p : TimingParams} (hp : p.WellFormed) :
    0 < p.regularUpper :=
  lt_of_lt_of_le hp.1 hp.2.1

theorem TimingParams.checkUpper_pos {p : TimingParams} (hp : p.WellFormed) :
    0 < p.checkUpper :=
  lt_of_lt_of_le hp.2.2.1 hp.2.2.2

/-- Lower time bound for locally controlled actions from a `FischerS` program counter. -/
@[simp] def lowerBound (p : TimingParams) : PC → ℝ
  | .checkTurn => p.checkLower
  | _ => p.regularLower

/-- Upper time bound for locally controlled actions from a `FischerS` program counter. -/
@[simp] def upperBound (p : TimingParams) : PC → ℝ
  | .checkTurn => p.checkUpper
  | _ => p.regularUpper

theorem lowerBound_pos {p : TimingParams} (hp : p.WellFormed) (pc : PC) :
    0 < lowerBound p pc := by
  cases pc <;> simp [lowerBound, hp.1, hp.2.2.1]

theorem upperBound_pos {p : TimingParams} (hp : p.WellFormed) (pc : PC) :
    0 < upperBound p pc := by
  cases pc <;> simp [upperBound, (TimingParams.regularUpper_pos hp), (TimingParams.checkUpper_pos hp)]

theorem lowerBound_le_upperBound {p : TimingParams} (hp : p.WellFormed) (pc : PC) :
    lowerBound p pc ≤ upperBound p pc := by
  cases pc <;> simp [lowerBound, upperBound, hp.2.1, hp.2.2.2]

/-- Classical least-witness principle on `Nat` using strong induction. -/
private theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hex : ∃ m < n, P m
      · obtain ⟨m, hmn, hm⟩ := hex
        exact ih m hmn hm
      · exact ⟨n, hn, fun m hmn hm => hex ⟨m, hmn, hm⟩⟩

/-- Generic must-step lemma from time divergence:
if a controlled task is active at index `k`, its deadline upper-bounds `now` while
active, and non-stepping transitions preserve both activity and the deadline, then
time divergence forces a first step `m ≥ k` with `now r ≤ deadline (σ k)` throughout
`[k, m]`. -/
theorem generic_must_step {α : Type*}
    (σ : Nat → α) (now : α → ℝ) (deadline : α → ℝ)
    (active : α → Prop) (stepped : Nat → Prop)
    (hmono : ∀ k, now (σ k) ≤ now (σ (k + 1)))
    (hdiv : ∀ T : ℝ, ∃ k, T < now (σ k))
    (hbound : ∀ k, active (σ k) → now (σ k) ≤ deadline (σ k))
    (hpres : ∀ k, active (σ k) → ¬ stepped k →
      active (σ (k + 1)) ∧ deadline (σ (k + 1)) = deadline (σ k))
    {k : Nat} (hact : active (σ k)) :
    ∃ m ≥ k, stepped m ∧
      (∀ r, k ≤ r → r < m → ¬ stepped r) ∧
      (∀ r, k ≤ r → r ≤ m →
        active (σ r) ∧ deadline (σ r) = deadline (σ k) ∧ now (σ r) ≤ deadline (σ k)) := by
  have hmono_le : ∀ a b, a ≤ b → now (σ a) ≤ now (σ b) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hmono _)
  have hex : ∃ d, stepped (k + d) := by
    by_contra hnone
    have hnot : ∀ d, ¬ stepped (k + d) := fun d hd => hnone ⟨d, hd⟩
    have hstay : ∀ d, active (σ (k + d)) ∧ deadline (σ (k + d)) = deadline (σ k) := by
      intro d
      induction d with
      | zero => exact ⟨hact, rfl⟩
      | succ d ih =>
          have hnext := hpres (k + d) ih.1 (hnot d)
          exact ⟨hnext.1, hnext.2.trans ih.2⟩
    obtain ⟨N, hN⟩ := hdiv (deadline (σ k))
    let M := max k N
    have hkM : k ≤ M := le_max_left k N
    have hNM : N ≤ M := le_max_right k N
    have hlt : deadline (σ k) < now (σ M) := lt_of_lt_of_le hN (hmono_le N M hNM)
    have hEq : k + (M - k) = M := Nat.add_sub_of_le hkM
    have hM := hstay (M - k)
    rw [hEq] at hM
    have hle : now (σ M) ≤ deadline (σ k) := hM.2 ▸ hbound M hM.1
    linarith
  obtain ⟨d, hd, hmin⟩ := exists_least_nat hex
  have hstay_upto : ∀ j, j ≤ d →
      active (σ (k + j)) ∧ deadline (σ (k + j)) = deadline (σ k) := by
    intro j hj
    induction j with
    | zero => exact ⟨hact, rfl⟩
    | succ j ih =>
        have hjd : j < d := by omega
        have hprev := ih (by omega)
        have hnext := hpres (k + j) hprev.1 (hmin j hjd)
        exact ⟨hnext.1, hnext.2.trans hprev.2⟩
  refine ⟨k + d, Nat.le_add_right k d, hd, ?_, ?_⟩
  · intro r hkr hrm
    have hEq : k + (r - k) = r := Nat.add_sub_of_le hkr
    rw [← hEq]
    exact hmin (r - k) (by omega)
  · intro r hkr hrm
    have hEq : k + (r - k) = r := Nat.add_sub_of_le hkr
    have hr := hstay_upto (r - k) (by omega)
    rw [hEq] at hr
    exact ⟨hr.1, hr.2, hr.2 ▸ hbound r hr.1⟩

/-- Determinism of finite untimed `FischerS` executions along a fixed action trace. -/
theorem exec_deterministic {n : Nat} {s s₁ s₂ : State n} {tr : List (Fin n × Action)}
    (h₁ : Exec s tr s₁) (h₂ : Exec s tr s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nil _ =>
      cases h₂
      rfl
  | cons hs₁ _ ih =>
      cases h₂ with
      | cons hs₂ hr₂ =>
          have ⟨_, hEq⟩ := step_deterministic hs₁ hs₂
          subst hEq
          exact ih hr₂

end TimingCore

/-! ## Section 2: Standalone Inner Protocol `S` — Rank Lemmas & Solo Timed Progress -/

section StandaloneInner

/-- Active inner phases of standalone `S` (from `writeX` through `clearY`;
excludes `rem` and `returning`, matching `PC.isInner` under `PC.project`). -/
@[simp] def innerIsActive : InnerPC → Prop
  | .rem | .returning => False
  | _ => True

/-- Phases of `S` in which `y = true` under solo inner execution (`checkX .. clearY`). -/
@[simp] def innerOwnsY : InnerPC → Prop
  | .checkX | .ready | .crit | .clearY => True
  | _ => False

/-- Phases of `S` in which `x = some i` under solo inner execution (`readY .. ready`). -/
@[simp] def innerOwnsX : InnerPC → Prop
  | .readY | .setY | .checkX | .ready => True
  | _ => False

/-- Exact trying-phase countdown rank in standalone inner protocol `S`. -/
@[simp] def innerTryRankOf : InnerPC → Nat
  | .writeX => 5
  | .readY => 4
  | .setY => 3
  | .checkX => 2
  | .ready => 1
  | _ => 0

/-- Exact exit-phase countdown rank in standalone inner protocol `S`. -/
@[simp] def innerExitRankOf : InnerPC → Nat
  | .clearY => 2
  | .returning => 1
  | _ => 0

theorem innerOwnsY_imp_active {pc : InnerPC} (h : innerOwnsY pc) : innerIsActive pc := by
  cases pc <;> simp at h ⊢

theorem innerOwnsX_imp_active {pc : InnerPC} (h : innerOwnsX pc) : innerIsActive pc := by
  cases pc <;> simp at h ⊢

theorem innerTryRankOf_le_five (pc : InnerPC) : innerTryRankOf pc ≤ 5 := by
  cases pc <;> decide

theorem innerExitRankOf_le_two (pc : InnerPC) : innerExitRankOf pc ≤ 2 := by
  cases pc <;> decide

/-- Inductive invariant of standalone inner protocol `S` under at-most-one-active
concurrency (`writeX` through `clearY`). -/
structure SoloInnerInv {n : Nat} (s : InnerState n) : Prop where
  atMostOneActive : ∀ i j : Fin n, innerIsActive (s.pc i) → innerIsActive (s.pc j) → i = j
  yTrue_iff : s.y = true ↔ ∃ i : Fin n, innerOwnsY (s.pc i)
  x_eq_of_ownsX : ∀ i : Fin n, innerOwnsX (s.pc i) → s.x = some i

theorem soloInnerInv_init {n : Nat} {s : InnerState n} (hinit : InnerInit s) :
    SoloInnerInv s where
  atMostOneActive := fun i _ hi _ => by rw [hinit.2 i] at hi; exact False.elim hi
  yTrue_iff := by
    constructor
    · intro hy; rw [hinit.1] at hy; cases hy
    · intro ⟨i, hi⟩; rw [hinit.2 i] at hi; exact False.elim hi
  x_eq_of_ownsX := fun i hi => by rw [hinit.2 i] at hi; exact False.elim hi

theorem soloInnerInv_y_false_of_active_not_ownsY {n : Nat} {s : InnerState n}
    (hinv : SoloInnerInv s) {i : Fin n}
    (hact : innerIsActive (s.pc i)) (hnot : ¬ innerOwnsY (s.pc i)) :
    s.y = false := by
  cases hy : s.y with
  | false => rfl
  | true =>
      obtain ⟨j, hj⟩ := hinv.yTrue_iff.mp hy
      have hij : j = i := hinv.atMostOneActive j i (innerOwnsY_imp_active hj) hact
      subst hij
      exact False.elim (hnot hj)

/-- Preservation of `SoloInnerInv` across any `InnerStep` whose target state obeys
at-most-one-active concurrency. -/
theorem soloInnerInv_step {n : Nat} {s s' : InnerState n} {k : Fin n} {a : InnerAction}
    (hinv : SoloInnerInv s) (hstep : InnerStep s k a s')
    (hsolo' : ∀ i j : Fin n, innerIsActive (s'.pc i) → innerIsActive (s'.pc j) → i = j) :
    SoloInnerInv s' := by
  cases hstep with
  | req hpc =>
      refine ⟨hsolo', ?_, ?_⟩
      · constructor
        · intro hy
          obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
          have hik : i ≠ k := by intro heq; subst heq; rw [hpc] at hi; exact hi
          exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
        · intro ⟨i, hi⟩
          have hik : i ≠ k := by intro heq; subst heq; simp at hi
          exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
      · intro i hi
        have hik : i ≠ k := by intro heq; subst heq; simp at hi
        exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
  | writeX hpc =>
      have hkAct : innerIsActive (s.pc k) := by rw [hpc]; trivial
      refine ⟨hsolo', ?_, ?_⟩
      · constructor
        · intro hy
          obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
          have hik : i = k := hinv.atMostOneActive i k (innerOwnsY_imp_active hi) hkAct
          subst hik; rw [hpc] at hi; exact False.elim hi
        · intro ⟨i, hi⟩
          have hik : i ≠ k := by intro heq; subst heq; simp at hi
          have hi' : innerOwnsY (s.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
          exact False.elim (hik (hinv.atMostOneActive i k (innerOwnsY_imp_active hi') hkAct))
      · intro i hi
        by_cases hik : i = k
        · subst hik; rfl
        · have hi' : innerOwnsX (s.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
          exact False.elim (hik (hinv.atMostOneActive i k (innerOwnsX_imp_active hi') hkAct))
  | readYFree hpc hy =>
      refine ⟨hsolo', ?_, ?_⟩
      · constructor
        · intro h; rw [hy] at h; cases h
        · intro ⟨i, hi⟩
          have hik : i ≠ k := by intro heq; subst heq; simp at hi
          have hi' : innerOwnsY (s.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
          have ht := hinv.yTrue_iff.mpr ⟨i, hi'⟩
          rw [hy] at ht; cases ht
      · intro i hi
        by_cases hik : i = k
        · subst hik; exact hinv.x_eq_of_ownsX i (by rw [hpc]; trivial)
        · exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
  | readYBusy hpc hy =>
      have hf := soloInnerInv_y_false_of_active_not_ownsY hinv
        (by rw [hpc]; trivial) (by rw [hpc]; simp)
      rw [hy] at hf; cases hf
  | setY hpc =>
      refine ⟨hsolo', ?_, ?_⟩
      · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => rfl⟩
      · intro i hi
        by_cases hik : i = k
        · subst hik; exact hinv.x_eq_of_ownsX i (by rw [hpc]; trivial)
        · exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
  | checkXOk hpc _ =>
      refine ⟨hsolo', ?_, ?_⟩
      · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => hinv.yTrue_iff.mpr ⟨k, by rw [hpc]; trivial⟩⟩
      · intro i hi
        by_cases hik : i = k
        · subst hik; exact hinv.x_eq_of_ownsX i (by rw [hpc]; trivial)
        · exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
  | checkXFail hpc hx =>
      exact False.elim (hx (hinv.x_eq_of_ownsX k (by rw [hpc]; trivial)))
  | enter hpc =>
      refine ⟨hsolo', ?_, ?_⟩
      · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => hinv.yTrue_iff.mpr ⟨k, by rw [hpc]; trivial⟩⟩
      · intro i hi
        have hik : i ≠ k := by intro heq; subst heq; simp at hi
        exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
  | exit hpc =>
      refine ⟨hsolo', ?_, ?_⟩
      · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => hinv.yTrue_iff.mpr ⟨k, by rw [hpc]; trivial⟩⟩
      · intro i hi
        have hik : i ≠ k := by intro heq; subst heq; simp at hi
        exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
  | clearY hpc =>
      have hkAct : innerIsActive (s.pc k) := by rw [hpc]; trivial
      refine ⟨hsolo', ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro ⟨i, hi⟩
          have hik : i ≠ k := by intro heq; subst heq; simp at hi
          have hi' : innerOwnsY (s.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
          exact False.elim (hik (hinv.atMostOneActive i k (innerOwnsY_imp_active hi') hkAct))
      · intro i hi
        have hik : i ≠ k := by intro heq; subst heq; simp at hi
        exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
  | ret hpc =>
      refine ⟨hsolo', ?_, ?_⟩
      · constructor
        · intro hy
          obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
          have hik : i ≠ k := by intro heq; subst heq; rw [hpc] at hi; exact hi
          exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
        · intro ⟨i, hi⟩
          have hik : i ≠ k := by intro heq; subst heq; simp at hi
          exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
      · intro i hi
        have hik : i ≠ k := by intro heq; subst heq; simp at hi
        exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)

/-- Explicit transferable inner rank descent lemma for trying phases of `S`:
under `SoloInnerInv`, every trying step of `i` strictly decreases `innerTryRankOf`
by `1`, reaching `.crit` when rank was `1` and remaining trying otherwise. -/
theorem inner_tryRank_step {n : Nat} {s s' : InnerState n} {i : Fin n} {a : InnerAction}
    (hinv : SoloInnerInv s) (htry : (s.pc i).isTrying) (hstep : InnerStep s i a s') :
    innerTryRankOf (s'.pc i) + 1 = innerTryRankOf (s.pc i) ∧
    (innerTryRankOf (s.pc i) = 1 → s'.pc i = .crit) ∧
    (innerTryRankOf (s.pc i) ≠ 1 → (s'.pc i).isTrying) := by
  cases hstep with
  | writeX hpc => simp [hpc]
  | readYFree hpc _ => simp [hpc]
  | readYBusy hpc hy =>
      have hf := soloInnerInv_y_false_of_active_not_ownsY hinv
        (by rw [hpc]; trivial) (by rw [hpc]; simp)
      rw [hy] at hf; cases hf
  | setY hpc => simp [hpc]
  | checkXOk hpc _ => simp [hpc]
  | checkXFail hpc hx =>
      exact False.elim (hx (hinv.x_eq_of_ownsX i (by rw [hpc]; trivial)))
  | enter hpc => simp [hpc]
  | req h | exit h | clearY h | ret h =>
      rw [h] at htry; exact False.elim htry

/-- Explicit transferable inner rank descent lemma for exit phases of `S`
(unconditional, requiring no concurrency bound). -/
theorem inner_exitRank_step {n : Nat} {s s' : InnerState n} {i : Fin n} {a : InnerAction}
    (hexit : (s.pc i).isExit) (hstep : InnerStep s i a s') :
    innerExitRankOf (s'.pc i) + 1 = innerExitRankOf (s.pc i) ∧
    (innerExitRankOf (s.pc i) = 1 → s'.pc i = .rem) ∧
    (innerExitRankOf (s.pc i) ≠ 1 → (s'.pc i).isExit) := by
  cases hstep with
  | clearY hpc => simp [hpc]
  | ret hpc => simp [hpc]
  | req h | writeX h | readYFree h _ | readYBusy h _ | setY h
  | checkXOk h _ | checkXFail h _ | enter h | exit h =>
      rw [h] at hexit; exact False.elim hexit

/-! ### Timed Wrapper for Standalone Inner Protocol `S` -/

/-- Timed state of standalone inner protocol `S`. -/
structure InnerTimedState (n : Nat) where
  core : InnerState n
  now : ℝ
  last : Fin n → ℝ

/-- Labels of timed transitions of standalone `S`. -/
inductive InnerTimedLabel (n : Nat) where
  | delay (t' : ℝ)
  | proc (i : Fin n) (a : InnerAction)

/-- Initial timed state predicate for standalone `S`. -/
def InnerTimedInit {n : Nat} (s : InnerTimedState n) : Prop :=
  InnerInit s.core ∧ ∀ i : Fin n, s.last i ≤ s.now

/-- Timed operational semantics for standalone `S` using `[regularLower, regularUpper]`
for all controlled inner actions. -/
inductive InnerTimedStep (p : TimingParams) {n : Nat} :
    InnerTimedState n → InnerTimedLabel n → InnerTimedState n → Prop where
  | delay {s : InnerTimedState n} {t' : ℝ}
      (hle : s.now ≤ t')
      (hdead : ∀ i : Fin n, (s.core.pc i).isControlled → t' ≤ s.last i + p.regularUpper) :
      InnerTimedStep p s (.delay t') { s with now := t' }
  | proc {s : InnerTimedState n} {i : Fin n} {a : InnerAction} {c' : InnerState n}
      (hstep : InnerStep s.core i a c')
      (hlower : a.isControlled → s.last i + p.regularLower ≤ s.now) :
      InnerTimedStep p s (.proc i a) { core := c', now := s.now, last := update s.last i s.now }

theorem innerTimedStep_cases {p : TimingParams} {n : Nat}
    {s s' : InnerTimedState n} {lbl : InnerTimedLabel n}
    (h : InnerTimedStep p s lbl s') :
    (∃ t', lbl = .delay t' ∧ s.now ≤ t' ∧
      (∀ i : Fin n, (s.core.pc i).isControlled → t' ≤ s.last i + p.regularUpper) ∧
      s' = { s with now := t' }) ∨
    (∃ i a, lbl = .proc i a ∧ InnerStep s.core i a s'.core ∧
      (a.isControlled → s.last i + p.regularLower ≤ s.now) ∧
      s'.now = s.now ∧ s'.last = update s.last i s.now) := by
  cases h with
  | delay hle hdead => exact Or.inl ⟨_, rfl, hle, hdead, rfl⟩
  | proc hstep hlower => exact Or.inr ⟨_, _, rfl, hstep, hlower, rfl, rfl⟩

/-- Infinite time-divergent execution of standalone inner protocol `S`. -/
structure InnerTimedExec (p : TimingParams) (n : Nat) where
  state : Nat → InnerTimedState n
  label : Nat → InnerTimedLabel n
  init : InnerTimedInit (state 0)
  step : ∀ k, InnerTimedStep p (state k) (label k) (state (k + 1))
  divergent : ∀ T : ℝ, ∃ k, T < (state k).now

/-- Deadline well-formedness invariant for standalone timed `S`. -/
def InnerTimedWellFormed (p : TimingParams) {n : Nat} (s : InnerTimedState n) : Prop :=
  ∀ i : Fin n, s.last i ≤ s.now ∧ ((s.core.pc i).isControlled → s.now ≤ s.last i + p.regularUpper)

theorem innerTimedWellFormed_init {p : TimingParams} {n : Nat}
    {s : InnerTimedState n} (hinit : InnerTimedInit s) :
    InnerTimedWellFormed p s := by
  intro i
  refine ⟨hinit.2 i, fun hctrl => ?_⟩
  rw [hinit.1.2 i] at hctrl
  exact False.elim hctrl

theorem innerTimedWellFormed_step {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) {s s' : InnerTimedState n} {lbl : InnerTimedLabel n}
    (hwf : InnerTimedWellFormed p s) (hstep : InnerTimedStep p s lbl s') :
    InnerTimedWellFormed p s' := by
  rcases innerTimedStep_cases hstep with
    ⟨t', _, hle, hdead, hs'⟩ | ⟨k, a, _, hcore, _, hnow, hlast⟩
  · subst hs'
    intro i
    exact ⟨le_trans (hwf i).1 hle, hdead i⟩
  · intro i
    rw [hnow, hlast]
    by_cases hik : i = k
    · subst hik
      rw [update_same]
      exact ⟨le_rfl, fun _ => by linarith [(TimingParams.regularUpper_pos hp)]⟩
    · rw [update_ne _ _ _ _ hik]
      refine ⟨(hwf i).1, fun hctrl => ?_⟩
      rw [innerStep_pc_ne hcore hik] at hctrl
      exact (hwf i).2 hctrl

theorem innerTimedExec_wellFormed {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : InnerTimedExec p n) (k : Nat) :
    InnerTimedWellFormed p (exec.state k) := by
  induction k with
  | zero => exact innerTimedWellFormed_init exec.init
  | succ k ih => exact innerTimedWellFormed_step hp ih (exec.step k)

theorem innerTimedExec_now_mono {p : TimingParams} {n : Nat}
    (exec : InnerTimedExec p n) (k : Nat) :
    (exec.state k).now ≤ (exec.state (k + 1)).now := by
  rcases innerTimedStep_cases (exec.step k) with
    ⟨_, _, hle, _, hs'⟩ | ⟨_, _, _, _, _, hnow, _⟩
  · rw [hs']; exact hle
  · rw [hnow]

/-- Must-step lemma for standalone timed `S`, instantiated directly from `generic_must_step`. -/
theorem innerTimed_must_step {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : InnerTimedExec p n)
    {k : Nat} {i : Fin n} (hctrl : ((exec.state k).core.pc i).isControlled) :
    ∃ m ≥ k, ∃ a : InnerAction,
      exec.label m = .proc i a ∧
      (exec.state m).core.pc i = (exec.state k).core.pc i ∧
      (exec.state m).now ≤ (exec.state k).last i + p.regularUpper := by
  have hgen := generic_must_step
    exec.state
    (fun s => s.now)
    (fun s => s.last i + p.regularUpper)
    (fun s => s.core.pc i = (exec.state k).core.pc i)
    (fun r => ∃ a, exec.label r = .proc i a)
    (innerTimedExec_now_mono exec)
    exec.divergent
    (fun r hact => by
      have hwf := innerTimedExec_wellFormed hp exec r i
      exact hwf.2 (by rw [hact]; exact hctrl))
    (fun r hact hnot => by
      rcases innerTimedStep_cases (exec.step r) with
        ⟨_, _, _, _, hs'⟩ | ⟨j, a, hlbl, hcore, _, _, hlast⟩
      · rw [hs']; exact ⟨hact, rfl⟩
      · have hij : i ≠ j := by
          intro heq; subst heq; exact hnot ⟨a, hlbl⟩
        refine ⟨(innerStep_pc_ne hcore hij).trans hact, ?_⟩
        rw [hlast, update_ne _ _ _ _ hij])
    rfl
  obtain ⟨m, hkm, ⟨a, hlbl⟩, _, hall⟩ := hgen
  have hm := hall m hkm le_rfl
  exact ⟨m, hkm, a, hlbl, hm.1, hm.2.2⟩

/-- One-concurrent execution condition for standalone inner protocol `S`:
at most one process is in an active inner phase (`writeX .. clearY`) at any time. -/
def InnerOneConcurrent {p : TimingParams} {n : Nat} (exec : InnerTimedExec p n) : Prop :=
  ∀ k (i j : Fin n),
    innerIsActive ((exec.state k).core.pc i) →
    innerIsActive ((exec.state k).core.pc j) → i = j

theorem innerTimedExec_soloInv {p : TimingParams} {n : Nat}
    (exec : InnerTimedExec p n) (hsolo : InnerOneConcurrent exec) (k : Nat) :
    SoloInnerInv (exec.state k).core := by
  induction k with
  | zero => exact soloInnerInv_init exec.init.1
  | succ k ih =>
      rcases innerTimedStep_cases (exec.step k) with
        ⟨_, _, _, _, hs'⟩ | ⟨_, _, _, hcore, _, _, _⟩
      · rw [hs']; exact ih
      · exact soloInnerInv_step ih hcore (hsolo (k + 1))

/-- Standalone one-concurrent trying progress for inner protocol `S` under exact
controlled timing bounds (no fairness hypotheses): a trying process enters `crit`
within `innerTryRankOf * regularUpper` (at most `5 * regularUpper`). -/
theorem inner_solo_trying_progress {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : InnerTimedExec p n)
    (hsolo : InnerOneConcurrent exec)
    {k : Nat} {i : Fin n} (htry : ((exec.state k).core.pc i).isTrying) :
    ∃ m ≥ k, (exec.state m).core.pc i = .crit ∧
      (exec.state m).now ≤
        (exec.state k).now + (innerTryRankOf ((exec.state k).core.pc i) : ℝ) * p.regularUpper := by
  suffices h : ∀ r k,
      ((exec.state k).core.pc i).isTrying →
      innerTryRankOf ((exec.state k).core.pc i) = r →
      ∃ m ≥ k, (exec.state m).core.pc i = .crit ∧
        (exec.state m).now ≤ (exec.state k).now + (r : ℝ) * p.regularUpper from
    h _ k htry rfl
  intro r
  induction r with
  | zero =>
      intro k htry hr
      cases hpc : (exec.state k).core.pc i <;> simp [hpc] at htry hr
  | succ r ih =>
      intro k htry hr
      have hctrl : ((exec.state k).core.pc i).isControlled := by
        cases hpc : (exec.state k).core.pc i <;> simp [hpc] at htry ⊢
      obtain ⟨m₁, hkm₁, a, hlbl, hpc₁, hnow₁⟩ := innerTimed_must_step hp exec hctrl
      have hstep₁ := exec.step m₁
      rw [hlbl] at hstep₁
      rcases innerTimedStep_cases hstep₁ with
        ⟨_, hcontra, _, _, _⟩ | ⟨j, a', heq, hcore, _, hnowNext, _⟩
      · cases hcontra
      · cases heq
        have htry₁ : ((exec.state m₁).core.pc i).isTrying := by rw [hpc₁]; exact htry
        have hinv₁ := innerTimedExec_soloInv exec hsolo m₁
        have ⟨hrank, hcrit, hnextTry⟩ := inner_tryRank_step hinv₁ htry₁ hcore
        have hrank₁ : innerTryRankOf ((exec.state m₁).core.pc i) = r + 1 := by
          rw [hpc₁]; exact hr
        have hlast_le : (exec.state k).last i ≤ (exec.state k).now :=
          (innerTimedExec_wellFormed hp exec k i).1
        have hnow_m1 : (exec.state (m₁ + 1)).now ≤ (exec.state k).now + p.regularUpper := by
          linarith
        cases r with
        | zero =>
            refine ⟨m₁ + 1, by omega, hcrit hrank₁, ?_⟩
            have hcast : ((0 + 1 : Nat) : ℝ) * p.regularUpper = p.regularUpper := by
              push_cast; ring
            linarith
        | succ r' =>
            have hnext_rank : innerTryRankOf ((exec.state (m₁ + 1)).core.pc i) = r' + 1 := by
              omega
            have hnext_t : ((exec.state (m₁ + 1)).core.pc i).isTrying :=
              hnextTry (by omega)
            obtain ⟨m₂, hm₁₂, hcrit₂, hnow₂⟩ := ih (m₁ + 1) hnext_t hnext_rank
            refine ⟨m₂, by omega, hcrit₂, ?_⟩
            have hcast : ((r' + 1 + 1 : Nat) : ℝ) * p.regularUpper =
                ((r' + 1 : Nat) : ℝ) * p.regularUpper + p.regularUpper := by
              push_cast; ring
            linarith

/-- One-concurrent trying progress with the region predicate from §24.3.
At most one process at a time is outside the remainder region, including any process
that is about to return. -/
theorem inner_one_concurrent_progress {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : InnerTimedExec p n)
    (hsolo : ∀ k i j, (exec.state k).core.pc i ≠ .rem →
      (exec.state k).core.pc j ≠ .rem → i = j)
    {k : Nat} {i : Fin n} (htry : ((exec.state k).core.pc i).isTrying) :
    ∃ m > k, (exec.state m).core.pc i = .crit ∧
      (exec.state m).now ≤
        (exec.state k).now + (innerTryRankOf ((exec.state k).core.pc i) : ℝ) * p.regularUpper := by
  have hactive : InnerOneConcurrent exec := by
    intro r j l hj hl
    exact hsolo r j l (fun h => by rw [h] at hj; exact hj)
      (fun h => by rw [h] at hl; exact hl)
  obtain ⟨m, hkm, hcrit, htime⟩ := inner_solo_trying_progress hp exec hactive htry
  have hne : m ≠ k := by
    intro h
    subst m
    rw [hcrit] at htry
    exact htry
  exact ⟨m, by omega, hcrit, htime⟩

/-- Standalone per-process exit progress for inner protocol `S` (unconditional,
requiring no concurrency restriction and no critical-section time bound):
any exiting process reaches `rem` within `innerExitRankOf * regularUpper`
(at most `2 * regularUpper`). -/
theorem inner_exit_progress {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : InnerTimedExec p n)
    {k : Nat} {i : Fin n} (hexit : ((exec.state k).core.pc i).isExit) :
    ∃ m ≥ k, (exec.state m).core.pc i = .rem ∧
      (exec.state m).now ≤
        (exec.state k).now + (innerExitRankOf ((exec.state k).core.pc i) : ℝ) * p.regularUpper := by
  suffices h : ∀ r k,
      ((exec.state k).core.pc i).isExit →
      innerExitRankOf ((exec.state k).core.pc i) = r →
      ∃ m ≥ k, (exec.state m).core.pc i = .rem ∧
        (exec.state m).now ≤ (exec.state k).now + (r : ℝ) * p.regularUpper from
    h _ k hexit rfl
  intro r
  induction r with
  | zero =>
      intro k hexit hr
      cases hpc : (exec.state k).core.pc i <;> simp [hpc] at hexit hr
  | succ r ih =>
      intro k hexit hr
      have hctrl : ((exec.state k).core.pc i).isControlled := by
        cases hpc : (exec.state k).core.pc i <;> simp [hpc] at hexit ⊢
      obtain ⟨m₁, hkm₁, a, hlbl, hpc₁, hnow₁⟩ := innerTimed_must_step hp exec hctrl
      have hstep₁ := exec.step m₁
      rw [hlbl] at hstep₁
      rcases innerTimedStep_cases hstep₁ with
        ⟨_, hcontra, _, _, _⟩ | ⟨j, a', heq, hcore, _, hnowNext, _⟩
      · cases hcontra
      · cases heq
        have hexit₁ : ((exec.state m₁).core.pc i).isExit := by rw [hpc₁]; exact hexit
        have ⟨hrank, hrem, hnextExit⟩ := inner_exitRank_step hexit₁ hcore
        have hrank₁ : innerExitRankOf ((exec.state m₁).core.pc i) = r + 1 := by
          rw [hpc₁]; exact hr
        have hlast_le : (exec.state k).last i ≤ (exec.state k).now :=
          (innerTimedExec_wellFormed hp exec k i).1
        have hnow_m1 : (exec.state (m₁ + 1)).now ≤ (exec.state k).now + p.regularUpper := by
          linarith
        cases r with
        | zero =>
            refine ⟨m₁ + 1, by omega, hrem hrank₁, ?_⟩
            have hcast : ((0 + 1 : Nat) : ℝ) * p.regularUpper = p.regularUpper := by
              push_cast; ring
            linarith
        | succ r' =>
            have hnext_rank : innerExitRankOf ((exec.state (m₁ + 1)).core.pc i) = r' + 1 := by
              omega
            have hnext_e : ((exec.state (m₁ + 1)).core.pc i).isExit :=
              hnextExit (by omega)
            obtain ⟨m₂, hm₁₂, hrem₂, hnow₂⟩ := ih (m₁ + 1) hnext_e hnext_rank
            refine ⟨m₂, by omega, hrem₂, ?_⟩
            have hcast : ((r' + 1 + 1 : Nat) : ℝ) * p.regularUpper =
                ((r' + 1 : Nat) : ℝ) * p.regularUpper + p.regularUpper := by
              push_cast; ring
            linarith

end StandaloneInner

/-! ## Section 3: Timed Operational Semantics for `FischerS` & Deadline Well-Formedness -/

section FischerSTimedModel

/-- Timed state of `FischerS`: exact untimed core state, current real time `now`,
and per-process last-action timestamp `last`. -/
structure TimedState (n : Nat) where
  core : State n
  now : ℝ
  last : Fin n → ℝ

/-- Explicit initial timed state parameterized by an arbitrary initial `x0`. -/
def TimedState.initWith (n : Nat) (x0 : Option (Fin n)) : TimedState n where
  core := State.initWith n x0
  now := 0
  last := fun _ => 0

/-- Timed initial-state predicate for `FischerS`. -/
def TimedInit {n : Nat} (s : TimedState n) : Prop :=
  Init s.core ∧ ∀ i : Fin n, s.last i ≤ s.now

theorem TimedState.initWith_isInit (n : Nat) (x0 : Option (Fin n)) :
    TimedInit (TimedState.initWith n x0) :=
  ⟨State.initWith_isInit n x0, fun _ => le_rfl⟩

/-- Labels of timed transitions of `FischerS`. -/
inductive TimedLabel (n : Nat) where
  | delay (t' : ℝ)
  | proc (i : Fin n) (a : Action)

/-- Timed transition relation for `FischerS`:
* `delay` advances `now` nondecreasingly while meeting every currently controlled
  task's upper deadline.
* `proc` executes the exact untimed `Step`, enforces the acting process's lower
  deadline if controlled, and updates only the acting process's timestamp to `now`
  (including user `req`/`exit` and repeated `pollTurnBusy`). -/
inductive TimedStep (p : TimingParams) {n : Nat} :
    TimedState n → TimedLabel n → TimedState n → Prop where
  | delay {s : TimedState n} {t' : ℝ}
      (hle : s.now ≤ t')
      (hdead : ∀ i : Fin n, (s.core.pc i).isControlled →
        t' ≤ s.last i + upperBound p (s.core.pc i)) :
      TimedStep p s (.delay t') { s with now := t' }
  | proc {s : TimedState n} {i : Fin n} {a : Action} {c' : State n}
      (hstep : Step s.core i a c')
      (hlower : a.isControlled → s.last i + lowerBound p (s.core.pc i) ≤ s.now) :
      TimedStep p s (.proc i a) { core := c', now := s.now, last := update s.last i s.now }

theorem timedStep_cases {p : TimingParams} {n : Nat}
    {s s' : TimedState n} {lbl : TimedLabel n}
    (h : TimedStep p s lbl s') :
    (∃ t', lbl = .delay t' ∧ s.now ≤ t' ∧
      (∀ i : Fin n, (s.core.pc i).isControlled →
        t' ≤ s.last i + upperBound p (s.core.pc i)) ∧
      s' = { s with now := t' }) ∨
    (∃ i a, lbl = .proc i a ∧ Step s.core i a s'.core ∧
      (a.isControlled → s.last i + lowerBound p (s.core.pc i) ≤ s.now) ∧
      s'.now = s.now ∧ s'.last = update s.last i s.now) := by
  cases h with
  | delay hle hdead => exact Or.inl ⟨_, rfl, hle, hdead, rfl⟩
  | proc hstep hlower => exact Or.inr ⟨_, _, rfl, hstep, hlower, rfl, rfl⟩

theorem timedStep_delay_inv {p : TimingParams} {n : Nat}
    {s s' : TimedState n} {t' : ℝ}
    (h : TimedStep p s (.delay t') s') :
    s.now ≤ t' ∧
    (∀ i : Fin n, (s.core.pc i).isControlled →
      t' ≤ s.last i + upperBound p (s.core.pc i)) ∧
    s' = { s with now := t' } := by
  cases h with
  | delay hle hdead => exact ⟨hle, hdead, rfl⟩

theorem timedStep_proc_inv {p : TimingParams} {n : Nat}
    {s s' : TimedState n} {i : Fin n} {a : Action}
    (h : TimedStep p s (.proc i a) s') :
    Step s.core i a s'.core ∧
    (a.isControlled → s.last i + lowerBound p (s.core.pc i) ≤ s.now) ∧
    s'.now = s.now ∧
    s'.last = update s.last i s.now := by
  cases h with
  | proc hstep hlower => exact ⟨hstep, hlower, rfl, rfl⟩

/-- Finite timed execution of `FischerS`. -/
inductive TimedFinExec (p : TimingParams) {n : Nat} :
    TimedState n → List (TimedLabel n) → TimedState n → Prop where
  | nil (s : TimedState n) : TimedFinExec p s [] s
  | cons {s₁ s₂ s₃ : TimedState n} {lbl : TimedLabel n} {tr : List (TimedLabel n)} :
      TimedStep p s₁ lbl s₂ → TimedFinExec p s₂ tr s₃ → TimedFinExec p s₁ (lbl :: tr) s₃

theorem TimedFinExec.trans {p : TimingParams} {n : Nat}
    {s₁ s₂ s₃ : TimedState n} {tr₁ tr₂ : List (TimedLabel n)}
    (h₁ : TimedFinExec p s₁ tr₁ s₂) (h₂ : TimedFinExec p s₂ tr₂ s₃) :
    TimedFinExec p s₁ (tr₁ ++ tr₂) s₃ :=
  match h₁ with
  | .nil _ => h₂
  | .cons hstep hrest => TimedFinExec.cons hstep (TimedFinExec.trans hrest h₂)

theorem TimedFinExec.snoc {p : TimingParams} {n : Nat}
    {s₁ s₂ s₃ : TimedState n} {tr : List (TimedLabel n)} {lbl : TimedLabel n}
    (h₁ : TimedFinExec p s₁ tr s₂) (h₂ : TimedStep p s₂ lbl s₃) :
    TimedFinExec p s₁ (tr ++ [lbl]) s₃ :=
  TimedFinExec.trans h₁ (TimedFinExec.cons h₂ (TimedFinExec.nil s₃))

/-- Extract the untimed action trace from a finite timed label list (forgetting delays). -/
def procTrace {n : Nat} : List (TimedLabel n) → List (Fin n × Action)
  | [] => []
  | .delay _ :: tr => procTrace tr
  | .proc i a :: tr => (i, a) :: procTrace tr

theorem timedFinExec_to_exec {p : TimingParams} {n : Nat}
    {s₁ s₂ : TimedState n} {tr : List (TimedLabel n)}
    (hexec : TimedFinExec p s₁ tr s₂) :
    Exec s₁.core (procTrace tr) s₂.core := by
  induction hexec with
  | nil s => exact Exec.nil s.core
  | cons hstep _ ih =>
      rcases timedStep_cases hstep with
        ⟨_, hlbl, _, _, hs'⟩ | ⟨i, a, hlbl, hcore, _, _, _⟩
      · subst hlbl; rw [hs'] at ih; exact ih
      · subst hlbl; exact Exec.cons hcore ih

/-- Reachable timed states of `FischerS`. -/
def TimedReachable (p : TimingParams) {n : Nat} (s : TimedState n) : Prop :=
  ∃ s₀ tr, TimedInit s₀ ∧ TimedFinExec p s₀ tr s

theorem TimedReachable.init {p : TimingParams} {n : Nat} {s₀ : TimedState n}
    (hinit : TimedInit s₀) : TimedReachable p s₀ :=
  ⟨s₀, [], hinit, TimedFinExec.nil s₀⟩

theorem TimedReachable.step {p : TimingParams} {n : Nat}
    {s s' : TimedState n} {lbl : TimedLabel n}
    (hr : TimedReachable p s) (hstep : TimedStep p s lbl s') :
    TimedReachable p s' := by
  obtain ⟨s₀, tr, hinit, hexec⟩ := hr
  exact ⟨s₀, tr ++ [lbl], hinit, hexec.snoc hstep⟩

theorem timedReachable_core_reachable {p : TimingParams} {n : Nat}
    {s : TimedState n} (hr : TimedReachable p s) : Reachable s.core := by
  obtain ⟨s₀, tr, hinit, hexec⟩ := hr
  exact ⟨s₀.core, procTrace tr, hinit.1, timedFinExec_to_exec hexec⟩

/-- Infinite time-divergent execution of `FischerS` starting from `TimedInit`. -/
structure TimedExec (p : TimingParams) (n : Nat) where
  state : Nat → TimedState n
  label : Nat → TimedLabel n
  init : TimedInit (state 0)
  step : ∀ k, TimedStep p (state k) (label k) (state (k + 1))
  divergent : ∀ T : ℝ, ∃ k, T < (state k).now

theorem TimedExec.reachable {p : TimingParams} {n : Nat}
    (exec : TimedExec p n) (k : Nat) : TimedReachable p (exec.state k) := by
  induction k with
  | zero => exact TimedReachable.init exec.init
  | succ k ih => exact ih.step (exec.step k)

theorem TimedExec.core_inv {p : TimingParams} {n : Nat}
    (exec : TimedExec p n) (k : Nat) : Inv (exec.state k).core :=
  inv_reachable (timedReachable_core_reachable (exec.reachable k))

/-- Timing-independent mutual exclusion control: mutual exclusion holds in every
timed execution for ANY `TimingParams` (even without `WellFormed` or `ProgressValid`). -/
theorem timed_mutual_exclusion {p : TimingParams} {n : Nat}
    (exec : TimedExec p n) (k : Nat) {i j : Fin n}
    (hi : (exec.state k).core.pc i = .crit)
    (hj : (exec.state k).core.pc j = .crit) : i = j :=
  fischerS_mutual_exclusion (timedReachable_core_reachable (exec.reachable k)) hi hj

/-- Deadline well-formedness invariant for timed `FischerS`:
every process timestamp satisfies `last i ≤ now`, and every controlled process
satisfies `now ≤ last i + upperBound p (pc i)`. -/
def TimedWellFormed (p : TimingParams) {n : Nat} (s : TimedState n) : Prop :=
  ∀ i : Fin n,
    s.last i ≤ s.now ∧
    ((s.core.pc i).isControlled → s.now ≤ s.last i + upperBound p (s.core.pc i))

theorem timedWellFormed_init {p : TimingParams} {n : Nat}
    {s : TimedState n} (hinit : TimedInit s) : TimedWellFormed p s := by
  intro i
  refine ⟨hinit.2 i, fun hctrl => ?_⟩
  rw [hinit.1.2.2 i] at hctrl
  exact False.elim hctrl

theorem timedWellFormed_step {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) {s s' : TimedState n} {lbl : TimedLabel n}
    (hwf : TimedWellFormed p s) (hstep : TimedStep p s lbl s') :
    TimedWellFormed p s' := by
  rcases timedStep_cases hstep with
    ⟨t', _, hle, hdead, hs'⟩ | ⟨k, a, _, hcore, _, hnow, hlast⟩
  · subst hs'
    intro i
    exact ⟨le_trans (hwf i).1 hle, hdead i⟩
  · intro i
    rw [hnow, hlast]
    by_cases hik : i = k
    · subst hik
      rw [update_same]
      exact ⟨le_rfl, fun _ => by linarith [upperBound_pos hp (s'.core.pc i)]⟩
    · rw [update_ne _ _ _ _ hik]
      refine ⟨(hwf i).1, fun hctrl => ?_⟩
      rw [step_pc_ne hcore hik] at hctrl ⊢
      exact (hwf i).2 hctrl

theorem timedWellFormed_finExec {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) {s₁ s₂ : TimedState n} {tr : List (TimedLabel n)}
    (hwf : TimedWellFormed p s₁) (hexec : TimedFinExec p s₁ tr s₂) :
    TimedWellFormed p s₂ := by
  induction hexec with
  | nil _ => exact hwf
  | cons hstep _ ih => exact ih (timedWellFormed_step hp hwf hstep)

theorem timedWellFormed_reachable {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) {s : TimedState n} (hr : TimedReachable p s) :
    TimedWellFormed p s := by
  obtain ⟨s₀, tr, hinit, hexec⟩ := hr
  exact timedWellFormed_finExec hp (timedWellFormed_init hinit) hexec

theorem timedExec_wellFormed {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : TimedExec p n) (k : Nat) :
    TimedWellFormed p (exec.state k) :=
  timedWellFormed_reachable hp (exec.reachable k)

theorem timedExec_now_mono {p : TimingParams} {n : Nat}
    (exec : TimedExec p n) (k : Nat) :
    (exec.state k).now ≤ (exec.state (k + 1)).now := by
  rcases timedStep_cases (exec.step k) with
    ⟨_, _, hle, _, hs'⟩ | ⟨_, _, _, _, _, hnow, _⟩
  · rw [hs']; exact hle
  · rw [hnow]

theorem timedExec_now_mono_le {p : TimingParams} {n : Nat}
    (exec : TimedExec p n) {a b : Nat} (hab : a ≤ b) :
    (exec.state a).now ≤ (exec.state b).now := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (timedExec_now_mono exec _)

/-- Must-step lemma for timed `FischerS`: any controlled process at index `k` must
execute a first `proc` step at some `m ≥ k`, preserving its `pc` and `last` on
`[k, m]` and executing no later than `last k i + upperBound p (pc k i)`. -/
theorem timedExec_must_step {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : TimedExec p n)
    {k : Nat} {i : Fin n} (hctrl : ((exec.state k).core.pc i).isControlled) :
    ∃ m ≥ k, ∃ a : Action,
      exec.label m = .proc i a ∧
      (∀ r, k ≤ r → r < m → ∀ a', exec.label r ≠ .proc i a') ∧
      (∀ r, k ≤ r → r ≤ m →
        (exec.state r).core.pc i = (exec.state k).core.pc i ∧
        (exec.state r).now ≤ (exec.state k).last i + upperBound p ((exec.state k).core.pc i)) := by
  have hgen := generic_must_step
    exec.state
    (fun s => s.now)
    (fun s => s.last i + upperBound p ((exec.state k).core.pc i))
    (fun s => s.core.pc i = (exec.state k).core.pc i)
    (fun r => ∃ a, exec.label r = .proc i a)
    (timedExec_now_mono exec)
    exec.divergent
    (fun r hact => by
      have hwf := timedExec_wellFormed hp exec r i
      have hle := hwf.2 (by rw [hact]; exact hctrl)
      simpa only [hact] using hle)
    (fun r hact hnot => by
      rcases timedStep_cases (exec.step r) with
        ⟨_, _, _, _, hs'⟩ | ⟨j, a, hlbl, hcore, _, _, hlast⟩
      · rw [hs']; exact ⟨hact, rfl⟩
      · have hij : i ≠ j := by
          intro heq; subst heq; exact hnot ⟨a, hlbl⟩
        refine ⟨(step_pc_ne hcore hij).trans hact, ?_⟩
        rw [hlast, update_ne _ _ _ _ hij])
    rfl
  obtain ⟨m, hkm, ⟨a, hlbl⟩, hnone, hall⟩ := hgen
  refine ⟨m, hkm, a, hlbl, ?_, ?_⟩
  · intro r hkr hrm a' heq
    exact hnone r hkr hrm ⟨a', heq⟩
  · intro r hkr hrm
    have hr := hall r hkr hrm
    exact ⟨hr.1, hr.2.2⟩

end FischerSTimedModel

/-! ## Section 4: Outer Protected Ownership and Exact Inner Invariants -/

section OuterAndInnerInvariants

/-- Outer protected-ownership phases (`writeX` through `clearTurn`). -/
@[simp] def holdsTurn : PC → Prop
  | .writeX | .readY | .setY | .checkX | .ready | .crit | .clearY | .clearTurn => True
  | _ => False

/-- Inner trying phases (`writeX` through `ready`). -/
@[simp] def isInnerTrying : PC → Prop
  | .writeX | .readY | .setY | .checkX | .ready => True
  | _ => False

/-- Phases where `y = true` under `ProgressValid` (`checkX`, `ready`, `crit`, `clearY`). -/
@[simp] def ownsY : PC → Prop
  | .checkX | .ready | .crit | .clearY => True
  | _ => False

/-- Phases where `x = some i` under `ProgressValid` (`readY`, `setY`, `checkX`, `ready`). -/
@[simp] def ownsX : PC → Prop
  | .readY | .setY | .checkX | .ready => True
  | _ => False

/-- Countdown rank for inner trying phases of `FischerS` (equals `innerTryRankOf ∘ PC.project`). -/
@[simp] def innerTryRank (pc : PC) : Nat :=
  innerTryRankOf pc.project

/-- Countdown rank for exit phases of `FischerS` (`clearY`, `clearTurn`, `returning`). -/
@[simp] def exitRank : PC → Nat
  | .clearY => 3
  | .clearTurn => 2
  | .returning => 1
  | _ => 0

theorem isInner_imp_holdsTurn {pc : PC} (h : pc.isInner) : holdsTurn pc := by
  cases pc <;> simp at h ⊢

theorem isInnerTrying_imp_holdsTurn {pc : PC} (h : isInnerTrying pc) : holdsTurn pc := by
  cases pc <;> simp at h ⊢

theorem ownsY_imp_holdsTurn {pc : PC} (h : ownsY pc) : holdsTurn pc := by
  cases pc <;> simp at h ⊢

theorem ownsX_imp_holdsTurn {pc : PC} (h : ownsX pc) : holdsTurn pc := by
  cases pc <;> simp at h ⊢

theorem canOwnTurn_iff_checkTurn_or_holdsTurn (pc : PC) :
    pc.canOwnTurn ↔ pc = .checkTurn ∨ holdsTurn pc := by
  cases pc <;> simp

theorem project_isActive_iff (pc : PC) : innerIsActive pc.project ↔ pc.isInner := by
  cases pc <;> simp

theorem project_ownsY_iff (pc : PC) : innerOwnsY pc.project ↔ ownsY pc := by
  cases pc <;> simp

theorem project_ownsX_iff (pc : PC) : innerOwnsX pc.project ↔ ownsX pc := by
  cases pc <;> simp

theorem project_isTrying_iff (pc : PC) : pc.project.isTrying ↔ isInnerTrying pc := by
  cases pc <;> simp

theorem isInnerTrying_controlled {pc : PC} (h : isInnerTrying pc) : pc.isControlled := by
  cases pc <;> simp at h ⊢

theorem isInnerTrying_upperBound {p : TimingParams} {pc : PC} (h : isInnerTrying pc) :
    upperBound p pc = p.regularUpper := by
  cases pc <;> simp at h ⊢

theorem exitRank_le_three (pc : PC) : exitRank pc ≤ 3 := by
  cases pc <;> decide

/-- Combined inductive invariant for timed `FischerS` under `ProgressValid`:
* Deadline well-formedness and untimed `TurnOwnerInv`.
* Age order: whenever `turn = some i` and `j` is poised at `writeTurn`, `last j ≤ last i`.
* Outer protected ownership: any process in `holdsTurn` (`writeX .. clearTurn`) owns
  `turn` and excludes all poised `writeTurn` processes.
* Exact inner register tracking: `y = true` iff some process is in `ownsY`
  (`checkX / ready / crit / clearY`), and `ownsX` (`readY .. ready`) implies `x = some i`. -/
structure TimedInv (p : TimingParams) {n : Nat} (s : TimedState n) : Prop where
  wellFormed : TimedWellFormed p s
  turnOwner : TurnOwnerInv s.core
  ageOrder : ∀ i j : Fin n, s.core.turn = some i → s.core.pc j = .writeTurn →
    s.last j ≤ s.last i
  holdsTurn_eq : ∀ i : Fin n, holdsTurn (s.core.pc i) → s.core.turn = some i
  holdsTurn_noWriteTurn : ∀ i j : Fin n, holdsTurn (s.core.pc i) → s.core.pc j ≠ .writeTurn
  yTrue_iff : s.core.y = true ↔ ∃ i : Fin n, ownsY (s.core.pc i)
  x_eq_of_ownsX : ∀ i : Fin n, ownsX (s.core.pc i) → s.core.x = some i

theorem TimedInv.atMostOneHoldsTurn {p : TimingParams} {n : Nat} {s : TimedState n}
    (hinv : TimedInv p s) {i j : Fin n}
    (hi : holdsTurn (s.core.pc i)) (hj : holdsTurn (s.core.pc j)) : i = j :=
  Option.some.inj ((hinv.holdsTurn_eq i hi).symm.trans (hinv.holdsTurn_eq j hj))

theorem TimedInv.atMostOneInner {p : TimingParams} {n : Nat} {s : TimedState n}
    (hinv : TimedInv p s) {i j : Fin n}
    (hi : (s.core.pc i).isInner) (hj : (s.core.pc j).isInner) : i = j :=
  hinv.atMostOneHoldsTurn (isInner_imp_holdsTurn hi) (isInner_imp_holdsTurn hj)

theorem TimedInv.y_false_of_holdsTurn_not_ownsY {p : TimingParams} {n : Nat} {s : TimedState n}
    (hinv : TimedInv p s) {i : Fin n}
    (hh : holdsTurn (s.core.pc i)) (hnot : ¬ ownsY (s.core.pc i)) : s.core.y = false := by
  cases hy : s.core.y with
  | false => rfl
  | true =>
      obtain ⟨j, hj⟩ := hinv.yTrue_iff.mp hy
      have hij : j = i := hinv.atMostOneHoldsTurn (ownsY_imp_holdsTurn hj) hh
      subst hij
      exact False.elim (hnot hj)

/-- Transfer of `TimedInv` to `SoloInnerInv` on the projected `S` state. -/
theorem TimedInv.project_soloInnerInv {p : TimingParams} {n : Nat} {s : TimedState n}
    (hinv : TimedInv p s) : SoloInnerInv (projectState s.core) where
  atMostOneActive := fun i j hi hj =>
    hinv.atMostOneInner
      ((project_isActive_iff (s.core.pc i)).mp hi)
      ((project_isActive_iff (s.core.pc j)).mp hj)
  yTrue_iff := by
    change s.core.y = true ↔ ∃ i : Fin n, innerOwnsY (s.core.pc i).project
    rw [hinv.yTrue_iff]
    constructor
    · intro ⟨i, hi⟩; exact ⟨i, (project_ownsY_iff _).mpr hi⟩
    · intro ⟨i, hi⟩; exact ⟨i, (project_ownsY_iff _).mp hi⟩
  x_eq_of_ownsX := fun i hi =>
    hinv.x_eq_of_ownsX i ((project_ownsX_iff (s.core.pc i)).mp hi)

theorem timedInv_init {p : TimingParams} {n : Nat} {s : TimedState n}
    (hinit : TimedInit s) : TimedInv p s where
  wellFormed := timedWellFormed_init hinit
  turnOwner := turnOwnerInv_init hinit.1
  ageOrder := fun _ _ ht _ => by rw [hinit.1.1] at ht; cases ht
  holdsTurn_eq := fun i hi => by rw [hinit.1.2.2 i] at hi; exact False.elim hi
  holdsTurn_noWriteTurn := fun i _ hi => by rw [hinit.1.2.2 i] at hi; exact False.elim hi
  yTrue_iff := by
    constructor
    · intro hy; rw [hinit.1.2.1] at hy; cases hy
    · intro ⟨i, hi⟩; rw [hinit.1.2.2 i] at hi; exact False.elim hi
  x_eq_of_ownsX := fun i hi => by rw [hinit.1.2.2 i] at hi; exact False.elim hi

private theorem ageOrder_of_same_turn {p : TimingParams} {n : Nat}
    {s : TimedState n} {c' : State n} {k : Fin n} {dst : PC}
    (hwf : TimedWellFormed p s)
    (hage : ∀ i j : Fin n, s.core.turn = some i → s.core.pc j = .writeTurn →
      s.last j ≤ s.last i)
    (hturn : c'.turn = s.core.turn)
    (hpc : c'.pc = update s.core.pc k dst)
    (hdst : dst ≠ .writeTurn) :
    ∀ i j : Fin n, c'.turn = some i → c'.pc j = .writeTurn →
      update s.last k s.now j ≤ update s.last k s.now i := by
  intro i j hti hpcj
  rw [hturn] at hti
  rw [hpc] at hpcj
  have hjk : j ≠ k := by
    intro heq
    subst heq
    rw [update_same] at hpcj
    exact hdst hpcj
  rw [update_ne _ _ _ _ hjk] at hpcj ⊢
  have hle : s.last j ≤ s.last i := hage i j hti hpcj
  by_cases hik : i = k
  · subst hik
    rw [update_same]
    exact le_trans hle (hwf i).1
  · rw [update_ne _ _ _ _ hik]
    exact hle

/-- Inductive preservation of `TimedInv` under `TimedStep` assuming `ProgressValid`. -/
theorem timedInv_step {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) {s s' : TimedState n} {lbl : TimedLabel n}
    (hinv : TimedInv p s) (hstep : TimedStep p s lbl s') : TimedInv p s' := by
  have hwf' := timedWellFormed_step hp.1 hinv.wellFormed hstep
  cases hstep with
  | delay _ _ =>
      exact
        { wellFormed := hwf'
          turnOwner := hinv.turnOwner
          ageOrder := hinv.ageOrder
          holdsTurn_eq := hinv.holdsTurn_eq
          holdsTurn_noWriteTurn := hinv.holdsTurn_noWriteTurn
          yTrue_iff := hinv.yTrue_iff
          x_eq_of_ownsX := hinv.x_eq_of_ownsX }
  | @proc k a c' hcore hlower =>
      have hturnOwn' := turnOwnerInv_step hinv.turnOwner hcore
      cases hcore with
      | req hpc =>
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro i j hi hwt
            have hik : i ≠ k := by intro h; subst h; simp at hi
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn i j
              (by simpa [update_ne _ _ _ _ hik] using hi)
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i ≠ k := by intro h; subst h; rw [hpc] at hi; exact hi
              exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | pollTurnEmpty hpc hturn =>
          have hnoHolds : ∀ i : Fin n, ¬ holdsTurn (update s.core.pc k .writeTurn i) := by
            intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            have ht := hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
            rw [hturn] at ht; cases ht
          refine ⟨hwf', hturnOwn',
            (fun _ _ ht _ => by rw [hturn] at ht; cases ht),
            fun i hi => False.elim (hnoHolds i hi),
            fun i _ hi => False.elim (hnoHolds i hi),
            ?_, ?_⟩
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i ≠ k := by intro h; subst h; rw [hpc] at hi; exact hi
              exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | pollTurnBusy hpc _ =>
          refine ⟨hwf', hturnOwn', ?_, hinv.holdsTurn_eq, hinv.holdsTurn_noWriteTurn,
            hinv.yTrue_iff, hinv.x_eq_of_ownsX⟩
          exact ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl
            (dst := .pollTurn) (by rw [← hpc, update_eq_self]) (by decide)
      | writeTurn hpc =>
          have hnoHolds : ∀ i : Fin n, ¬ holdsTurn (update s.core.pc k .checkTurn i) := by
            intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.holdsTurn_noWriteTurn i k
              (by simpa [update_ne _ _ _ _ hik] using hi) hpc
          refine ⟨hwf', hturnOwn', ?_,
            fun i hi => False.elim (hnoHolds i hi),
            fun i _ hi => False.elim (hnoHolds i hi),
            ?_, ?_⟩
          · intro i j hti _
            have hki : k = i := Option.some.inj hti
            subst hki
            have hwfj := (hwf' j).1
            simpa only [update_same] using hwfj
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i ≠ k := by intro h; subst h; rw [hpc] at hi; exact hi
              exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | checkTurnOk hpc hturn =>
          -- Core timed exclusion step: `regularUpper < checkLower` excludes all poised writers.
          have hlow : s.last k + p.checkLower ≤ s.now := by
            have hl := hlower trivial
            simpa only [hpc, lowerBound] using hl
          have hnoOldWT : ∀ j : Fin n, s.core.pc j ≠ .writeTurn := by
            intro j hwt
            have hage := hinv.ageOrder k j hturn hwt
            have hup : s.now ≤ s.last j + p.regularUpper := by
              have hu := (hinv.wellFormed j).2 (by rw [hwt]; trivial)
              simpa only [hwt, upperBound] using hu
            linarith [hp.2]
          have hnoNewWT : ∀ j : Fin n, update s.core.pc k .writeX j ≠ .writeTurn := by
            intro j hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hnoOldWT j (by simpa [update_ne _ _ _ _ hjk] using hwt)
          refine ⟨hwf', hturnOwn',
            fun _ j _ hwt => False.elim (hnoNewWT j hwt),
            ?_,
            fun _ j _ => hnoNewWT j,
            ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst hik; exact hturn
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i ≠ k := by intro h; subst h; rw [hpc] at hi; exact hi
              exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | checkTurnFail hpc _ =>
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro i j hi hwt
            have hik : i ≠ k := by intro h; subst h; simp at hi
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn i j
              (by simpa [update_ne _ _ _ _ hik] using hi)
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i ≠ k := by intro h; subst h; rw [hpc] at hi; exact hi
              exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | writeX hpc =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.holdsTurn_eq k hkHolds
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro _ j _ hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn k j hkHolds
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i = k := hinv.atMostOneHoldsTurn (ownsY_imp_holdsTurn hi) hkHolds
              subst hik; rw [hpc] at hi; exact False.elim hi
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              have hi' : ownsY (s.core.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
              exact False.elim (hik (hinv.atMostOneHoldsTurn (ownsY_imp_holdsTurn hi') hkHolds))
          · intro i hi
            by_cases hik : i = k
            · subst hik; rfl
            · have hi' : ownsX (s.core.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
              exact False.elim (hik (hinv.atMostOneHoldsTurn (ownsX_imp_holdsTurn hi') hkHolds))
      | readYFree hpc hy =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.holdsTurn_eq k hkHolds
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro _ j _ hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn k j hkHolds
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · constructor
            · intro h; rw [hy] at h; cases h
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              have hi' : ownsY (s.core.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
              have ht := hinv.yTrue_iff.mpr ⟨i, hi'⟩
              rw [hy] at ht; cases ht
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.x_eq_of_ownsX k (by rw [hpc]; trivial)
            · exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | readYBusy hpc hy =>
          have hf := hinv.y_false_of_holdsTurn_not_ownsY
            (by rw [hpc]; trivial) (by rw [hpc]; simp)
          rw [hy] at hf; cases hf
      | setY hpc =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.holdsTurn_eq k hkHolds
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro _ j _ hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn k j hkHolds
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => rfl⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.x_eq_of_ownsX k (by rw [hpc]; trivial)
            · exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | checkXOk hpc _ =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.holdsTurn_eq k hkHolds
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro _ j _ hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn k j hkHolds
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => hinv.yTrue_iff.mpr ⟨k, by rw [hpc]; trivial⟩⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.x_eq_of_ownsX k (by rw [hpc]; trivial)
            · exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | checkXFail hpc hx =>
          exact False.elim (hx (hinv.x_eq_of_ownsX k (by rw [hpc]; trivial)))
      | enter hpc =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.holdsTurn_eq k hkHolds
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro _ j _ hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn k j hkHolds
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => hinv.yTrue_iff.mpr ⟨k, by rw [hpc]; trivial⟩⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | exit hpc =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.holdsTurn_eq k hkHolds
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro _ j _ hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn k j hkHolds
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · exact ⟨fun _ => ⟨k, by simp⟩, fun _ => hinv.yTrue_iff.mpr ⟨k, by rw [hpc]; trivial⟩⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | clearY hpc =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i = k
            · subst i; exact hinv.holdsTurn_eq k hkHolds
            · exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro _ j _ hwt
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn k j hkHolds
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · constructor
            · intro h; cases h
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              have hi' : ownsY (s.core.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
              exact False.elim (hik (hinv.atMostOneHoldsTurn (ownsY_imp_holdsTurn hi') hkHolds))
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)
      | clearTurn hpc =>
          have hkHolds : holdsTurn (s.core.pc k) := by rw [hpc]; trivial
          have hnoHolds : ∀ i : Fin n, ¬ holdsTurn (update s.core.pc k .returning i) := by
            intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hik (hinv.atMostOneHoldsTurn
              (by simpa [update_ne _ _ _ _ hik] using hi) hkHolds)
          refine ⟨hwf', hturnOwn',
            (fun _ _ ht _ => by cases ht),
            fun i hi => False.elim (hnoHolds i hi),
            fun i _ hi => False.elim (hnoHolds i hi),
            ?_, ?_⟩
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i = k := hinv.atMostOneHoldsTurn (ownsY_imp_holdsTurn hi) hkHolds
              subst hik; rw [hpc] at hi; exact False.elim hi
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              have hi' : ownsY (s.core.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
              exact False.elim (hik (hinv.atMostOneHoldsTurn (ownsY_imp_holdsTurn hi') hkHolds))
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            have hi' : ownsX (s.core.pc i) := by simpa [update_ne _ _ _ _ hik] using hi
            exact False.elim (hik (hinv.atMostOneHoldsTurn (ownsX_imp_holdsTurn hi') hkHolds))
      | ret hpc =>
          refine ⟨hwf', hturnOwn',
            ageOrder_of_same_turn hinv.wellFormed hinv.ageOrder rfl rfl (by decide),
            ?_, ?_, ?_, ?_⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.holdsTurn_eq i (by simpa [update_ne _ _ _ _ hik] using hi)
          · intro i j hi hwt
            have hik : i ≠ k := by intro h; subst h; simp at hi
            have hjk : j ≠ k := by intro h; subst h; simp at hwt
            exact hinv.holdsTurn_noWriteTurn i j
              (by simpa [update_ne _ _ _ _ hik] using hi)
              (by simpa [update_ne _ _ _ _ hjk] using hwt)
          · constructor
            · intro hy
              obtain ⟨i, hi⟩ := hinv.yTrue_iff.mp hy
              have hik : i ≠ k := by intro h; subst h; rw [hpc] at hi; exact hi
              exact ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
            · intro ⟨i, hi⟩
              have hik : i ≠ k := by intro h; subst h; simp at hi
              exact hinv.yTrue_iff.mpr ⟨i, by simpa [update_ne _ _ _ _ hik] using hi⟩
          · intro i hi
            have hik : i ≠ k := by intro h; subst h; simp at hi
            exact hinv.x_eq_of_ownsX i (by simpa [update_ne _ _ _ _ hik] using hi)

theorem timedInv_finExec {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) {s₁ s₂ : TimedState n} {tr : List (TimedLabel n)}
    (hinv : TimedInv p s₁) (hexec : TimedFinExec p s₁ tr s₂) : TimedInv p s₂ := by
  induction hexec with
  | nil _ => exact hinv
  | cons hstep _ ih => exact ih (timedInv_step hp hinv hstep)

theorem timedInv_reachable {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) {s : TimedState n} (hr : TimedReachable p s) : TimedInv p s := by
  obtain ⟨s₀, tr, hinit, hexec⟩ := hr
  exact timedInv_finExec hp (timedInv_init hinit) hexec

theorem timedExec_inv {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) (exec : TimedExec p n) (k : Nat) :
    TimedInv p (exec.state k) :=
  timedInv_reachable hp (exec.reachable k)

/-- Outer protected ownership theorem: along any reachable state under `ProgressValid`,
any process in `writeX .. clearTurn` holds `turn` and excludes all poised `writeTurn` writers. -/
theorem outer_protected_ownership {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) {s : TimedState n} (hr : TimedReachable p s)
    {i : Fin n} (hh : holdsTurn (s.core.pc i)) :
    s.core.turn = some i ∧ ∀ j : Fin n, s.core.pc j ≠ .writeTurn :=
  let hinv := timedInv_reachable hp hr
  ⟨hinv.holdsTurn_eq i hh, fun j => hinv.holdsTurn_noWriteTurn i j hh⟩

/-- At most one process can be active in the inner protocol (`writeX .. clearY`)
in any reachable state under `ProgressValid`. -/
theorem at_most_one_inner {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) {s : TimedState n} (hr : TimedReachable p s)
    {i j : Fin n} (hi : (s.core.pc i).isInner) (hj : (s.core.pc j).isInner) :
    i = j :=
  (timedInv_reachable hp hr).atMostOneInner hi hj

end OuterAndInnerInvariants

/-! ## Section 5: Inner Advancement and Per-Process Exit Progress in `FischerS` -/

section InnerAndExitProgress

private theorem action_project_of_innerTrying {n : Nat} {s s' : State n} {i : Fin n}
    {a : Action} (hstep : Step s i a s') (hin : isInnerTrying (s.pc i)) :
    ∃ ia : InnerAction, a.project = some ia := by
  cases hstep with
  | writeX _ => exact ⟨.writeX, rfl⟩
  | readYFree _ _ => exact ⟨.readYFree, rfl⟩
  | readYBusy _ _ => exact ⟨.readYBusy, rfl⟩
  | setY _ => exact ⟨.setY, rfl⟩
  | checkXOk _ _ => exact ⟨.checkXOk, rfl⟩
  | checkXFail _ _ => exact ⟨.checkXFail, rfl⟩
  | enter _ => exact ⟨.enter, rfl⟩
  | req h | pollTurnEmpty h _ | pollTurnBusy h _ | writeTurn h | checkTurnOk h _
  | checkTurnFail h _ | exit h | clearY h | clearTurn h | ret h =>
      rw [h] at hin; exact False.elim hin

/-- Local inner trying rank descent in `FischerS`, transferred directly from
`inner_tryRank_step` via `projectState`. -/
theorem inner_trying_step_rank {p : TimingParams} {n : Nat}
    {s : TimedState n} {c' : State n} {i : Fin n} {a : Action}
    (hinv : TimedInv p s) (hin : isInnerTrying (s.core.pc i)) (hstep : Step s.core i a c') :
    innerTryRank (c'.pc i) + 1 = innerTryRank (s.core.pc i) ∧
    (innerTryRank (s.core.pc i) = 1 → c'.pc i = .crit) ∧
    (innerTryRank (s.core.pc i) ≠ 1 → isInnerTrying (c'.pc i)) := by
  obtain ⟨ia, hproj⟩ := action_project_of_innerTrying hstep hin
  have histep := step_project_step hstep hproj
  have hsolo := hinv.project_soloInnerInv
  have htryP : ((projectState s.core).pc i).isTrying :=
    (project_isTrying_iff (s.core.pc i)).mpr hin
  have ⟨hrank, hcrit, hnext⟩ := inner_tryRank_step hsolo htryP histep
  refine ⟨hrank, ?_, ?_⟩
  · intro h1
    exact (PC.project_eq_crit_iff (c'.pc i)).mp (hcrit h1)
  · intro hne
    exact (project_isTrying_iff (c'.pc i)).mp (hnext hne)

/-- Sole inner trying progress in `FischerS`: once a process reaches any inner trying
phase (`writeX .. ready`), it enters `crit` within `innerTryRank * regularUpper`
(at most `5 * regularUpper`). -/
theorem inner_trying_progress {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) (exec : TimedExec p n)
    {k : Nat} {i : Fin n} (hin : isInnerTrying ((exec.state k).core.pc i)) :
    ∃ m ≥ k, (exec.state m).core.pc i = .crit ∧
      (exec.state m).now ≤
        (exec.state k).now + (innerTryRank ((exec.state k).core.pc i) : ℝ) * p.regularUpper := by
  suffices h : ∀ r k,
      isInnerTrying ((exec.state k).core.pc i) →
      innerTryRank ((exec.state k).core.pc i) = r →
      ∃ m ≥ k, (exec.state m).core.pc i = .crit ∧
        (exec.state m).now ≤ (exec.state k).now + (r : ℝ) * p.regularUpper from
    h _ k hin rfl
  intro r
  induction r with
  | zero =>
      intro k hin hr
      cases hpc : (exec.state k).core.pc i <;> simp [hpc] at hin hr
  | succ r ih =>
      intro k hin hr
      have hctrl := isInnerTrying_controlled hin
      obtain ⟨m₁, hkm₁, a, hlbl, _, hall⟩ := timedExec_must_step hp.1 exec hctrl
      have hm₁ := hall m₁ hkm₁ le_rfl
      have hstep₁ := exec.step m₁
      rw [hlbl] at hstep₁
      have ⟨hcore, _, hnowNext, _⟩ := timedStep_proc_inv hstep₁
      have hin₁ : isInnerTrying ((exec.state m₁).core.pc i) := by rw [hm₁.1]; exact hin
      have ⟨hrank, hcrit, hnext⟩ := inner_trying_step_rank (timedExec_inv hp exec m₁) hin₁ hcore
      have hrank₁ : innerTryRank ((exec.state m₁).core.pc i) = r + 1 := by
        rw [hm₁.1]; exact hr
      have hlast_le : (exec.state k).last i ≤ (exec.state k).now :=
        (timedExec_wellFormed hp.1 exec k i).1
      have hub : upperBound p ((exec.state k).core.pc i) = p.regularUpper :=
        isInnerTrying_upperBound hin
      have hnow_m1 : (exec.state (m₁ + 1)).now ≤ (exec.state k).now + p.regularUpper := by
        linarith [hm₁.2]
      cases r with
      | zero =>
          refine ⟨m₁ + 1, by omega, hcrit hrank₁, ?_⟩
          have hcast : ((0 + 1 : Nat) : ℝ) * p.regularUpper = p.regularUpper := by
            push_cast; ring
          linarith
      | succ r' =>
          have hnext_rank : innerTryRank ((exec.state (m₁ + 1)).core.pc i) = r' + 1 := by omega
          have hnext_in : isInnerTrying ((exec.state (m₁ + 1)).core.pc i) := hnext (by omega)
          obtain ⟨m₂, hm₁₂, hcrit₂, hnow₂⟩ := ih (m₁ + 1) hnext_in hnext_rank
          refine ⟨m₂, by omega, hcrit₂, ?_⟩
          have hcast : ((r' + 1 + 1 : Nat) : ℝ) * p.regularUpper =
              ((r' + 1 : Nat) : ℝ) * p.regularUpper + p.regularUpper := by
            push_cast; ring
          linarith

private theorem exit_step_rank {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hexit : (s.pc i).isExit) (hstep : Step s i a s') :
    exitRank (s'.pc i) + 1 = exitRank (s.pc i) ∧
    (exitRank (s.pc i) = 1 → s'.pc i = .rem) ∧
    (exitRank (s.pc i) ≠ 1 → (s'.pc i).isExit) := by
  cases hstep with
  | clearY hpc => simp [hpc]
  | clearTurn hpc => simp [hpc]
  | ret hpc => simp [hpc]
  | req h | pollTurnEmpty h _ | pollTurnBusy h _ | writeTurn h | checkTurnOk h _
  | checkTurnFail h _ | writeX h | readYFree h _ | readYBusy h _ | setY h
  | checkXOk h _ | checkXFail h _ | enter h | exit h =>
      rw [h] at hexit; exact False.elim hexit

/-- Quantitative per-process exit progress in `FischerS`:
for ANY exiting process `i`, requiring only `p.WellFormed` (and no bound on how long
any environment spends in `crit`), `i` returns to `.rem` within `exitRank * regularUpper`
(at most `3 * regularUpper`). -/
theorem exit_progress_bounded {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : TimedExec p n)
    {k : Nat} {i : Fin n} (hexit : ((exec.state k).core.pc i).isExit) :
    ∃ m ≥ k, (exec.state m).core.pc i = .rem ∧
      (exec.state m).now ≤
        (exec.state k).now + (exitRank ((exec.state k).core.pc i) : ℝ) * p.regularUpper := by
  suffices h : ∀ r k,
      ((exec.state k).core.pc i).isExit →
      exitRank ((exec.state k).core.pc i) = r →
      ∃ m ≥ k, (exec.state m).core.pc i = .rem ∧
        (exec.state m).now ≤ (exec.state k).now + (r : ℝ) * p.regularUpper from
    h _ k hexit rfl
  intro r
  induction r with
  | zero =>
      intro k hexit hr
      cases hpc : (exec.state k).core.pc i <;> simp [hpc] at hexit hr
  | succ r ih =>
      intro k hexit hr
      have hctrl : ((exec.state k).core.pc i).isControlled := by
        cases hpc : (exec.state k).core.pc i <;> simp [hpc] at hexit ⊢
      have hub : upperBound p ((exec.state k).core.pc i) = p.regularUpper := by
        cases hpc : (exec.state k).core.pc i <;> simp [hpc] at hexit ⊢
      obtain ⟨m₁, hkm₁, a, hlbl, _, hall⟩ := timedExec_must_step hp exec hctrl
      have hm₁ := hall m₁ hkm₁ le_rfl
      have hstep₁ := exec.step m₁
      rw [hlbl] at hstep₁
      have ⟨hcore, _, hnowNext, _⟩ := timedStep_proc_inv hstep₁
      have hexit₁ : ((exec.state m₁).core.pc i).isExit := by rw [hm₁.1]; exact hexit
      have ⟨hrank, hrem, hnext⟩ := exit_step_rank hexit₁ hcore
      have hrank₁ : exitRank ((exec.state m₁).core.pc i) = r + 1 := by rw [hm₁.1]; exact hr
      have hlast_le : (exec.state k).last i ≤ (exec.state k).now :=
        (timedExec_wellFormed hp exec k i).1
      have hnow_m1 : (exec.state (m₁ + 1)).now ≤ (exec.state k).now + p.regularUpper := by
        linarith [hm₁.2]
      cases r with
      | zero =>
          refine ⟨m₁ + 1, by omega, hrem hrank₁, ?_⟩
          have hcast : ((0 + 1 : Nat) : ℝ) * p.regularUpper = p.regularUpper := by
            push_cast; ring
          linarith
      | succ r' =>
          have hnext_rank : exitRank ((exec.state (m₁ + 1)).core.pc i) = r' + 1 := by omega
          have hnext_e : ((exec.state (m₁ + 1)).core.pc i).isExit := hnext (by omega)
          obtain ⟨m₂, hm₁₂, hrem₂, hnow₂⟩ := ih (m₁ + 1) hnext_e hnext_rank
          refine ⟨m₂, by omega, hrem₂, ?_⟩
          have hcast : ((r' + 1 + 1 : Nat) : ℝ) * p.regularUpper =
              ((r' + 1 : Nat) : ℝ) * p.regularUpper + p.regularUpper := by
            push_cast; ring
          linarith

/-- Per-process exit progress in `FischerS` (requiring only `p.WellFormed` and no
critical-section bound). -/
theorem exit_progress {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : TimedExec p n)
    {k : Nat} {i : Fin n} (hexit : ((exec.state k).core.pc i).isExit) :
    ∃ m > k, (exec.state m).core.pc i = .rem := by
  obtain ⟨m, hkm, hrem, _⟩ := exit_progress_bounded hp exec hexit
  have hne : m ≠ k := by
    intro heq
    subst heq
    rw [hrem] at hexit
    exact hexit
  exact ⟨m, by omega, hrem⟩

end InnerAndExitProgress

/-! ## Section 6: Outer Liveness, Quantitative Early Horizon, and `trying_progress` -/

section OuterLiveness

private theorem trying_stays_trying_or_crit {n : Nat} {s s' : State n} {i j : Fin n} {a : Action}
    (htry : (s.pc i).isTrying) (hstep : Step s j a s') :
    (s'.pc i).isTrying ∨ s'.pc i = .crit := by
  by_cases hij : i = j
  · subst hij
    cases hstep with
    | enter _ => exact Or.inr (by simp)
    | pollTurnBusy hpc _ => exact Or.inl (by rw [hpc]; trivial)
    | pollTurnEmpty _ _ | writeTurn _ | checkTurnOk _ _
    | checkTurnFail _ _ | writeX _ | readYFree _ _ | readYBusy _ _ | setY _
    | checkXOk _ _ | checkXFail _ _ =>
        exact Or.inl (by simp)
    | req h | exit h | clearY h | clearTurn h | ret h =>
        rw [h] at htry; exact False.elim htry
  · rw [step_pc_ne hstep hij]
    exact Or.inl htry

private theorem step_to_holdsTurn_only_checkTurnOk {n : Nat} {s s' : State n}
    {k j : Fin n} {a : Action}
    (hstep : Step s k a s') (hnew : holdsTurn (s'.pc j)) (hold : ¬ holdsTurn (s.pc j)) :
    j = k ∧ a = .checkTurnOk ∧ s'.pc k = .writeX := by
  by_cases hjk : j = k
  · subst hjk
    cases hstep with
    | checkTurnOk _ _ => exact ⟨rfl, rfl, by simp⟩
    | pollTurnBusy _ _ => exact False.elim (hold hnew)
    | writeX hpc | readYFree hpc _ | readYBusy hpc _ | setY hpc | checkXOk hpc _
    | checkXFail hpc _ | enter hpc | exit hpc | clearY hpc | clearTurn hpc =>
        exact False.elim (hold (by rw [hpc]; trivial))
    | req _ | pollTurnEmpty _ _ | writeTurn _ | checkTurnFail _ _ | ret _ =>
        simp at hnew
  · rw [step_pc_ne hstep hjk] at hnew
    exact False.elim (hold hnew)

/-- Discharge an extant inner/outer exit (`clearY` or `clearTurn`) to `turn = none`
within `2 * regularUpper`. -/
private theorem clearExit_to_empty_turn {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : TimedExec p n)
    {k : Nat} {h : Fin n}
    (hcl : (exec.state k).core.pc h = .clearY ∨ (exec.state k).core.pc h = .clearTurn) :
    ∃ k₁ ≥ k, (exec.state k₁).core.turn = none ∧
      (exec.state k₁).now ≤ (exec.state k).now + 2 * p.regularUpper := by
  have clearTurn_case : ∀ a, (exec.state a).core.pc h = .clearTurn →
      ∃ k₁ ≥ a, (exec.state k₁).core.turn = none ∧
        (exec.state k₁).now ≤ (exec.state a).now + p.regularUpper := by
    intro a hpc
    obtain ⟨m, ham, act, hlbl, _, hall⟩ :=
      timedExec_must_step hp exec (by rw [hpc]; trivial)
    have hm := hall m ham le_rfl
    have hstep := exec.step m
    rw [hlbl] at hstep
    have ⟨hcore, _, hnowNext, _⟩ := timedStep_proc_inv hstep
    have hpc_m : (exec.state m).core.pc h = .clearTurn := hm.1.trans hpc
    have hturn' : (exec.state (m + 1)).core.turn = none := by
      rw [((step_iff _ _ _ _).1 hcore).2]
      simp [stepState, hpc_m]
    have hlast_le := (timedExec_wellFormed hp exec a h).1
    have hle : (exec.state m).now ≤ (exec.state a).last h + p.regularUpper := by
      simpa only [hpc, upperBound] using hm.2
    exact ⟨m + 1, by omega, hturn', by linarith⟩
  rcases hcl with hcy | hct
  · obtain ⟨m, hkm, act, hlbl, _, hall⟩ :=
      timedExec_must_step hp exec (by rw [hcy]; trivial)
    have hm := hall m hkm le_rfl
    have hstep := exec.step m
    rw [hlbl] at hstep
    have ⟨hcore, _, hnowNext, _⟩ := timedStep_proc_inv hstep
    have hpc_m : (exec.state m).core.pc h = .clearY := hm.1.trans hcy
    have hpc' : (exec.state (m + 1)).core.pc h = .clearTurn := by
      rw [((step_iff _ _ _ _).1 hcore).2]
      simp [stepState, hpc_m]
    have hlast_le := (timedExec_wellFormed hp exec k h).1
    have hle : (exec.state m).now ≤ (exec.state k).last h + p.regularUpper := by
      simpa only [hcy, upperBound] using hm.2
    obtain ⟨k₁, hm₁, hturn₁, hnow₁⟩ := clearTurn_case (m + 1) hpc'
    exact ⟨k₁, by omega, hturn₁, by linarith⟩
  · obtain ⟨k₁, hk₁, hturn₁, hnow₁⟩ := clearTurn_case k hct
    exact ⟨k₁, hk₁, hturn₁, by linarith [(TimingParams.regularUpper_pos hp)]⟩

/-- From an empty `turn = none` state with a trying process `i`, some process writes
`turn` to reach a first busy state (with `turn ≠ none` and no `holdsTurn` owner)
within `checkUpper + 2 * regularUpper`. -/
private theorem empty_turn_to_busy_noHolds {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) (exec : TimedExec p n)
    {k₁ : Nat} {i : Fin n}
    (hempty : (exec.state k₁).core.turn = none)
    (htry : ((exec.state k₁).core.pc i).isTrying) :
    ∃ k₂ ≥ k₁,
      (exec.state k₂).core.turn ≠ none ∧
      (∀ j : Fin n, ¬ holdsTurn ((exec.state k₂).core.pc j)) ∧
      (exec.state k₂).now ≤ (exec.state k₁).now + p.checkUpper + 2 * p.regularUpper := by
  have writeTurn_to_busy : ∀ a, (exec.state a).core.pc i = .writeTurn →
      ∃ b ≥ a, (exec.state b).core.turn ≠ none ∧
        (exec.state b).now ≤ (exec.state a).now + p.regularUpper := by
    intro a hpc
    obtain ⟨m, ham, act, hlbl, _, hall⟩ :=
      timedExec_must_step hp.1 exec (by rw [hpc]; trivial)
    have hm := hall m ham le_rfl
    have hstep := exec.step m
    rw [hlbl] at hstep
    have ⟨hcore, _, hnowNext, _⟩ := timedStep_proc_inv hstep
    have hpc_m : (exec.state m).core.pc i = .writeTurn := hm.1.trans hpc
    have hbusy : (exec.state (m + 1)).core.turn ≠ none := by
      rw [((step_iff _ _ _ _).1 hcore).2]
      simp [stepState, hpc_m]
    have hlast_le := (timedExec_wellFormed hp.1 exec a i).1
    have hle : (exec.state m).now ≤ (exec.state a).last i + p.regularUpper := by
      simpa only [hpc, upperBound] using hm.2
    exact ⟨m + 1, by omega, hbusy, by linarith⟩
  have pollTurn_to_busy : ∀ a, (exec.state a).core.pc i = .pollTurn →
      ∃ b ≥ a, (exec.state b).core.turn ≠ none ∧
        (exec.state b).now ≤ (exec.state a).now + 2 * p.regularUpper := by
    intro a hpc
    obtain ⟨m, ham, act, hlbl, _, hall⟩ :=
      timedExec_must_step hp.1 exec (by rw [hpc]; trivial)
    have hm := hall m ham le_rfl
    have hlast_le := (timedExec_wellFormed hp.1 exec a i).1
    have hle : (exec.state m).now ≤ (exec.state a).last i + p.regularUpper := by
      simpa only [hpc, upperBound] using hm.2
    cases ht : (exec.state m).core.turn with
    | some w =>
        exact ⟨m, ham, by rw [ht]; simp, by linarith [(TimingParams.regularUpper_pos hp.1)]⟩
    | none =>
        have hstep := exec.step m
        rw [hlbl] at hstep
        have ⟨hcore, _, hnowNext, _⟩ := timedStep_proc_inv hstep
        have hpc_m : (exec.state m).core.pc i = .pollTurn := hm.1.trans hpc
        have hpc' : (exec.state (m + 1)).core.pc i = .writeTurn := by
          rw [((step_iff _ _ _ _).1 hcore).2]
          simp [stepState, hpc_m, ht]
        obtain ⟨b, hmb, hbusy, hnowb⟩ := writeTurn_to_busy (m + 1) hpc'
        exact ⟨b, by omega, hbusy, by linarith⟩
  have checkTurn_to_busy : ∀ a, (exec.state a).core.pc i = .checkTurn →
      ∃ b ≥ a, (exec.state b).core.turn ≠ none ∧
        (exec.state b).now ≤ (exec.state a).now + p.checkUpper + 2 * p.regularUpper := by
    intro a hpc
    obtain ⟨m, ham, act, hlbl, _, hall⟩ :=
      timedExec_must_step hp.1 exec (by rw [hpc]; trivial)
    have hm := hall m ham le_rfl
    have hlast_le := (timedExec_wellFormed hp.1 exec a i).1
    have hle : (exec.state m).now ≤ (exec.state a).last i + p.checkUpper := by
      simpa only [hpc, upperBound] using hm.2
    cases ht : (exec.state m).core.turn with
    | some w =>
        exact ⟨m, ham, by rw [ht]; simp, by linarith [(TimingParams.regularUpper_pos hp.1)]⟩
    | none =>
        have hstep := exec.step m
        rw [hlbl] at hstep
        have ⟨hcore, _, hnowNext, _⟩ := timedStep_proc_inv hstep
        have hpc_m : (exec.state m).core.pc i = .checkTurn := hm.1.trans hpc
        have hpc' : (exec.state (m + 1)).core.pc i = .pollTurn := by
          rcases step_checkTurn_cases hcore hpc_m with ⟨_, hsome, _⟩ | ⟨_, _, hs'⟩
          · rw [ht] at hsome; cases hsome
          · rw [hs']; simp
        obtain ⟨b, hmb, hbusy, hnowb⟩ := pollTurn_to_busy (m + 1) hpc'
        exact ⟨b, by omega, hbusy, by linarith⟩
  have hnoHolds1 : ¬ holdsTurn ((exec.state k₁).core.pc i) := by
    intro hh
    have hs := (timedExec_inv hp exec k₁).holdsTurn_eq i hh
    rw [hempty] at hs; cases hs
  have hexBusy : ∃ b ≥ k₁, (exec.state b).core.turn ≠ none ∧
      (exec.state b).now ≤ (exec.state k₁).now + p.checkUpper + 2 * p.regularUpper := by
    cases hpc : (exec.state k₁).core.pc i with
    | pollTurn =>
        obtain ⟨b, hkb, hbusy, hnowb⟩ := pollTurn_to_busy k₁ hpc
        exact ⟨b, hkb, hbusy, by linarith [(TimingParams.checkUpper_pos hp.1)]⟩
    | writeTurn =>
        obtain ⟨b, hkb, hbusy, hnowb⟩ := writeTurn_to_busy k₁ hpc
        exact ⟨b, hkb, hbusy, by linarith [(TimingParams.regularUpper_pos hp.1), (TimingParams.checkUpper_pos hp.1)]⟩
    | checkTurn =>
        exact checkTurn_to_busy k₁ hpc
    | rem | crit | clearY | clearTurn | returning =>
        rw [hpc] at htry; exact False.elim htry
    | writeX | readY | setY | checkX | ready =>
        rw [hpc] at hnoHolds1; exact False.elim (hnoHolds1 trivial)
  obtain ⟨b, hkb, hbusy_b, hnow_b⟩ := hexBusy
  have hexD : ∃ d, (exec.state (k₁ + d)).core.turn ≠ none :=
    ⟨b - k₁, by rw [Nat.add_sub_of_le hkb]; exact hbusy_b⟩
  obtain ⟨d, hd, hmin⟩ := exists_least_nat hexD
  have hd_le : d ≤ b - k₁ := by
    by_contra hlt
    have hsub : b - k₁ < d := by omega
    exact hmin (b - k₁) hsub (by rw [Nat.add_sub_of_le hkb]; exact hbusy_b)
  have hnow_d : (exec.state (k₁ + d)).now ≤
      (exec.state k₁).now + p.checkUpper + 2 * p.regularUpper :=
    le_trans (timedExec_now_mono_le exec (by omega : k₁ + d ≤ b)) hnow_b
  cases d with
  | zero =>
      simp only [Nat.add_zero] at hd
      exact False.elim (hd hempty)
  | succ d' =>
      let r := k₁ + d'
      have hr_empty : (exec.state r).core.turn = none :=
        Classical.byContradiction (hmin d' (by omega))
      have hr_noHolds : ∀ j : Fin n, ¬ holdsTurn ((exec.state r).core.pc j) := by
        intro j hj
        have hs := (timedExec_inv hp exec r).holdsTurn_eq j hj
        rw [hr_empty] at hs; cases hs
      change (exec.state (r + 1)).core.turn ≠ none at hd
      have hnoHolds_succ : ∀ j : Fin n, ¬ holdsTurn ((exec.state (r + 1)).core.pc j) := by
        rcases timedStep_cases (exec.step r) with
          ⟨_, _, _, _, hs'⟩ | ⟨w, act, _, hcore, _, _, _⟩
        · rw [hs'] at hd
          exact False.elim (hd hr_empty)
        · have hact : act = .writeTurn := by
            by_cases h1 : act = .writeTurn
            · exact h1
            · by_cases h2 : act = .clearTurn
              · subst h2
                have hpcw := step_pc_src hcore
                exact False.elim (hr_noHolds w (by rw [hpcw]; trivial))
              · have heq := step_turn_eq_of_not_write_clear hcore h1 h2
                rw [heq] at hd
                exact False.elim (hd hr_empty)
          subst hact
          intro j hj
          by_cases hjw : j = w
          · subst hjw
            rw [step_pc_dst hcore] at hj
            exact hj
          · rw [step_pc_ne hcore hjw] at hj
            exact hr_noHolds j hj
      exact ⟨k₁ + (d' + 1), by omega, hd, hnoHolds_succ, hnow_d⟩

/-- Quantitative early-horizon outer liveness theorem:
from any busy outer state (`turn ≠ none`) with no `holdsTurn` owner, all initial poised
`writeTurn` writers drain within `regularUpper` and the last writer checks successfully
to reach `.writeX` within `regularUpper + checkUpper`. -/
theorem busy_turn_to_writeX_bounded {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) (exec : TimedExec p n)
    {k₀ : Nat}
    (hbusy : (exec.state k₀).core.turn ≠ none)
    (hnoHolds : ∀ j : Fin n, ¬ holdsTurn ((exec.state k₀).core.pc j)) :
    ∃ m ≥ k₀,
      (exec.state m).now ≤ (exec.state k₀).now + p.regularUpper + p.checkUpper ∧
      ∃ w : Fin n, (exec.state m).core.pc w = .writeX := by
  let T₀ := (exec.state k₀).now
  -- Helper 1: while nobody enters `holdsTurn`, `turn` stays non-empty and its owner is at `checkTurn`.
  have hstayBusy : ∀ m, k₀ ≤ m →
      (∀ r, k₀ ≤ r → r ≤ m → ∀ j : Fin n, ¬ holdsTurn ((exec.state r).core.pc j)) →
      (exec.state m).core.turn ≠ none ∧
      (∀ w, (exec.state m).core.turn = some w → (exec.state m).core.pc w = .checkTurn) := by
    intro m hkm hno
    have hne : ∀ d, d ≤ m - k₀ → (exec.state (k₀ + d)).core.turn ≠ none := by
      intro d
      induction d with
      | zero => intro _; simpa using hbusy
      | succ d ih =>
          intro hdm
          have hprev := ih (by omega)
          change (exec.state (k₀ + d + 1)).core.turn ≠ none
          rcases timedStep_cases (exec.step (k₀ + d)) with
            ⟨_, _, _, _, hs'⟩ | ⟨j, act, _, hcore, _, _, _⟩
          · rw [hs']; exact hprev
          · by_cases h1 : act = .writeTurn
            · subst h1
              rw [((step_iff _ _ _ _).1 hcore).2]
              simp [stepState, step_pc_src hcore]
            · by_cases h2 : act = .clearTurn
              · subst h2
                have hpcj := step_pc_src hcore
                exact False.elim (hno (k₀ + d) (by omega) (by omega) j (by rw [hpcj]; trivial))
              · rw [step_turn_eq_of_not_write_clear hcore h1 h2]
                exact hprev
    have hm_ne : (exec.state m).core.turn ≠ none := by
      have h := hne (m - k₀) le_rfl
      rwa [Nat.add_sub_of_le hkm] at h
    refine ⟨hm_ne, fun w hw => ?_⟩
    have hcan := (timedExec_inv hp exec m).turnOwner w hw
    rcases (canOwnTurn_iff_checkTurn_or_holdsTurn _).mp hcan with hchk | hht
    · exact hchk
    · exact False.elim (hno m hkm le_rfl w hht)
  -- Helper 2: while nobody enters `holdsTurn`, no new process can enter `writeTurn` and
  -- existing `writeTurn` clocks remain fixed at their `k₀` values (≤ `T₀`).
  have hnoNewWT : ∀ m, k₀ ≤ m →
      (∀ r, k₀ ≤ r → r ≤ m → ∀ j : Fin n, ¬ holdsTurn ((exec.state r).core.pc j)) →
      ∀ j : Fin n, (exec.state m).core.pc j = .writeTurn →
        (exec.state m).last j = (exec.state k₀).last j := by
    intro m hkm hno
    suffices h : ∀ d, d ≤ m - k₀ → ∀ j : Fin n,
        (exec.state (k₀ + d)).core.pc j = .writeTurn →
        (exec.state (k₀ + d)).last j = (exec.state k₀).last j by
      have h' := h (m - k₀) le_rfl
      rwa [Nat.add_sub_of_le hkm] at h'
    intro d
    induction d with
    | zero => intro _ _ _; rfl
    | succ d ih =>
        intro hdm j hwt
        change (exec.state (k₀ + d + 1)).core.pc j = .writeTurn at hwt
        change (exec.state (k₀ + d + 1)).last j = (exec.state k₀).last j
        rcases timedStep_cases (exec.step (k₀ + d)) with
          ⟨_, _, _, _, hs'⟩ | ⟨k, act, _, hcore, _, _, hlast⟩
        · rw [hs'] at hwt ⊢
          exact ih (by omega) j hwt
        · by_cases hjk : j = k
          · subst hjk
            have hbusy_d := (hstayBusy (k₀ + d) (by omega)
              (fun r hkr hrd => hno r hkr (by omega))).1
            generalize (exec.state (k₀ + d + 1)).core = c at hcore hwt
            cases hcore with
            | pollTurnEmpty _ hturn => exact False.elim (hbusy_d hturn)
            | pollTurnBusy hpc _ => rw [hpc] at hwt; cases hwt
            | req _ | writeTurn _ | checkTurnOk _ _ | checkTurnFail _ _ | writeX _
            | readYFree _ _ | readYBusy _ _ | setY _ | checkXOk _ _ | checkXFail _ _
            | enter _ | exit _ | clearY _ | clearTurn _ | ret _ =>
                simp at hwt
          · rw [step_pc_ne hcore hjk] at hwt
            rw [hlast, update_ne _ _ _ _ hjk]
            exact ih (by omega) j hwt
  -- Helper 3: past the horizon `T₀ + regularUpper` (with no `holdsTurn`), no process is at `writeTurn`.
  have hnoWT_past : ∀ m, k₀ ≤ m →
      (∀ r, k₀ ≤ r → r ≤ m → ∀ j : Fin n, ¬ holdsTurn ((exec.state r).core.pc j)) →
      T₀ + p.regularUpper < (exec.state m).now →
      ∀ j : Fin n, (exec.state m).core.pc j ≠ .writeTurn := by
    intro m hkm hno hgt j hwt
    have hlast_eq := hnoNewWT m hkm hno j hwt
    have hlast_le : (exec.state k₀).last j ≤ T₀ := (timedExec_wellFormed hp.1 exec k₀ j).1
    have hup : (exec.state m).now ≤ (exec.state m).last j + p.regularUpper := by
      have hu := (timedExec_wellFormed hp.1 exec m j).2 (by rw [hwt]; trivial)
      simpa only [hwt, upperBound] using hu
    linarith
  -- Main horizon contradiction: some process must enter `holdsTurn` by `T₀ + regularUpper + checkUpper`.
  have hexHolds : ∃ m ≥ k₀,
      (exec.state m).now ≤ T₀ + p.regularUpper + p.checkUpper ∧
      ∃ w : Fin n, holdsTurn ((exec.state m).core.pc w) := by
    by_contra hcontra
    have hno : ∀ m, k₀ ≤ m → (exec.state m).now ≤ T₀ + p.regularUpper + p.checkUpper →
        ∀ j : Fin n, ¬ holdsTurn ((exec.state m).core.pc j) := by
      intro m hkm hle j hj
      exact hcontra ⟨m, hkm, hle, j, hj⟩
    have hexDiv : ∃ d, T₀ + p.regularUpper < (exec.state (k₀ + d)).now := by
      obtain ⟨N, hN⟩ := exec.divergent (T₀ + p.regularUpper)
      refine ⟨max k₀ N - k₀, ?_⟩
      rw [Nat.add_sub_of_le (le_max_left k₀ N)]
      exact lt_of_lt_of_le hN (timedExec_now_mono_le exec (le_max_right k₀ N))
    obtain ⟨d₁, hd₁, hmin₁⟩ := exists_least_nat hexDiv
    cases d₁ with
    | zero =>
        simp only [Nat.add_zero] at hd₁
        linarith [(TimingParams.regularUpper_pos hp.1)]
    | succ d₁' =>
        let m₁' := k₀ + d₁'
        let m₁ := m₁' + 1
        have hm₁'_le : (exec.state m₁').now ≤ T₀ + p.regularUpper :=
          le_of_not_gt (hmin₁ d₁' (by omega))
        have hno_m₁' : ∀ r, k₀ ≤ r → r ≤ m₁' →
            ∀ j : Fin n, ¬ holdsTurn ((exec.state r).core.pc j) := by
          intro r hkr hrm
          have hr_now : (exec.state r).now ≤ T₀ + p.regularUpper + p.checkUpper := by
            have := timedExec_now_mono_le exec hrm
            linarith [(TimingParams.checkUpper_pos hp.1)]
          exact hno r hkr hr_now
        have ⟨hne_m₁', hchk_m₁'⟩ := hstayBusy m₁' (by omega) hno_m₁'
        cases ht : (exec.state m₁').core.turn with
        | none => exact False.elim (hne_m₁' ht)
        | some w =>
            have hpcw_m₁' : (exec.state m₁').core.pc w = .checkTurn := hchk_m₁' w ht
            -- Step from `m₁'` to `m₁` crosses `T₀ + regularUpper`, so it must be a `delay`
            -- bounded by `w`'s `checkTurn` deadline (`≤ T₀ + regularUpper + checkUpper`).
            have hdelay : (exec.state m₁).core = (exec.state m₁').core ∧
                (exec.state m₁).last = (exec.state m₁').last ∧
                (exec.state m₁).now ≤ (exec.state m₁').last w + p.checkUpper := by
              rcases timedStep_cases (exec.step m₁') with
                ⟨t', _, _, hdead, hs'⟩ | ⟨_, _, _, _, _, hnowEq, _⟩
              · have hdw : t' ≤ (exec.state m₁').last w + p.checkUpper := by
                  have h := hdead w (by rw [hpcw_m₁']; trivial)
                  simpa only [hpcw_m₁', upperBound] using h
                rw [hs']
                exact ⟨rfl, rfl, hdw⟩
              · change T₀ + p.regularUpper < (exec.state (m₁' + 1)).now at hd₁
                linarith
            have hlastw_le : (exec.state m₁).last w ≤ T₀ + p.regularUpper := by
              rw [hdelay.2.1]
              exact le_trans (timedExec_wellFormed hp.1 exec m₁' w).1 hm₁'_le
            have hpcw_m₁ : (exec.state m₁).core.pc w = .checkTurn := by
              rw [hdelay.1]; exact hpcw_m₁'
            have hturn_m₁ : (exec.state m₁).core.turn = some w := by
              rw [hdelay.1]; exact ht
            -- By `timedExec_must_step`, `w` executes its `checkTurn` step at some `m₂ ≥ m₁`
            -- with `now m₂ ≤ last m₁ w + checkUpper ≤ T₀ + regularUpper + checkUpper`.
            obtain ⟨m₂, hm₁₂, act, hlbl₂, _, hall₂⟩ :=
              timedExec_must_step hp.1 exec (by rw [hpcw_m₁]; trivial)
            have hm₂ := hall₂ m₂ hm₁₂ le_rfl
            have hnow_m₂ : (exec.state m₂).now ≤ T₀ + p.regularUpper + p.checkUpper := by
              have hle : (exec.state m₂).now ≤ (exec.state m₁).last w + p.checkUpper := by
                simpa only [hpcw_m₁, upperBound] using hm₂.2
              linarith
            have hno_m₂ : ∀ r, k₀ ≤ r → r ≤ m₂ →
                ∀ j : Fin n, ¬ holdsTurn ((exec.state r).core.pc j) := by
              intro r hkr hrm
              exact hno r hkr (le_trans (timedExec_now_mono_le exec hrm) hnow_m₂)
            -- From `m₁` to `m₂`, `turn` cannot change: past `T₀ + regularUpper` there are no
            -- `writeTurn` writers, and `hno_m₂` forbids `clearTurn`.
            have hturn_stay : ∀ d, d ≤ m₂ - m₁ → (exec.state (m₁ + d)).core.turn = some w := by
              intro d
              induction d with
              | zero => intro _; simpa using hturn_m₁
              | succ d ih =>
                  intro hdm
                  have hprev := ih (by omega)
                  let r := m₁ + d
                  change (exec.state (r + 1)).core.turn = some w
                  have hr_gt : T₀ + p.regularUpper < (exec.state r).now :=
                    lt_of_lt_of_le hd₁ (timedExec_now_mono_le exec (by omega : m₁ ≤ r))
                  have hnoWT_r := hnoWT_past r (by omega)
                    (fun q hkq hqr => hno_m₂ q hkq (by omega)) hr_gt
                  rcases timedStep_cases (exec.step r) with
                    ⟨_, _, _, _, hs'⟩ | ⟨j, act', _, hcore, _, _, _⟩
                  · rw [hs']; exact hprev
                  · have h1 : act' ≠ .writeTurn := by
                      intro heq; subst heq
                      exact hnoWT_r j (step_pc_src hcore)
                    have h2 : act' ≠ .clearTurn := by
                      intro heq; subst heq
                      exact hno_m₂ r (by omega) (by omega) j (by rw [step_pc_src hcore]; trivial)
                    rw [step_turn_eq_of_not_write_clear hcore h1 h2]
                    exact hprev
            have hturn_m₂ : (exec.state m₂).core.turn = some w := by
              have h := hturn_stay (m₂ - m₁) le_rfl
              rwa [Nat.add_sub_of_le hm₁₂] at h
            have hstep₂ := exec.step m₂
            rw [hlbl₂] at hstep₂
            have ⟨hcore₂, _, hnowNext₂, _⟩ := timedStep_proc_inv hstep₂
            have hpcw_m₂ : (exec.state m₂).core.pc w = .checkTurn := hm₂.1.trans hpcw_m₁
            rcases step_checkTurn_cases hcore₂ hpcw_m₂ with ⟨_, _, hs'⟩ | ⟨_, hne, _⟩
            · have hwx : (exec.state (m₂ + 1)).core.pc w = .writeX := by rw [hs']; simp
              exact hno (m₂ + 1) (by omega) (by linarith) w (by rw [hwx]; trivial)
            · exact False.elim (hne hturn_m₂)
  -- Pick the first index `m ≥ k₀` where some process holds `turn`; it must arrive at `.writeX`.
  obtain ⟨m', hm', hnow', w', hw'⟩ := hexHolds
  have hexD : ∃ d, ∃ w : Fin n, holdsTurn ((exec.state (k₀ + d)).core.pc w) :=
    ⟨m' - k₀, w', by rw [Nat.add_sub_of_le hm']; exact hw'⟩
  obtain ⟨d, ⟨w, hw⟩, hmin⟩ := exists_least_nat hexD
  have hd_le : d ≤ m' - k₀ := by
    by_contra hlt
    exact hmin (m' - k₀) (by omega) ⟨w', by rw [Nat.add_sub_of_le hm']; exact hw'⟩
  have hnow_d : (exec.state (k₀ + d)).now ≤ T₀ + p.regularUpper + p.checkUpper :=
    le_trans (timedExec_now_mono_le exec (by omega : k₀ + d ≤ m')) hnow'
  cases d with
  | zero =>
      simp only [Nat.add_zero] at hw
      exact False.elim (hnoHolds w hw)
  | succ d' =>
      let r := k₀ + d'
      change holdsTurn ((exec.state (r + 1)).core.pc w) at hw
      have hno_r : ∀ j : Fin n, ¬ holdsTurn ((exec.state r).core.pc j) :=
        fun j hj => hmin d' (by omega) ⟨j, hj⟩
      have hwx : (exec.state (r + 1)).core.pc w = .writeX := by
        rcases timedStep_cases (exec.step r) with
          ⟨_, _, _, _, hs'⟩ | ⟨j, act, _, hcore, _, _, _⟩
        · rw [hs'] at hw
          exact False.elim (hno_r w hw)
        · have ⟨hjw, _, hwx'⟩ := step_to_holdsTurn_only_checkTurnOk hcore hw (hno_r w)
          subst hjw
          exact hwx'
      exact ⟨k₀ + (d' + 1), by omega, hnow_d, w, hwx⟩

/-- Quantitative collective trying progress for `FischerS`:
from any state `k` with a trying process `i` and no process in `crit`, some process `j`
subsequently enters `crit` within `10 * regularUpper + 2 * checkUpper`. -/
theorem trying_progress_bounded {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) (exec : TimedExec p n)
    {k : Nat} {i : Fin n}
    (htry : ((exec.state k).core.pc i).isTrying)
    (hnocrit : ∀ j : Fin n, (exec.state k).core.pc j ≠ .crit) :
    ∃ m, k < m ∧
      (exec.state m).now ≤ (exec.state k).now + 10 * p.regularUpper + 2 * p.checkUpper ∧
      ∃ j : Fin n, (exec.state m).core.pc j = .crit := by
  have hrU_pos : 0 < p.regularUpper := (TimingParams.regularUpper_pos hp.1)
  have hcU_pos : 0 < p.checkUpper := (TimingParams.checkUpper_pos hp.1)
  have from_busy_noHolds : ∀ k₀, k ≤ k₀ →
      (exec.state k₀).core.turn ≠ none →
      (∀ j : Fin n, ¬ holdsTurn ((exec.state k₀).core.pc j)) →
      ∃ m ≥ k₀,
        (exec.state m).now ≤ (exec.state k₀).now + 6 * p.regularUpper + p.checkUpper ∧
        ∃ w : Fin n, (exec.state m).core.pc w = .crit := by
    intro k₀ _ hbusy hnoH
    obtain ⟨m₁, hkm₁, hnow₁, w, hwx⟩ := busy_turn_to_writeX_bounded hp exec hbusy hnoH
    obtain ⟨m₂, hm₁₂, hcrit₂, hnow₂⟩ :=
      inner_trying_progress hp exec (k := m₁) (i := w) (by rw [hwx]; trivial)
    have hrank5 : (innerTryRank ((exec.state m₁).core.pc w) : ℝ) * p.regularUpper =
        5 * p.regularUpper := by
      rw [hwx]; simp [innerTryRank, innerTryRankOf]
    exact ⟨m₂, by omega, by linarith, w, hcrit₂⟩
  have from_empty_trying : ∀ k₁, k ≤ k₁ →
      (exec.state k₁).core.turn = none →
      ((exec.state k₁).core.pc i).isTrying →
      ∃ m ≥ k₁,
        (exec.state m).now ≤ (exec.state k₁).now + 8 * p.regularUpper + 2 * p.checkUpper ∧
        ∃ w : Fin n, (exec.state m).core.pc w = .crit := by
    intro k₁ hk₁ hempty htry₁
    obtain ⟨k₂, hk₁₂, hbusy₂, hnoH₂, hnow₂⟩ :=
      empty_turn_to_busy_noHolds hp exec hempty htry₁
    obtain ⟨m, hk₂m, hnowm, w, hcrit⟩ :=
      from_busy_noHolds k₂ (by omega) hbusy₂ hnoH₂
    exact ⟨m, by omega, by linarith, w, hcrit⟩
  have mk_strict : ∀ {m : Nat} {j : Fin n},
      k ≤ m → (exec.state m).core.pc j = .crit → k < m := by
    intro m j hkm hc
    have hne : m ≠ k := by
      intro heq; subst heq; exact hnocrit j hc
    omega
  by_cases hexH : ∃ h : Fin n, holdsTurn ((exec.state k).core.pc h)
  · obtain ⟨h, hh⟩ := hexH
    cases hpc : (exec.state k).core.pc h with
    | writeX | readY | setY | checkX | ready =>
        have hin : isInnerTrying ((exec.state k).core.pc h) := by rw [hpc]; trivial
        obtain ⟨m, hkm, hcrit, hnowm⟩ := inner_trying_progress hp exec hin
        have hle5 : (innerTryRank ((exec.state k).core.pc h) : ℝ) ≤ 5 := by
          exact_mod_cast innerTryRankOf_le_five ((exec.state k).core.pc h).project
        have hmul : (innerTryRank ((exec.state k).core.pc h) : ℝ) * p.regularUpper ≤
            5 * p.regularUpper :=
          mul_le_mul_of_nonneg_right hle5 (le_of_lt hrU_pos)
        exact ⟨m, mk_strict hkm hcrit, by linarith, h, hcrit⟩
    | crit =>
        exact False.elim (hnocrit h hpc)
    | clearY | clearTurn =>
        have hcl : (exec.state k).core.pc h = .clearY ∨ (exec.state k).core.pc h = .clearTurn := by
          rw [hpc]; simp
        obtain ⟨k₁, hkk₁, hempty₁, hnow₁⟩ := clearExit_to_empty_turn hp.1 exec hcl
        by_cases hmid : ∃ r, k ≤ r ∧ r ≤ k₁ ∧ (exec.state r).core.pc i = .crit
        · obtain ⟨r, hkr, hrk₁, hcrit_r⟩ := hmid
          have hnow_r : (exec.state r).now ≤ (exec.state k₁).now :=
            timedExec_now_mono_le exec hrk₁
          exact ⟨r, mk_strict hkr hcrit_r, by linarith, i, hcrit_r⟩
        · have htry_k₁ : ((exec.state k₁).core.pc i).isTrying := by
            suffices hs : ∀ d, d ≤ k₁ - k → ((exec.state (k + d)).core.pc i).isTrying by
              have h' := hs (k₁ - k) le_rfl
              rwa [Nat.add_sub_of_le hkk₁] at h'
            intro d
            induction d with
            | zero => intro _; simpa using htry
            | succ d ih =>
                intro hdk
                have hprev := ih (by omega)
                change ((exec.state (k + d + 1)).core.pc i).isTrying
                rcases timedStep_cases (exec.step (k + d)) with
                  ⟨_, _, _, _, hs'⟩ | ⟨_, _, _, hcore, _, _, _⟩
                · rw [hs']; exact hprev
                · rcases trying_stays_trying_or_crit hprev hcore with ht' | hc'
                  · exact ht'
                  · exact False.elim (hmid ⟨k + d + 1, by omega, by omega, hc'⟩)
          obtain ⟨m, hk₁m, hnowm, w, hcrit⟩ := from_empty_trying k₁ hkk₁ hempty₁ htry_k₁
          exact ⟨m, mk_strict (by omega) hcrit, by linarith, w, hcrit⟩
    | rem | pollTurn | writeTurn | checkTurn | returning =>
        rw [hpc] at hh; exact False.elim hh
  · have hnoH : ∀ j : Fin n, ¬ holdsTurn ((exec.state k).core.pc j) :=
      fun j hj => hexH ⟨j, hj⟩
    cases ht : (exec.state k).core.turn with
    | none =>
        obtain ⟨m, hkm, hnowm, w, hcrit⟩ := from_empty_trying k le_rfl ht htry
        exact ⟨m, mk_strict hkm hcrit, by linarith, w, hcrit⟩
    | some _ =>
        obtain ⟨m, hkm, hnowm, w, hcrit⟩ :=
          from_busy_noHolds k le_rfl (by rw [ht]; simp) hnoH
        exact ⟨m, mk_strict hkm hcrit, by linarith, w, hcrit⟩

/-- Main collective trying-progress theorem for `FischerS` under partial synchrony
(`ProgressValid`: positive lower bounds, ordered intervals, and `regularUpper < checkLower`):
from any reachable point of an infinite timed execution with a trying process and no
critical process, some process subsequently enters the critical section. -/
theorem trying_progress {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) (exec : TimedExec p n)
    {k : Nat} {i : Fin n}
    (htry : ((exec.state k).core.pc i).isTrying)
    (hnocrit : ∀ j : Fin n, (exec.state k).core.pc j ≠ .crit) :
    ∃ m, k < m ∧ ∃ j : Fin n, (exec.state m).core.pc j = .crit := by
  obtain ⟨m, hkm, _, j, hcrit⟩ := trying_progress_bounded hp exec htry hnocrit
  exact ⟨m, hkm, j, hcrit⟩

end OuterLiveness

/-! ## Section 7: Strict Negative Controls & Sharpness of `regularUpper < checkLower` -/

section SharpnessAndNegativeControls

private def twoPC {n : Nat} (p0 p1 : Fin n) (c0 c1 : PC) : Fin n → PC :=
  fun i => if i = p0 then c0 else if i = p1 then c1 else .rem

private def twoProcClock {n : Nat} (p0 p1 : Fin n) (t0 t1 : ℝ) : Fin n → ℝ :=
  fun i => if i = p0 then t0 else if i = p1 then t1 else 0

private theorem twoPC_left {n : Nat} (p0 p1 : Fin n) (c0 c1 : PC) :
    twoPC p0 p1 c0 c1 p0 = c0 := by
  simp [twoPC]

private theorem twoPC_right {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1) (c0 c1 : PC) :
    twoPC p0 p1 c0 c1 p1 = c1 := by
  simp [twoPC, hne.symm]

private theorem twoPC_other {n : Nat} {p0 p1 i : Fin n} (h0 : i ≠ p0) (h1 : i ≠ p1)
    (c0 c1 : PC) : twoPC p0 p1 c0 c1 i = .rem := by
  simp [twoPC, h0, h1]

private theorem update_twoPC_left {n : Nat} (p0 p1 : Fin n) (c0 c1 c0' : PC) :
    update (twoPC p0 p1 c0 c1) p0 c0' = twoPC p0 p1 c0' c1 := by
  funext i
  by_cases h0 : i = p0
  · subst h0; simp [update, twoPC]
  · simp [update, twoPC, h0]

private theorem update_twoPC_right {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1)
    (c0 c1 c1' : PC) :
    update (twoPC p0 p1 c0 c1) p1 c1' = twoPC p0 p1 c0 c1' := by
  funext i
  by_cases h1 : i = p1
  · subst h1; simp [update, twoPC, hne.symm]
  · simp [update, twoPC, h1]

private theorem twoPC_rem {n : Nat} (p0 p1 : Fin n) :
    twoPC p0 p1 .rem .rem = fun _ => .rem := by
  funext i
  by_cases h0 : i = p0
  · subst h0; simp [twoPC]
  · by_cases h1 : i = p1
    · subst h1; simp [twoPC, h0]
    · simp [twoPC, h0, h1]

private theorem twoProcClock_left {n : Nat} (p0 p1 : Fin n) (t0 t1 : ℝ) :
    twoProcClock p0 p1 t0 t1 p0 = t0 := by
  simp [twoProcClock]

private theorem twoProcClock_right {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1) (t0 t1 : ℝ) :
    twoProcClock p0 p1 t0 t1 p1 = t1 := by
  simp [twoProcClock, hne.symm]

private theorem update_twoProcClock_left {n : Nat} (p0 p1 : Fin n) (t0 t1 t0' : ℝ) :
    update (twoProcClock p0 p1 t0 t1) p0 t0' = twoProcClock p0 p1 t0' t1 := by
  funext i
  by_cases h0 : i = p0
  · subst h0; simp [update, twoProcClock]
  · simp [update, twoProcClock, h0]

private theorem update_twoProcClock_right {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1)
    (t0 t1 t1' : ℝ) :
    update (twoProcClock p0 p1 t0 t1) p1 t1' = twoProcClock p0 p1 t0 t1' := by
  funext i
  by_cases h1 : i = p1
  · subst h1; simp [update, twoProcClock, hne.symm]
  · simp [update, twoProcClock, h1]

private theorem twoProcClock_zero {n : Nat} (p0 p1 : Fin n) :
    twoProcClock p0 p1 0 0 = fun _ => 0 := by
  funext i
  by_cases h0 : i = p0
  · subst h0; simp [twoProcClock]
  · by_cases h1 : i = p1
    · subst h1; simp [twoProcClock, h0]
    · simp [twoProcClock, h0, h1]

private theorem step_of_eq {n : Nat} {s s₁ s₂ : State n} {i : Fin n} {a : Action}
    (h : Step s i a s₁) (heq : s₁ = s₂) : Step s i a s₂ :=
  heq ▸ h

private theorem timedStep_of_eq {p : TimingParams} {n : Nat}
    {s s₁ s₂ : TimedState n} {lbl : TimedLabel n}
    (h : TimedStep p s lbl s₁) (heq : s₁ = s₂) : TimedStep p s lbl s₂ :=
  heq ▸ h

private theorem twoPC_delay_step {p : TimingParams} {n : Nat}
    {p0 p1 : Fin n} (hne : p0 ≠ p1)
    {turn x : Option (Fin n)} {y : Bool} {c0 c1 : PC}
    {t t' t0 t1 : ℝ}
    (hle : t ≤ t')
    (h0 : c0.isControlled → t' ≤ t0 + upperBound p c0)
    (h1 : c1.isControlled → t' ≤ t1 + upperBound p c1) :
    TimedStep p
      { core := { turn := turn, x := x, y := y, pc := twoPC p0 p1 c0 c1 },
        now := t, last := twoProcClock p0 p1 t0 t1 }
      (.delay t')
      { core := { turn := turn, x := x, y := y, pc := twoPC p0 p1 c0 c1 },
        now := t', last := twoProcClock p0 p1 t0 t1 } := by
  refine TimedStep.delay hle ?_
  intro i hctrl
  by_cases hi0 : i = p0
  · subst hi0
    simp only [twoPC_left, twoProcClock_left] at hctrl ⊢
    exact h0 hctrl
  · by_cases hi1 : i = p1
    · subst hi1
      simp only [twoPC_right hne, twoProcClock_right hne] at hctrl ⊢
      exact h1 hctrl
    · simp only [twoPC_other hi0 hi1] at hctrl
      exact False.elim hctrl

/-- The final timestamp reached by the explicit timed realization of `trapTrace`. -/
def trapEndTime (p : TimingParams) : ℝ :=
  2 * p.regularLower + max p.checkLower p.regularLower + p.checkLower + 4 * p.regularLower

/-- Concrete timed realization of the exact 17-step `trapTrace p0 p1` whenever
`p.WellFormed` and `p.checkLower ≤ p.regularUpper` (including the exact boundary
`p.checkLower = p.regularUpper`). -/
theorem timed_trapTrace_reachable {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (hweak : p.checkLower ≤ p.regularUpper)
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (x0 : Option (Fin n)) :
    ∃ tr : List (TimedLabel n),
      procTrace tr = trapTrace p0 p1 ∧
      TimedFinExec p (TimedState.initWith n x0) tr
        { core := trapState p0 p1,
          now := trapEndTime p,
          last := twoProcClock p0 p1 (trapEndTime p) (trapEndTime p) } := by
  have hrL : 0 < p.regularLower := hp.1
  have hrLU : p.regularLower ≤ p.regularUpper := hp.2.1
  have hcL : 0 < p.checkLower := hp.2.2.1
  have hcLU : p.checkLower ≤ p.checkUpper := hp.2.2.2
  let rL := p.regularLower
  let cL := p.checkLower
  let m : ℝ := max cL rL
  have hcm : cL ≤ m := le_max_left cL rL
  have hrm : rL ≤ m := le_max_right cL rL
  have hmu : m ≤ p.regularUpper := max_le hweak hrLU
  let T : ℝ := 2 * rL + m + cL
  -- Untimed core states along the 17-step `trapTrace`.
  let s0  : State n := { turn := none,    x := x0,      y := false, pc := twoPC p0 p1 .rem       .rem }
  let s1  : State n := { turn := none,    x := x0,      y := false, pc := twoPC p0 p1 .pollTurn  .rem }
  let s2  : State n := { turn := none,    x := x0,      y := false, pc := twoPC p0 p1 .pollTurn  .pollTurn }
  let s3  : State n := { turn := none,    x := x0,      y := false, pc := twoPC p0 p1 .writeTurn .pollTurn }
  let s4  : State n := { turn := none,    x := x0,      y := false, pc := twoPC p0 p1 .writeTurn .writeTurn }
  let s5  : State n := { turn := some p0, x := x0,      y := false, pc := twoPC p0 p1 .checkTurn .writeTurn }
  let s6  : State n := { turn := some p0, x := x0,      y := false, pc := twoPC p0 p1 .writeX    .writeTurn }
  let s7  : State n := { turn := some p1, x := x0,      y := false, pc := twoPC p0 p1 .writeX    .checkTurn }
  let s8  : State n := { turn := some p1, x := x0,      y := false, pc := twoPC p0 p1 .writeX    .writeX }
  let s9  : State n := { turn := some p1, x := some p0, y := false, pc := twoPC p0 p1 .readY     .writeX }
  let s10 : State n := { turn := some p1, x := some p1, y := false, pc := twoPC p0 p1 .readY     .readY }
  let s11 : State n := { turn := some p1, x := some p1, y := false, pc := twoPC p0 p1 .setY      .readY }
  let s12 : State n := { turn := some p1, x := some p1, y := false, pc := twoPC p0 p1 .setY      .setY }
  let s13 : State n := { turn := some p1, x := some p1, y := true,  pc := twoPC p0 p1 .checkX    .setY }
  let s14 : State n := { turn := some p1, x := some p1, y := true,  pc := twoPC p0 p1 .checkX    .checkX }
  let s15 : State n := { turn := some p1, x := some p1, y := true,  pc := twoPC p0 p1 .writeX    .checkX }
  let s16 : State n := { turn := some p1, x := some p0, y := true,  pc := twoPC p0 p1 .readY     .checkX }
  let s17 : State n := { turn := some p1, x := some p0, y := true,  pc := twoPC p0 p1 .readY     .writeX }
  -- Timed states along the 26-step timed schedule (17 procs + 9 delays).
  let u0  : TimedState n := { core := s0,  now := 0,           last := twoProcClock p0 p1 0            0 }
  let u1  : TimedState n := { core := s1,  now := 0,           last := twoProcClock p0 p1 0            0 }
  let u2  : TimedState n := { core := s1,  now := rL,          last := twoProcClock p0 p1 0            0 }
  let u3  : TimedState n := { core := s2,  now := rL,          last := twoProcClock p0 p1 0            rL }
  let u4  : TimedState n := { core := s3,  now := rL,          last := twoProcClock p0 p1 rL           rL }
  let u5  : TimedState n := { core := s3,  now := 2 * rL,      last := twoProcClock p0 p1 rL           rL }
  let u6  : TimedState n := { core := s4,  now := 2 * rL,      last := twoProcClock p0 p1 rL           (2 * rL) }
  let u7  : TimedState n := { core := s5,  now := 2 * rL,      last := twoProcClock p0 p1 (2 * rL)     (2 * rL) }
  let u8  : TimedState n := { core := s5,  now := 2 * rL + cL, last := twoProcClock p0 p1 (2 * rL)     (2 * rL) }
  let u9  : TimedState n := { core := s6,  now := 2 * rL + cL, last := twoProcClock p0 p1 (2 * rL + cL) (2 * rL) }
  let u10 : TimedState n := { core := s6,  now := 2 * rL + m,  last := twoProcClock p0 p1 (2 * rL + cL) (2 * rL) }
  let u11 : TimedState n := { core := s7,  now := 2 * rL + m,  last := twoProcClock p0 p1 (2 * rL + cL) (2 * rL + m) }
  let u12 : TimedState n := { core := s7,  now := T,           last := twoProcClock p0 p1 (2 * rL + cL) (2 * rL + m) }
  let u13 : TimedState n := { core := s8,  now := T,           last := twoProcClock p0 p1 (2 * rL + cL) T }
  let u14 : TimedState n := { core := s9,  now := T,           last := twoProcClock p0 p1 T            T }
  let u15 : TimedState n := { core := s9,  now := T + rL,      last := twoProcClock p0 p1 T            T }
  let u16 : TimedState n := { core := s10, now := T + rL,      last := twoProcClock p0 p1 T            (T + rL) }
  let u17 : TimedState n := { core := s11, now := T + rL,      last := twoProcClock p0 p1 (T + rL)     (T + rL) }
  let u18 : TimedState n := { core := s11, now := T + 2 * rL,  last := twoProcClock p0 p1 (T + rL)     (T + rL) }
  let u19 : TimedState n := { core := s12, now := T + 2 * rL,  last := twoProcClock p0 p1 (T + rL)     (T + 2 * rL) }
  let u20 : TimedState n := { core := s13, now := T + 2 * rL,  last := twoProcClock p0 p1 (T + 2 * rL) (T + 2 * rL) }
  let u21 : TimedState n := { core := s13, now := T + 3 * rL,  last := twoProcClock p0 p1 (T + 2 * rL) (T + 2 * rL) }
  let u22 : TimedState n := { core := s14, now := T + 3 * rL,  last := twoProcClock p0 p1 (T + 2 * rL) (T + 3 * rL) }
  let u23 : TimedState n := { core := s15, now := T + 3 * rL,  last := twoProcClock p0 p1 (T + 3 * rL) (T + 3 * rL) }
  let u24 : TimedState n := { core := s15, now := T + 4 * rL,  last := twoProcClock p0 p1 (T + 3 * rL) (T + 3 * rL) }
  let u25 : TimedState n := { core := s16, now := T + 4 * rL,  last := twoProcClock p0 p1 (T + 4 * rL) (T + 3 * rL) }
  let u26 : TimedState n := { core := s17, now := T + 4 * rL,  last := twoProcClock p0 p1 (T + 4 * rL) (T + 4 * rL) }
  have hu0 : TimedState.initWith n x0 = u0 := by
    simp only [TimedState.initWith, State.initWith, u0, s0, twoPC_rem, twoProcClock_zero]
  -- Core untimed steps.
  have c1 : Step s0 p0 .req s1 :=
    step_of_eq (Step.req (s := s0) (i := p0) (twoPC_left p0 p1 .rem .rem))
      (by dsimp only [s0, s1]; rw [update_twoPC_left])
  have c2 : Step s1 p1 .req s2 :=
    step_of_eq (Step.req (s := s1) (i := p1) (twoPC_right hne .pollTurn .rem))
      (by dsimp only [s1, s2]; rw [update_twoPC_right hne])
  have c3 : Step s2 p0 .pollTurnEmpty s3 :=
    step_of_eq (Step.pollTurnEmpty (s := s2) (i := p0) (twoPC_left p0 p1 .pollTurn .pollTurn) rfl)
      (by dsimp only [s2, s3]; rw [update_twoPC_left])
  have c4 : Step s3 p1 .pollTurnEmpty s4 :=
    step_of_eq (Step.pollTurnEmpty (s := s3) (i := p1) (twoPC_right hne .writeTurn .pollTurn) rfl)
      (by dsimp only [s3, s4]; rw [update_twoPC_right hne])
  have c5 : Step s4 p0 .writeTurn s5 :=
    step_of_eq (Step.writeTurn (s := s4) (i := p0) (twoPC_left p0 p1 .writeTurn .writeTurn))
      (by dsimp only [s4, s5]; rw [update_twoPC_left])
  have c6 : Step s5 p0 .checkTurnOk s6 :=
    step_of_eq (Step.checkTurnOk (s := s5) (i := p0) (twoPC_left p0 p1 .checkTurn .writeTurn) rfl)
      (by dsimp only [s5, s6]; rw [update_twoPC_left])
  have c7 : Step s6 p1 .writeTurn s7 :=
    step_of_eq (Step.writeTurn (s := s6) (i := p1) (twoPC_right hne .writeX .writeTurn))
      (by dsimp only [s6, s7]; rw [update_twoPC_right hne])
  have c8 : Step s7 p1 .checkTurnOk s8 :=
    step_of_eq (Step.checkTurnOk (s := s7) (i := p1) (twoPC_right hne .writeX .checkTurn) rfl)
      (by dsimp only [s7, s8]; rw [update_twoPC_right hne])
  have c9 : Step s8 p0 .writeX s9 :=
    step_of_eq (Step.writeX (s := s8) (i := p0) (twoPC_left p0 p1 .writeX .writeX))
      (by dsimp only [s8, s9]; rw [update_twoPC_left])
  have c10 : Step s9 p1 .writeX s10 :=
    step_of_eq (Step.writeX (s := s9) (i := p1) (twoPC_right hne .readY .writeX))
      (by dsimp only [s9, s10]; rw [update_twoPC_right hne])
  have c11 : Step s10 p0 .readYFree s11 :=
    step_of_eq (Step.readYFree (s := s10) (i := p0) (twoPC_left p0 p1 .readY .readY) rfl)
      (by dsimp only [s10, s11]; rw [update_twoPC_left])
  have c12 : Step s11 p1 .readYFree s12 :=
    step_of_eq (Step.readYFree (s := s11) (i := p1) (twoPC_right hne .setY .readY) rfl)
      (by dsimp only [s11, s12]; rw [update_twoPC_right hne])
  have c13 : Step s12 p0 .setY s13 :=
    step_of_eq (Step.setY (s := s12) (i := p0) (twoPC_left p0 p1 .setY .setY))
      (by dsimp only [s12, s13]; rw [update_twoPC_left])
  have c14 : Step s13 p1 .setY s14 :=
    step_of_eq (Step.setY (s := s13) (i := p1) (twoPC_right hne .checkX .setY))
      (by dsimp only [s13, s14]; rw [update_twoPC_right hne])
  have c15 : Step s14 p0 .checkXFail s15 :=
    step_of_eq (Step.checkXFail (s := s14) (i := p0) (twoPC_left p0 p1 .checkX .checkX)
      (fun h => hne (Option.some.inj h).symm))
      (by dsimp only [s14, s15]; rw [update_twoPC_left])
  have c16 : Step s15 p0 .writeX s16 :=
    step_of_eq (Step.writeX (s := s15) (i := p0) (twoPC_left p0 p1 .writeX .checkX))
      (by dsimp only [s15, s16]; rw [update_twoPC_left])
  have c17 : Step s16 p1 .checkXFail s17 :=
    step_of_eq (Step.checkXFail (s := s16) (i := p1) (twoPC_right hne .readY .checkX)
      (fun h => hne (Option.some.inj h)))
      (by dsimp only [s16, s17]; rw [update_twoPC_right hne])
  -- Timed transitions.
  have t1 : TimedStep p u0 (.proc p0 .req) u1 :=
    timedStep_of_eq (TimedStep.proc (p := p) (s := u0) c1 (fun h => False.elim h))
      (by dsimp only [u0, u1]; rw [update_twoProcClock_left])
  have t2 : TimedStep p u1 (.delay rL) u2 :=
    twoPC_delay_step hne (by linarith) (fun _ => by simp [upperBound]; linarith) (fun h => False.elim h)
  have t3 : TimedStep p u2 (.proc p1 .req) u3 :=
    timedStep_of_eq (TimedStep.proc (p := p) (s := u2) c2 (fun h => False.elim h))
      (by dsimp only [u2, u3]; rw [update_twoProcClock_right hne])
  have t4 : TimedStep p u3 (.proc p0 .pollTurnEmpty) u4 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u3) c3
        (fun _ => by simp only [u3, s2, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u3, u4]; rw [update_twoProcClock_left])
  have t5 : TimedStep p u4 (.delay (2 * rL)) u5 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t6 : TimedStep p u5 (.proc p1 .pollTurnEmpty) u6 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u5) c4
        (fun _ => by simp only [u5, s3, twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
      (by dsimp only [u5, u6]; rw [update_twoProcClock_right hne])
  have t7 : TimedStep p u6 (.proc p0 .writeTurn) u7 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u6) c5
        (fun _ => by simp only [u6, s4, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u6, u7]; rw [update_twoProcClock_left])
  have t8 : TimedStep p u7 (.delay (2 * rL + cL)) u8 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t9 : TimedStep p u8 (.proc p0 .checkTurnOk) u9 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u8) c6
        (fun _ => by simp only [u8, s5, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u8, u9]; rw [update_twoProcClock_left])
  have t10 : TimedStep p u9 (.delay (2 * rL + m)) u10 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t11 : TimedStep p u10 (.proc p1 .writeTurn) u11 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u10) c7
        (fun _ => by simp only [u10, s6, twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
      (by dsimp only [u10, u11]; rw [update_twoProcClock_right hne])
  have t12 : TimedStep p u11 (.delay T) u12 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t13 : TimedStep p u12 (.proc p1 .checkTurnOk) u13 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u12) c8
        (fun _ => by simp only [u12, s7, twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
      (by dsimp only [u12, u13]; rw [update_twoProcClock_right hne])
  have t14 : TimedStep p u13 (.proc p0 .writeX) u14 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u13) c9
        (fun _ => by simp only [u13, s8, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u13, u14]; rw [update_twoProcClock_left])
  have t15 : TimedStep p u14 (.delay (T + rL)) u15 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t16 : TimedStep p u15 (.proc p1 .writeX) u16 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u15) c10
        (fun _ => by simp only [u15, s9, twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
      (by dsimp only [u15, u16]; rw [update_twoProcClock_right hne])
  have t17 : TimedStep p u16 (.proc p0 .readYFree) u17 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u16) c11
        (fun _ => by simp only [u16, s10, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u16, u17]; rw [update_twoProcClock_left])
  have t18 : TimedStep p u17 (.delay (T + 2 * rL)) u18 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t19 : TimedStep p u18 (.proc p1 .readYFree) u19 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u18) c12
        (fun _ => by simp only [u18, s11, twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
      (by dsimp only [u18, u19]; rw [update_twoProcClock_right hne])
  have t20 : TimedStep p u19 (.proc p0 .setY) u20 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u19) c13
        (fun _ => by simp only [u19, s12, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u19, u20]; rw [update_twoProcClock_left])
  have t21 : TimedStep p u20 (.delay (T + 3 * rL)) u21 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t22 : TimedStep p u21 (.proc p1 .setY) u22 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u21) c14
        (fun _ => by simp only [u21, s13, twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
      (by dsimp only [u21, u22]; rw [update_twoProcClock_right hne])
  have t23 : TimedStep p u22 (.proc p0 .checkXFail) u23 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u22) c15
        (fun _ => by simp only [u22, s14, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u22, u23]; rw [update_twoProcClock_left])
  have t24 : TimedStep p u23 (.delay (T + 4 * rL)) u24 :=
    twoPC_delay_step hne (by linarith)
      (fun _ => by simp [upperBound]; linarith)
      (fun _ => by simp [upperBound]; linarith)
  have t25 : TimedStep p u24 (.proc p0 .writeX) u25 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u24) c16
        (fun _ => by simp only [u24, s15, twoPC_left, twoProcClock_left, lowerBound]; linarith))
      (by dsimp only [u24, u25]; rw [update_twoProcClock_left])
  have t26 : TimedStep p u25 (.proc p1 .checkXFail) u26 :=
    timedStep_of_eq
      (TimedStep.proc (p := p) (s := u25) c17
        (fun _ => by simp only [u25, s16, twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
      (by dsimp only [u25, u26]; rw [update_twoProcClock_right hne])
  let tr : List (TimedLabel n) :=
    [ .proc p0 .req, .delay rL, .proc p1 .req, .proc p0 .pollTurnEmpty,
      .delay (2 * rL), .proc p1 .pollTurnEmpty, .proc p0 .writeTurn,
      .delay (2 * rL + cL), .proc p0 .checkTurnOk,
      .delay (2 * rL + m), .proc p1 .writeTurn,
      .delay T, .proc p1 .checkTurnOk, .proc p0 .writeX,
      .delay (T + rL), .proc p1 .writeX, .proc p0 .readYFree,
      .delay (T + 2 * rL), .proc p1 .readYFree, .proc p0 .setY,
      .delay (T + 3 * rL), .proc p1 .setY, .proc p0 .checkXFail,
      .delay (T + 4 * rL), .proc p0 .writeX, .proc p1 .checkXFail ]
  have hfin : TimedFinExec p (TimedState.initWith n x0) tr u26 := by
    rw [hu0]
    exact
      TimedFinExec.cons t1 (TimedFinExec.cons t2 (TimedFinExec.cons t3 (TimedFinExec.cons t4
        (TimedFinExec.cons t5 (TimedFinExec.cons t6 (TimedFinExec.cons t7 (TimedFinExec.cons t8
          (TimedFinExec.cons t9 (TimedFinExec.cons t10 (TimedFinExec.cons t11 (TimedFinExec.cons t12
            (TimedFinExec.cons t13 (TimedFinExec.cons t14 (TimedFinExec.cons t15 (TimedFinExec.cons t16
              (TimedFinExec.cons t17 (TimedFinExec.cons t18 (TimedFinExec.cons t19 (TimedFinExec.cons t20
                (TimedFinExec.cons t21 (TimedFinExec.cons t22 (TimedFinExec.cons t23 (TimedFinExec.cons t24
                  (TimedFinExec.cons t25 (TimedFinExec.cons t26 (TimedFinExec.nil u26))))))))))))))))))))))))))
  have hproc : procTrace tr = trapTrace p0 p1 := rfl
  have hs17_eq : s17 = trapState p0 p1 := by
    have hex1 : Exec (State.initWith n x0) (trapTrace p0 p1) s17 := by
      have h := timedFinExec_to_exec hfin
      rwa [hproc] at h
    exact exec_deterministic hex1 (exec_to_trapState hne x0)
  have hu26_eq : u26 =
      { core := trapState p0 p1,
        now := trapEndTime p,
        last := twoProcClock p0 p1 (trapEndTime p) (trapEndTime p) } := by
    dsimp only [u26, trapEndTime, T, m, rL, cL]
    rw [hs17_eq]
  exact ⟨tr, hproc, hu26_eq ▸ hfin⟩

/-- Infinite timed execution suffix starting at an arbitrary timed state `s₀`. -/
private structure TimedSuffix (p : TimingParams) {n : Nat} (s₀ : TimedState n) where
  state : Nat → TimedState n
  label : Nat → TimedLabel n
  start : state 0 = s₀
  step : ∀ k, TimedStep p (state k) (label k) (state (k + 1))
  divergent : ∀ T : ℝ, ∃ k, T < (state k).now

private theorem TimedFinExec.exists_appendSuffix {p : TimingParams} {n : Nat}
    {s₀ s₁ : TimedState n} {tr : List (TimedLabel n)}
    (hfin : TimedFinExec p s₀ tr s₁) (hsuf : TimedSuffix p s₁) :
    ∃ suf : TimedSuffix p s₀, ∀ k, suf.state (tr.length + k) = hsuf.state k := by
  induction hfin with
  | nil _ =>
      exact ⟨hsuf, fun _ => by simp⟩
  | @cons s_a _ _ lbl _ hstep _ ih =>
      obtain ⟨tail, hshift⟩ := ih hsuf
      refine ⟨{
        state := fun k => match k with | 0 => s_a | k + 1 => tail.state k
        label := fun k => match k with | 0 => lbl | k + 1 => tail.label k
        start := rfl
        step := fun k => match k with
          | 0 => by simpa only [tail.start] using hstep
          | k + 1 => tail.step k
        divergent := fun T => by
          obtain ⟨k, hk⟩ := tail.divergent T
          exact ⟨k + 1, hk⟩
      }, fun k => ?_⟩
      simp only [List.length_cons, Nat.succ_add]
      exact hshift k

private def trapLoopState {n : Nat} (p : TimingParams) (p0 p1 : Fin n) (tBase : ℝ)
    (q r : Nat) : TimedState n :=
  let rL := p.regularLower
  let tq := tBase + (q : ℝ) * (2 * rL)
  match r with
  | 0 =>
      { core := { turn := some p1, x := some p0, y := true, pc := twoPC p0 p1 .readY .writeX },
        now := tq, last := twoProcClock p0 p1 tq tq }
  | 1 =>
      { core := { turn := some p1, x := some p0, y := true, pc := twoPC p0 p1 .readY .writeX },
        now := tq + rL, last := twoProcClock p0 p1 tq tq }
  | 2 =>
      { core := { turn := some p1, x := some p0, y := true, pc := twoPC p0 p1 .writeX .writeX },
        now := tq + rL, last := twoProcClock p0 p1 (tq + rL) tq }
  | 3 =>
      { core := { turn := some p1, x := some p1, y := true, pc := twoPC p0 p1 .writeX .readY },
        now := tq + rL, last := twoProcClock p0 p1 (tq + rL) (tq + rL) }
  | 4 =>
      { core := { turn := some p1, x := some p1, y := true, pc := twoPC p0 p1 .writeX .readY },
        now := tq + 2 * rL, last := twoProcClock p0 p1 (tq + rL) (tq + rL) }
  | _ =>
      { core := { turn := some p1, x := some p0, y := true, pc := twoPC p0 p1 .readY .readY },
        now := tq + 2 * rL, last := twoProcClock p0 p1 (tq + 2 * rL) (tq + rL) }

private def trapLoopLabel {n : Nat} (p : TimingParams) (p0 p1 : Fin n) (tBase : ℝ)
    (q r : Nat) : TimedLabel n :=
  let rL := p.regularLower
  let tq := tBase + (q : ℝ) * (2 * rL)
  match r with
  | 0 => .delay (tq + rL)
  | 1 => .proc p0 .readYBusy
  | 2 => .proc p1 .writeX
  | 3 => .delay (tq + 2 * rL)
  | 4 => .proc p0 .writeX
  | _ => .proc p1 .readYBusy

private def trapLoopSuffix {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) {p0 p1 : Fin n} (hne : p0 ≠ p1) (tBase : ℝ) :
    TimedSuffix p
      { core := { turn := some p1, x := some p0, y := true, pc := twoPC p0 p1 .readY .writeX },
        now := tBase, last := twoProcClock p0 p1 tBase tBase } where
  state := fun k => trapLoopState p p0 p1 tBase (k / 6) (k % 6)
  label := fun k => trapLoopLabel p p0 p1 tBase (k / 6) (k % 6)
  start := by
    simp [trapLoopState]
  step := fun k => by
    have hrL : 0 < p.regularLower := hp.1
    have hrLU : p.regularLower ≤ p.regularUpper := hp.2.1
    have hlt : k % 6 < 6 := Nat.mod_lt k (by decide)
    rcases (by omega :
      k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5)
      with h0 | h1 | h2 | h3 | h4 | h5
    · have hq : (k + 1) / 6 = k / 6 := by omega
      have hr : (k + 1) % 6 = 1 := by omega
      rw [h0, hq, hr]
      exact twoPC_delay_step hne (by linarith)
        (fun _ => by simp [upperBound]; linarith)
        (fun _ => by simp [upperBound]; linarith)
    · have hq : (k + 1) / 6 = k / 6 := by omega
      have hr : (k + 1) % 6 = 2 := by omega
      rw [h1, hq, hr]
      simp only [trapLoopState, trapLoopLabel]
      exact timedStep_of_eq
        (TimedStep.proc (p := p)
          (step_of_eq (Step.readYBusy (i := p0) (twoPC_left p0 p1 .readY .writeX) rfl)
            (by rw [update_twoPC_left]))
          (fun _ => by simp only [twoPC_left, twoProcClock_left, lowerBound]; linarith))
        (by rw [update_twoProcClock_left])
    · have hq : (k + 1) / 6 = k / 6 := by omega
      have hr : (k + 1) % 6 = 3 := by omega
      rw [h2, hq, hr]
      simp only [trapLoopState, trapLoopLabel]
      exact timedStep_of_eq
        (TimedStep.proc (p := p)
          (step_of_eq (Step.writeX (i := p1) (twoPC_right hne .writeX .writeX))
            (by rw [update_twoPC_right hne]))
          (fun _ => by simp only [twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
        (by rw [update_twoProcClock_right hne])
    · have hq : (k + 1) / 6 = k / 6 := by omega
      have hr : (k + 1) % 6 = 4 := by omega
      rw [h3, hq, hr]
      exact twoPC_delay_step hne (by linarith)
        (fun _ => by simp [upperBound]; linarith)
        (fun _ => by simp [upperBound]; linarith)
    · have hq : (k + 1) / 6 = k / 6 := by omega
      have hr : (k + 1) % 6 = 5 := by omega
      rw [h4, hq, hr]
      simp only [trapLoopState, trapLoopLabel]
      exact timedStep_of_eq
        (TimedStep.proc (p := p)
          (step_of_eq (Step.writeX (i := p0) (twoPC_left p0 p1 .writeX .readY))
            (by rw [update_twoPC_left]))
          (fun _ => by simp only [twoPC_left, twoProcClock_left, lowerBound]; linarith))
        (by rw [update_twoProcClock_left])
    · have hq : (k + 1) / 6 = k / 6 + 1 := by omega
      have hr : (k + 1) % 6 = 0 := by omega
      rw [h5, hq, hr]
      simp only [trapLoopState, trapLoopLabel]
      have htime : tBase + ((k / 6 + 1 : Nat) : ℝ) * (2 * p.regularLower) =
          tBase + ((k / 6 : Nat) : ℝ) * (2 * p.regularLower) + 2 * p.regularLower := by
        push_cast; ring
      rw [htime]
      exact timedStep_of_eq
        (TimedStep.proc (p := p)
          (step_of_eq (Step.readYBusy (i := p1) (twoPC_right hne .readY .readY) rfl)
            (by rw [update_twoPC_right hne]))
          (fun _ => by simp only [twoPC_right hne, twoProcClock_right hne, lowerBound]; linarith))
        (by rw [update_twoProcClock_right hne])
  divergent := fun T => by
    have hpos : 0 < 2 * p.regularLower := by linarith [hp.1]
    obtain ⟨q, hq⟩ := Archimedean.arch (T - tBase + 1) hpos
    rw [nsmul_eq_mul] at hq
    refine ⟨6 * q, ?_⟩
    have hdiv6 : (6 * q) / 6 = q := by omega
    have hmod6 : (6 * q) % 6 = 0 := by omega
    rw [hdiv6, hmod6]
    change T < tBase + (q : ℝ) * (2 * p.regularLower)
    linarith

theorem timedExec_inTrap_preserved {p : TimingParams} {n : Nat}
    (exec : TimedExec p n) {k : Nat}
    (htrap : InTrap (exec.state k).core) :
    ∀ m ≥ k, InTrap (exec.state m).core := by
  intro m hkm
  suffices h : ∀ d, InTrap (exec.state (k + d)).core by
    have h' := h (m - k)
    rwa [Nat.add_sub_of_le hkm] at h'
  intro d
  induction d with
  | zero => simpa using htrap
  | succ d ih =>
      change InTrap (exec.state (k + d + 1)).core
      rcases timedStep_cases (exec.step (k + d)) with
        ⟨_, _, _, _, hs'⟩ | ⟨_, _, _, hcore, _, _, _⟩
      · rw [hs']; exact ih
      · exact inTrap_step ih hcore

theorem timedExec_inTrap_retry_preserved {p : TimingParams} {n : Nat}
    (exec : TimedExec p n) {k : Nat} {i : Fin n}
    (htrap : InTrap (exec.state k).core)
    (hretry : ((exec.state k).core.pc i).isInnerRetryPhase) :
    ∀ m ≥ k, ((exec.state m).core.pc i).isInnerRetryPhase := by
  intro m hkm
  suffices h : ∀ d, ((exec.state (k + d)).core.pc i).isInnerRetryPhase by
    have h' := h (m - k)
    rwa [Nat.add_sub_of_le hkm] at h'
  intro d
  induction d with
  | zero => simpa using hretry
  | succ d ih =>
      change ((exec.state (k + d + 1)).core.pc i).isInnerRetryPhase
      rcases timedStep_cases (exec.step (k + d)) with
        ⟨_, _, _, _, hs'⟩ | ⟨_, _, _, hcore, _, _, _⟩
      · rw [hs']; exact ih
      · exact inTrap_retry_step
          (timedExec_inTrap_preserved exec htrap (k + d) (by omega)) ih hcore

/-- Sharpness theorem for `regularUpper < checkLower`:
whenever `p.WellFormed` and `p.checkLower ≤ p.regularUpper` (even at the exact boundary
`p.checkLower = p.regularUpper`), for any `n` with distinct participants `p0 ≠ p1` and
arbitrary initial `x0`, there exists an infinite time-divergent `TimedExec p n` starting
at `TimedState.initWith n x0` that reaches `trapState p0 p1` at index `k`, where both
`p0` and `p1` are trying and no process is critical, yet for every `m ≥ k`, `InTrap`
persists, `y = true`, both participants remain trying, and NO process ever enters `crit`
or `clearY` (directly refuting `trying_progress`). -/
theorem timed_trap_infinite_exec {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (hweak : p.checkLower ≤ p.regularUpper)
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (x0 : Option (Fin n)) :
    ∃ (exec : TimedExec p n) (k : Nat),
      exec.state 0 = TimedState.initWith n x0 ∧
      (exec.state k).core = trapState p0 p1 ∧
      ((exec.state k).core.pc p0).isTrying ∧
      ((exec.state k).core.pc p1).isTrying ∧
      (∀ j : Fin n, (exec.state k).core.pc j ≠ .crit) ∧
      (∀ m ≥ k,
        InTrap (exec.state m).core ∧
        (exec.state m).core.y = true ∧
        ((exec.state m).core.pc p0).isTrying ∧
        ((exec.state m).core.pc p1).isTrying ∧
        (∀ j : Fin n, (exec.state m).core.pc j ≠ .crit) ∧
        (∀ j : Fin n, (exec.state m).core.pc j ≠ .clearY)) := by
  obtain ⟨tr, hproc, hfin⟩ := timed_trapTrace_reachable hp hweak hne x0
  -- Identify the loop's starting core state with `trapState p0 p1` by unfolding the two finite process maps.
  let sTrap : State n :=
    { turn := some p1, x := some p0, y := true, pc := twoPC p0 p1 .readY .writeX }
  have hsTrap_eq : sTrap = trapState p0 p1 := rfl
  have hfin' : TimedFinExec p (TimedState.initWith n x0) tr
      { core := sTrap, now := trapEndTime p,
        last := twoProcClock p0 p1 (trapEndTime p) (trapEndTime p) } :=
    hsTrap_eq.symm ▸ hfin
  obtain ⟨suf, hshift⟩ :=
    TimedFinExec.exists_appendSuffix hfin' (trapLoopSuffix hp hne (trapEndTime p))
  let exec : TimedExec p n :=
    { state := suf.state
      label := suf.label
      init := suf.start.symm ▸ TimedState.initWith_isInit n x0
      step := suf.step
      divergent := suf.divergent }
  have hk_state : exec.state tr.length =
      { core := sTrap, now := trapEndTime p,
        last := twoProcClock p0 p1 (trapEndTime p) (trapEndTime p) } := by
    have h0 := hshift 0
    simp only [Nat.add_zero] at h0
    exact h0.trans (trapLoopSuffix hp hne (trapEndTime p)).start
  have hk_core : (exec.state tr.length).core = trapState p0 p1 := by
    rw [hk_state]; exact hsTrap_eq
  have htrap_k : InTrap (exec.state tr.length).core := by
    rw [hk_core]; exact trapState_inTrap p0 p1
  have hr0_k : ((exec.state tr.length).core.pc p0).isInnerRetryPhase := by
    rw [hk_state]; simp [sTrap, twoPC_left]
  have hr1_k : ((exec.state tr.length).core.pc p1).isInnerRetryPhase := by
    rw [hk_state]; simp [sTrap, twoPC_right hne]
  refine ⟨exec, tr.length, suf.start, hk_core,
    PC.isTrying_of_isInnerRetryPhase hr0_k,
    PC.isTrying_of_isInnerRetryPhase hr1_k,
    inTrap_no_crit htrap_k,
    fun m hm => ?_⟩
  have htrap_m := timedExec_inTrap_preserved exec htrap_k m hm
  have hr0_m := timedExec_inTrap_retry_preserved exec htrap_k hr0_k m hm
  have hr1_m := timedExec_inTrap_retry_preserved exec htrap_k hr1_k m hm
  exact ⟨htrap_m, htrap_m.1,
    PC.isTrying_of_isInnerRetryPhase hr0_m,
    PC.isTrying_of_isInnerRetryPhase hr1_m,
    inTrap_no_crit htrap_m,
    inTrap_no_clearY htrap_m⟩

/-- Named two-process sharpness corollary at the exact boundary `checkLower = regularUpper`:
for any well-formed `TimingParams` with `p.checkLower = p.regularUpper` and any initial
`x0 : Option (Fin 2)`, safety (`timed_mutual_exclusion`) still holds on every timed
execution, while collective `trying_progress` fails on an explicit infinite time-divergent
execution reaching `trapState proc0 proc1`. -/
theorem twoProcess_sharp_boundary_counterexample {p : TimingParams}
    (hp : p.WellFormed) (hEq : p.checkLower = p.regularUpper) (x0 : Option (Fin 2)) :
    (∀ (exec : TimedExec p 2) (k : Nat) (i j : Fin 2),
      (exec.state k).core.pc i = .crit → (exec.state k).core.pc j = .crit → i = j) ∧
    (∃ (exec : TimedExec p 2) (k : Nat),
      exec.state 0 = TimedState.initWith 2 x0 ∧
      ((exec.state k).core.pc proc0).isTrying ∧
      (∀ j : Fin 2, (exec.state k).core.pc j ≠ .crit) ∧
      ¬ (∃ m, k < m ∧ ∃ j : Fin 2, (exec.state m).core.pc j = .crit)) := by
  refine ⟨fun exec k _ _ hi hj => timed_mutual_exclusion exec k hi hj, ?_⟩
  obtain ⟨exec, k, h0, _, htry0, _, hnocrit, hforever⟩ :=
    timed_trap_infinite_exec hp (le_of_eq hEq) proc0_ne_proc1 x0
  refine ⟨exec, k, h0, htry0, hnocrit, ?_⟩
  intro ⟨m, hkm, j, hcrit⟩
  exact (hforever m (by omega)).2.2.2.2.1 j hcrit

end SharpnessAndNegativeControls

end DistributedAlgorithms.SharedMemory.FischerS.Timed

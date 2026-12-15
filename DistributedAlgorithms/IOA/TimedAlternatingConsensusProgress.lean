import Mathlib
import DistributedAlgorithms.IOA.TimedAlternatingConsensus

/-!
# Timed Alternating-Value Consensus: Termination and Real-Time Progress Bounds

This module proves early-stopping termination and quantitative real-time upper bounds
for `DistributedAlgorithms.IOA.TimedAlternatingConsensus.Trace` layered over
`DistributedAlgorithms.IOA.TimedHeartbeatDetector.Execution`, corresponding to
Lynch §25.4.3 and Attiya–Dwork–Lynch–Stockmeyer (JACM 1994, §5.3).

## Model Constants

- `fastStep P = P.d + 2 * P.b`: one point-to-point message delay `P.d` plus at most `2 * P.b`
  for the minimal strict crossing cut past a real-time threshold and the subsequent local tick
  or stop event.
- `rawTimeout P = P.d + ((P.m : ℝ) + 1) * P.b`: finite-horizon crash-detection delay from a
  peer's actual crash cut to permanent suspicion by any live observer.
- `timeoutStep P = P.d + ((P.m : ℝ) + 3) * P.b`: `rawTimeout P + 2 * P.b`, adding crossing and
  decision-tick slack to one worst-case heartbeat timeout.
- Startup overhead `2 * P.b`: suffices for every process either to complete its phase-`0` move
  (advance or decision) or to stop.
- `generalDeadline P f = 2 * P.b + ((2 * f + 1 : ℕ) : ℝ) * fastStep P + timeoutStep P`:
  general single-timeout deadline valid for all `f : ℕ`.
- `sharpDeadline P f`:
  - for `f = 0`: `2 * P.b + 2 * fastStep P` (two fast steps after startup, zero timeouts);
  - for `f > 0`: `2 * P.b + max (((2 * f + 2 : ℕ) : ℝ) * fastStep P) (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)`.

## Proof Overview

1. **Finite-horizon timing without permanent `Correct`**: because deciding processes quiesce
   via same-timestamp graceful stops, no process is assumed permanently alive. All crossing,
   tick-or-crash, and crash-detection bounds are proved up to a finite horizon `H` anchored by
   a single process alive at `H`. The top-level wrapper eliminates `H` by taking either a late
   actual decision tick of the target process or a sufficiently late cut if it never decides.
2. **Quiet phases and early stopping**: a positive phase `r` is quiet if some process `w` never
   receives tag `r` on any directed slot. Quietness excludes every completed phase-`r` relay
   (both from peers to `w` and by `w` itself), capping all phases at `r`. Under `P.SafeTimeout`
   and at most `f` physical crash-stop faults (excluding graceful quiescence), every phase in
   `1..f+1` whose successor is non-quiet forces a distinct interrupted decision attempt, so a
   least quiet phase `h` exists with `1 ≤ h ≤ f + 2`.
3. **Non-quiet relay chains**: along the provenance of a tag `r` sent to `p`, any uninterrupted
   ancestor shortcuts directly to `p`, while any interrupted ancestor cannot tick later and
   charges a distinct process in `interruptedTagSenders tr r`. These sets are pairwise disjoint
   across phases and contained in `physicalFaultSet tr`, so their total size is at most `f`.
   Each relay hop adds at most `P.d + P.b ≤ fastStep P`.
4. **Quiet-phase decision and sharp timeout charging**: at quiet phase `h`, graceful stops never
   require a heartbeat timeout—decisions at `h - 2` or `≥ h` already delivered tag `h - 1`,
   decisions `< h - 2` are ruled out by the `r + 2` phase bound, and decisions at `h - 1` would
   deliver tag `h` and trigger a forbidden completed relay. Only physical faults require a
   timeout, charged from the latest relevant physical failure time `T_f`. For `f > 0`, splitting
   on `h ≤ f`, on whether all physical faults precede `phaseCutoff tr (f - 1)`, or on a late
   physical fault (which forces `h = f + 1`, `interruptedTagCount tr (f - 1) ≤ f - 1`, and a
   completed phase-`(f - 1)` origin decision broadcasting tag `f` directly) yields the sharp
   bound `sharpDeadline P f`.
-/

namespace DistributedAlgorithms.IOA.TimedAlternatingConsensusProgress

open DistributedAlgorithms.IOA.TimedHeartbeatDetector
open DistributedAlgorithms.IOA.TimedRoundBarrier
open DistributedAlgorithms.IOA.TimedAlternatingConsensus
open Classical

section

variable {n : ℕ} {P : TimingParams}

/-! ### Part 1: Model Constants, Physical Fault Counting, and Basic Lemmas -/

/-- One fast communication-and-tick phase step (`d + 2b`). -/
def fastStep (P : TimingParams) : ℝ :=
  P.d + 2 * P.b

/-- Raw finite-horizon heartbeat crash-detection delay from an actual crash cut (`d + (m + 1)b`). -/
def rawTimeout (P : TimingParams) : ℝ :=
  P.d + ((P.m : ℝ) + 1) * P.b

/-- One worst-case heartbeat timeout plus crossing and local-tick slack (`d + (m + 3)b`). -/
def timeoutStep (P : TimingParams) : ℝ :=
  P.d + ((P.m : ℝ) + 3) * P.b

/-- General single-timeout real-time decision deadline for at most `f` physical faults. -/
def generalDeadline (P : TimingParams) (f : ℕ) : ℝ :=
  2 * P.b + ((2 * f + 1 : ℕ) : ℝ) * fastStep P + timeoutStep P

/-- Refined ADLS/Lynch real-time decision deadline in this heartbeat model: two fast steps after startup for `f = 0`,
    and `2b + max((2f + 2) * A, (2f - 1) * A + T)` for `f > 0`. -/
noncomputable def sharpDeadline (P : TimingParams) (f : ℕ) : ℝ :=
  if f = 0 then
    2 * P.b + 2 * fastStep P
  else
    2 * P.b +
      max (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
        (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)

theorem hb_pos (P : TimingParams) : 0 < P.b :=
  lt_of_lt_of_le P.ha_pos P.ha_le_b

theorem fastStep_pos (P : TimingParams) : 0 < fastStep P := by
  unfold fastStep
  have hb := hb_pos P
  have hd := P.hd_nonneg
  linarith

theorem fastStep_nonneg (P : TimingParams) : 0 ≤ fastStep P :=
  le_of_lt (fastStep_pos P)

theorem rawTimeout_pos (P : TimingParams) : 0 < rawTimeout P := by
  unfold rawTimeout
  have hb := hb_pos P
  have hd := P.hd_nonneg
  have hm : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hmb : 0 < ((P.m : ℝ) + 1) * P.b := mul_pos (by linarith) hb
  linarith

theorem rawTimeout_add_two_b (P : TimingParams) :
    rawTimeout P + 2 * P.b = timeoutStep P := by
  unfold rawTimeout timeoutStep
  ring

theorem fastStep_le_timeoutStep (P : TimingParams) : fastStep P ≤ timeoutStep P := by
  unfold fastStep timeoutStep
  have hb := hb_pos P
  have hm : (2 : ℝ) ≤ (P.m : ℝ) := by
    have h : ((2 : ℕ) : ℝ) ≤ (P.m : ℝ) := Nat.cast_le.mpr P.hm_ge_two
    simpa using h
  have hmul : 2 * P.b ≤ ((P.m : ℝ) + 3) * P.b :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hb)
  linarith

theorem timeoutStep_pos (P : TimingParams) : 0 < timeoutStep P :=
  lt_of_lt_of_le (fastStep_pos P) (fastStep_le_timeoutStep P)

theorem sharpDeadline_zero (P : TimingParams) :
    sharpDeadline P 0 = 2 * P.b + 2 * fastStep P := by
  unfold sharpDeadline
  rw [ite_eq_left rfl]

theorem sharpDeadline_pos (P : TimingParams) {f : ℕ} (hf : 0 < f) :
    sharpDeadline P f =
      2 * P.b +
        max (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
          (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P) := by
  unfold sharpDeadline
  rw [ite_eq_right (by omega)]

theorem sharpDeadline_le_generalDeadline (P : TimingParams) (f : ℕ) :
    sharpDeadline P f ≤ generalDeadline P f := by
  have hA := fastStep_nonneg P
  have hAT := fastStep_le_timeoutStep P
  by_cases hf : f = 0
  · subst hf
    rw [sharpDeadline_zero]
    unfold generalDeadline
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, one_mul]
    linarith
  · rw [sharpDeadline_pos P (by omega)]
    unfold generalDeadline
    have h1 : ((2 * f + 2 : ℕ) : ℝ) * fastStep P ≤
        ((2 * f + 1 : ℕ) : ℝ) * fastStep P + timeoutStep P := by
      have hcast : ((2 * f + 2 : ℕ) : ℝ) = ((2 * f + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
      linarith
    have h2 : ((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P ≤
        ((2 * f + 1 : ℕ) : ℝ) * fastStep P + timeoutStep P := by
      have hle : ((2 * f - 1 : ℕ) : ℝ) ≤ ((2 * f + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hmul : ((2 * f - 1 : ℕ) : ℝ) * fastStep P ≤ ((2 * f + 1 : ℕ) : ℝ) * fastStep P :=
        mul_le_mul_of_nonneg_right hle hA
      linarith
    have hmax := max_le h1 h2
    linarith

variable {E : Execution n P}

/-- Process `p` suffers a physical crash-stop fault at some cut (excluding graceful quiescence). -/
def HasPhysicalFault (tr : Trace E) (p : Fin n) : Prop :=
  ∃ c, tr.PhysicalFault c p

/-- Process `p` never suffers a physical crash-stop fault (it may still quiesce gracefully
    after completing a decision). -/
def PhysicallyCorrect (tr : Trace E) (p : Fin n) : Prop :=
  ∀ c, ¬ tr.PhysicalFault c p

/-- The finite set of all distinct processes that ever suffer a physical crash-stop fault. -/
noncomputable def physicalFaultSet (tr : Trace E) : Finset (Fin n) :=
  Finset.univ.filter (fun p => HasPhysicalFault tr p)

/-- At most `f` distinct processes ever suffer a physical crash-stop fault in trace `tr`. -/
def AtMostPhysicalFaults (tr : Trace E) (f : ℕ) : Prop :=
  (physicalFaultSet tr).card ≤ f

theorem mem_physicalFaultSet (tr : Trace E) {p : Fin n} :
    p ∈ physicalFaultSet tr ↔ HasPhysicalFault tr p := by
  simp [physicalFaultSet]

theorem physicallyCorrect_not_hasPhysicalFault (tr : Trace E) {p : Fin n}
    (hp : PhysicallyCorrect tr p) : ¬ HasPhysicalFault tr p := by
  rintro ⟨c, hc⟩
  exact hp c hc

theorem physicallyCorrect_of_atMost_zero (tr : Trace E)
    (hf : AtMostPhysicalFaults tr 0) (p : Fin n) :
    PhysicallyCorrect tr p := by
  intro c hc
  have hmem : p ∈ physicalFaultSet tr := (mem_physicalFaultSet tr).mpr ⟨c, hc⟩
  have hpos : 0 < (physicalFaultSet tr).card := Finset.card_pos.mpr ⟨p, hmem⟩
  unfold AtMostPhysicalFaults at hf
  omega

/-- A physically correct process that never completes a decision stays transport-alive forever. -/
theorem alive_all_of_physicallyCorrect_no_decision (tr : Trace E) {p : Fin n}
    (hp : PhysicallyCorrect tr p)
    (hnodec : ¬ ∃ k r, tr.CompletedDecision k p r) :
    ∀ j, E.alive j p := by
  intro j c _ hcrash
  rcases crash_is_graceful_or_fault tr hcrash with hg | hpf
  · rcases (gracefulStop_iff_completedDecision tr).mp hg with ⟨k, _, r, hc, _, _⟩
    exact hnodec ⟨k, r, hc⟩
  · exact hp c hpf

/-- Each process has at most one decision attempt cut and phase. -/
theorem attemptedDecision_unique_cut (tr : Trace E) {k₁ k₂ r₁ r₂ : ℕ} {p : Fin n}
    (h₁ : tr.AttemptedDecision k₁ p r₁) (h₂ : tr.AttemptedDecision k₂ p r₂) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  have hle1 : k₁ ≤ k₂ := no_tick_after_decision_attempt tr h₂ h₁.1
  have hle2 : k₂ ≤ k₁ := no_tick_after_decision_attempt tr h₁ h₂.1
  have hk : k₁ = k₂ := le_antisymm hle1 hle2
  subst hk
  have hm : Move.decide r₁ = Move.decide r₂ := h₁.2.symm.trans h₂.2
  injection hm with hr
  exact ⟨rfl, hr⟩

/-- Each process has at most one completed decision cut and phase. -/
theorem completedDecision_unique (tr : Trace E) {k₁ k₂ r₁ r₂ : ℕ} {p : Fin n}
    (h₁ : tr.CompletedDecision k₁ p r₁) (h₂ : tr.CompletedDecision k₂ p r₂) :
    k₁ = k₂ ∧ r₁ = r₂ :=
  attemptedDecision_unique_cut tr ⟨h₁.1, h₁.2.2⟩ ⟨h₂.1, h₂.2.2⟩

private lemma card_ge_of_inj_into {α : Type*} [DecidableEq α] {m : ℕ} {S : Finset α}
    (g : Fin m → α) (hinj : Function.Injective g) (hmem : ∀ i, g i ∈ S) :
    m ≤ S.card := by
  have hsub : Finset.univ.image g ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hmem i
  have hcard : (Finset.univ.image g).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  exact hcard ▸ Finset.card_le_card hsub

/-! ### Part 2: Finite-Horizon Crossing, Tick-or-Crash, and Crash Detection -/

/-- Minimal crossing cut strictly past a nonnegative threshold `B` within a finite horizon `H`,
    using only that `anchor` is alive at `H` (not permanently correct). -/
theorem minimal_cut_after_horizon (E : Execution n P) {H : ℕ} {anchor : Fin n}
    (hanchor : E.alive H anchor) {B : ℝ} (hB : 0 ≤ B) (hBH : B < E.time H) :
    ∃ j ≤ H, B < E.time j ∧ (∀ m, B < E.time m → j ≤ m) ∧ E.time j ≤ B + P.b := by
  have hex : ∃ k : ℕ, B < E.time k := ⟨H, hBH⟩
  let j := Nat.find hex
  have hj_gt : B < E.time j := Nat.find_spec hex
  have hj_min : ∀ m, B < E.time m → j ≤ m := fun m hm => Nat.find_min' hex hm
  have hjH : j ≤ H := hj_min H hBH
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hspec : B < E.time 0 := by rwa [hj0] at hj_gt
    rw [E.time_zero] at hspec
    linarith
  have hprev_le : E.time (j - 1) ≤ B :=
    le_of_not_gt (Nat.find_min hex (by omega : j - 1 < j))
  have hpred : j - 1 + 1 = j := by omega
  have halive_j : E.alive (j - 1 + 1) anchor := by
    rw [hpred]
    exact E.alive_mono hjH hanchor
  have hstep : E.time (j - 1 + 1) ≤ E.time (j - 1) + P.b :=
    E.time_step_le_b halive_j
  rw [hpred] at hstep
  exact ⟨j, hjH, hj_gt, hj_min, by linarith⟩

/-- Within a finite horizon `H` anchored by `E.alive H anchor` with `B + 2b < E.time H`,
    every process `p` either performs a tick strictly past `B` by `B + b`, or stops by `B + 2b`. -/
theorem tick_or_crash_after_horizon (E : Execution n P) {H : ℕ} {anchor : Fin n}
    (hanchor : E.alive H anchor) {B : ℝ} (hB : 0 ≤ B) (hBH : B + 2 * P.b < E.time H)
    (p : Fin n) :
    (∃ w ≤ H, B < E.time w ∧ E.event w = Event.tick p ∧ E.time w ≤ B + P.b) ∨
    (∃ c ≤ H, E.event c = Event.crash p ∧ E.time c ≤ B + 2 * P.b) := by
  have hb := hb_pos P
  rcases minimal_cut_after_horizon E hanchor hB (by linarith) with ⟨j, hjH, hj_gt, hj_min, _⟩
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hspec : B < E.time 0 := by rwa [hj0] at hj_gt
    rw [E.time_zero] at hspec
    linarith
  have hprev_le : E.time (j - 1) ≤ B := by
    by_contra hlt
    have hgt : B < E.time (j - 1) := lt_of_not_ge hlt
    have hle : j ≤ j - 1 := hj_min (j - 1) hgt
    omega
  by_cases hpalive : E.alive H p
  · have hgap : E.time (j - 1) + P.b < E.time H := by linarith
    rcases E.tick_max_gap (by omega : j - 1 ≤ H) hgap hpalive with
      ⟨w, hjw, hwH, hwtick, hwtime⟩
    have hjw_le : j ≤ w := by omega
    have hw_gt : B < E.time w := lt_of_lt_of_le hj_gt (E.time_mono hjw_le)
    exact Or.inl ⟨w, hwH, hw_gt, hwtick, by linarith⟩
  · have hcrash_ex : ∃ c ≤ H, E.event c = Event.crash p := by
      by_contra hno
      apply hpalive
      intro c hcH hceq
      exact hno ⟨c, hcH, hceq⟩
    rcases hcrash_ex with ⟨c, hcH, hcrash⟩
    by_cases hcle : E.time c ≤ B + 2 * P.b
    · exact Or.inr ⟨c, hcH, hcrash, hcle⟩
    · have hcgt : B + 2 * P.b < E.time c := lt_of_not_ge hcle
      have hc_pos : 0 < c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        have hlt0 : B + 2 * P.b < E.time 0 := by rwa [hc0] at hcgt
        rw [E.time_zero] at hlt0
        linarith
      have hpred : c - 1 + 1 = c := by omega
      have halive_c : E.alive (c - 1 + 1) anchor := by
        rw [hpred]
        exact E.alive_mono hcH hanchor
      have hstep : E.time (c - 1 + 1) ≤ E.time (c - 1) + P.b :=
        E.time_step_le_b halive_c
      rw [hpred] at hstep
      have hgap : E.time (j - 1) + P.b < E.time (c - 1) := by linarith
      have hjc : j - 1 ≤ c - 1 :=
        le_of_lt (E.lt_of_time_lt (by linarith))
      have hpalive_pred : E.alive (c - 1) p :=
        E.alive_before_crash hcrash (by omega)
      rcases E.tick_max_gap hjc hgap hpalive_pred with
        ⟨w, hjw, hwc, hwtick, hwtime⟩
      have hjw_le : j ≤ w := by omega
      have hw_gt : B < E.time w := lt_of_lt_of_le hj_gt (E.time_mono hjw_le)
      exact Or.inl ⟨w, by omega, hw_gt, hwtick, by linarith⟩

/-- Finite-horizon crash detection: if `obs ≠ p` is alive at cut `t ≤ H`, `anchor` is alive
    at `H` (without assuming permanent correctness of either `obs` or `anchor`), and
    `E.time c + rawTimeout P < E.time t` for `p`'s crash cut `c`, then `E.reported t obs p = true`. -/
theorem crash_detection_horizon (E : Execution n P) {H : ℕ} {anchor obs p : Fin n}
    (hanchor : E.alive H anchor) {c t : ℕ}
    (hobs_ne : obs ≠ p) (hcrash : E.event c = Event.crash p)
    (htH : t ≤ H) (hobs_alive : E.alive t obs)
    (htime : E.time c + rawTimeout P < E.time t) :
    E.reported t obs p = true := by
  have hb := hb_pos P
  have hb_nonneg : 0 ≤ P.b := le_of_lt hb
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hT₀ : 0 ≤ E.time c + P.d := add_nonneg (E.time_nonneg c) P.hd_nonneg
  have hmb : 0 < ((P.m : ℝ) + 1) * P.b := mul_pos (by linarith) hb
  have htime' : E.time c + P.d + ((P.m : ℝ) + 1) * P.b < E.time t := by
    unfold rawTimeout at htime
    linarith
  have hT₀_lt_t : E.time c + P.d < E.time t := by linarith
  have hT₀_lt_H : E.time c + P.d < E.time H :=
    lt_of_lt_of_le hT₀_lt_t (E.time_mono htH)
  rcases minimal_cut_after_horizon E hanchor hT₀ hT₀_lt_H with
    ⟨u₀, _, hu₀_gt, hu₀_min, hu₀_le⟩
  have hu₀_le_t : u₀ ≤ t := hu₀_min t hT₀_lt_t
  have hticks :
      ∀ j : ℕ, j + 1 ≤ P.m →
        ∃ w, u₀ < w ∧ w ≤ t ∧ E.event w = Event.tick obs ∧
          j + 1 ≤ E.age w obs p ∧ E.time w ≤ E.time u₀ + ((j + 1 : ℕ) : ℝ) * P.b := by
    intro j
    induction j with
    | zero =>
      intro h1m
      have hm_ge1 : (1 : ℝ) ≤ (P.m : ℝ) := by
        have h : ((1 : ℕ) : ℝ) ≤ (P.m : ℝ) := Nat.cast_le.mpr h1m
        simpa using h
      have h2b_le : 2 * P.b ≤ ((P.m : ℝ) + 1) * P.b :=
        mul_le_mul_of_nonneg_right (by linarith) hb_nonneg
      have hgap : E.time u₀ + P.b < E.time t := by linarith
      rcases E.tick_max_gap hu₀_le_t hgap hobs_alive with ⟨w, hu₀w, hwt, hwtick, hwtime⟩
      have hage : E.age w obs p = E.age (w - 1) obs p + 1 := E.age_at_tick hobs_ne hwtick
      refine ⟨w, hu₀w, hwt, hwtick, by omega, ?_⟩
      simpa using hwtime
    | succ j ih =>
      intro hj2
      rcases ih (by omega) with ⟨w, hu₀w, hwt, _, hwage, hwtime⟩
      have hjm_real : ((j + 2 : ℕ) : ℝ) ≤ (P.m : ℝ) := Nat.cast_le.mpr hj2
      have hmul : (((j + 2 : ℕ) : ℝ) + 1) * P.b ≤ ((P.m : ℝ) + 1) * P.b :=
        mul_le_mul_of_nonneg_right (by linarith) hb_nonneg
      have hcast_gap :
          ((j + 1 : ℕ) : ℝ) * P.b + 2 * P.b = (((j + 2 : ℕ) : ℝ) + 1) * P.b := by
        push_cast
        ring
      have hgap : E.time w + P.b < E.time t := by linarith
      rcases E.tick_max_gap hwt hgap hobs_alive with ⟨w', hww', hw't, hw'tick, hw'time⟩
      have hw_gt : E.time c + P.d < E.time w :=
        lt_of_lt_of_le hu₀_gt (E.time_mono (le_of_lt hu₀w))
      have hage_mono : E.age w obs p ≤ E.age (w' - 1) obs p :=
        E.age_mono_after_deadline hobs_ne hcrash hw_gt (by omega)
      have hage' : E.age w' obs p = E.age (w' - 1) obs p + 1 :=
        E.age_at_tick hobs_ne hw'tick
      have hcast_next :
          (((j + 1) + 1 : ℕ) : ℝ) * P.b = ((j + 1 : ℕ) : ℝ) * P.b + P.b := by
        push_cast
        ring
      refine ⟨w', lt_trans hu₀w hww', hw't, hw'tick, by omega, ?_⟩
      linarith
  have hm2 : 2 ≤ P.m := P.hm_ge_two
  rcases hticks (P.m - 1) (by omega) with ⟨w, _, hwt, hwtick, hwage, _⟩
  have hrep_w : E.reported w obs p = true :=
    (E.reported_eq_true_iff w obs p).mpr
      ⟨w, le_rfl, hobs_ne, E.tick_alive hwtick, hwtick, by omega⟩
  exact E.reported_mono hwt hrep_w

/-! ### Part 3: Quiet Phases and Early-Stopping Phase Bound (`h ≤ f + 2`) -/

/-- A positive phase `r` is quiet if some receiver `w` never has an incoming tag `r`
    on any directed slot in the execution. Works uniformly for all `n ≥ 1` (including `n = 1`). -/
def QuietPhase (tr : Trace E) (r : ℕ) : Prop :=
  0 < r ∧ ∃ w : Fin n, ∀ s (src : Fin n), tr.tag s src w ≠ some r

theorem quietPhase_of_no_tag (tr : Trace E) [Nonempty (Fin n)] {r : ℕ} (hr : 0 < r)
    (hno : ∀ s (src dst : Fin n), tr.tag s src dst ≠ some r) :
    QuietPhase tr r :=
  ⟨hr, Classical.arbitrary (Fin n), fun s src => hno s src _⟩

/-- A quiet phase `r` excludes every completed phase-`r` relay by any process:
    a peer `p ≠ w` would broadcast directly to witness `w`, and `w` itself would need
    an incoming tag `r`. -/
theorem no_completed_relay_of_quiet (tr : Trace E) {r k : ℕ} {p : Fin n}
    (hq : QuietPhase tr r)
    (htick : E.event k = Event.tick p)
    (hni : tr.interrupted k = false) :
    tr.move k p ≠ Move.relay r := by
  intro hrel
  rcases hq with ⟨_, w, hw⟩
  by_cases hpw : p = w
  · subst hpw
    rcases eq_relay_of_computedMove hrel with ⟨_, _, src, _, hheard⟩
    rcases heard_witness_order hheard with ⟨_, s, _, _, _, _, _, htag⟩
    exact hw s src htag
  · have htag : tr.tag k p w = some r := by
      rw [tag_eq_move tr k p w, hni, tagOf_completed htick (Ne.symm hpw), hrel]
      rfl
    exact hw k p htag

/-- No process ever advances past a quiet phase `r`. -/
theorem phase_le_of_quiet (tr : Trace E) {r : ℕ} (hq : QuietPhase tr r) :
    ∀ k (p : Fin n), (tr.state k p).phase ≤ r := by
  intro k
  induction k with
  | zero =>
    intro p
    rw [tr.init p]
    exact Nat.zero_le r
  | succ k ih =>
    intro p
    have hle : (tr.state k p).phase ≤ r := ih p
    by_cases hlt : (tr.state k p).phase < r
    · have hstep := (phase_step_bounds tr k p).2
      omega
    · have heq : (tr.state k p).phase = r := by omega
      rw [step_eq tr k p]
      unfold stepLocal
      by_cases hact : E.event k = Event.tick p ∧ tr.interrupted k = false
      · rw [ite_eq_left hact]
        cases hm : tr.move k p with
        | noop =>
          dsimp [Move.apply]
          exact hle
        | initAdvance =>
          rcases eq_initAdvance_of_computedMove hm with ⟨hst, _⟩
          rw [hst] at heq
          dsimp [LocalState.phase] at heq
          have hrpos := hq.1
          omega
        | decide u =>
          rcases eq_decide_of_computedMove hm with ⟨hst, _⟩
          rw [hst] at heq
          dsimp [LocalState.phase, Move.apply] at heq ⊢
          omega
        | relay u =>
          rcases eq_relay_of_computedMove hm with ⟨_, hst, _⟩
          rw [hst] at heq
          dsimp [LocalState.phase] at heq
          subst heq
          exact (no_completed_relay_of_quiet tr hq hact.1 hact.2 hm).elim
      · rw [ite_eq_right hact]
        exact hle

theorem completedDecision_phase_le_of_quiet (tr : Trace E) {h k r : ℕ} {p : Fin n}
    (hq : QuietPhase tr h) (hc : tr.CompletedDecision k p r) :
    r ≤ h := by
  have hph := phase_le_of_quiet tr hq k p
  rcases eq_decide_of_computedMove hc.2.2 with ⟨hst, _⟩
  rw [hst] at hph
  exact hph

/-- If phases `j + 1` and `j + 2` are both non-quiet under `P.SafeTimeout`, then some process
    performs an interrupted decision attempt at phase `j`. -/
private theorem interrupted_decision_attempt_of_nonquiet_pair (tr : Trace E) [Nonempty (Fin n)]
    (hsafe : P.SafeTimeout) {j : ℕ}
    (h1 : ¬ QuietPhase tr (j + 1)) (h2 : ¬ QuietPhase tr (j + 2)) :
    ∃ k, ∃ p : Fin n, tr.AttemptedDecision k p j ∧ tr.interrupted k = true := by
  let w₀ : Fin n := Classical.arbitrary (Fin n)
  have htag_ex : ∃ s src, tr.tag s src w₀ = some (j + 1) := by
    by_contra hno
    apply h1
    refine ⟨Nat.succ_pos j, w₀, ?_⟩
    intro s src htag
    exact hno ⟨s, src, htag⟩
  rcases htag_ex with ⟨s, src, htag⟩
  rcases tag_pos_originates_from_decision_attempt tr (Nat.succ_pos j) htag with
    ⟨k, _, p₀, hdec⟩
  cases hi : tr.interrupted k with
  | true =>
    exact ⟨k, p₀, hdec, hi⟩
  | false =>
    exfalso
    have hcomp : tr.CompletedDecision k p₀ j := ⟨hdec.1, hi, hdec.2⟩
    exact h2 (quietPhase_of_no_tag tr (by omega : 0 < j + 2)
      (no_tag_add_two_of_completed_decision tr hsafe hcomp))

/-- Under `P.SafeTimeout` and at most `f` physical faults, there exists a quiet phase `h`
    with `1 ≤ h ≤ f + 2`. -/
theorem exists_quietPhase_le (tr : Trace E) [Nonempty (Fin n)]
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f) :
    ∃ h, 1 ≤ h ∧ h ≤ f + 2 ∧ QuietPhase tr h := by
  by_contra hnone
  have hnotq : ∀ r, 1 ≤ r → r ≤ f + 2 → ¬ QuietPhase tr r := by
    intro r hr1 hr2 hqr
    exact hnone ⟨r, hr1, hr2, hqr⟩
  have hex : ∀ i : Fin (f + 1),
      ∃ p : Fin n, ∃ k, tr.AttemptedDecision k p i.1 ∧ tr.interrupted k = true := by
    intro i
    have h1 : ¬ QuietPhase tr (i.1 + 1) := hnotq (i.1 + 1) (by omega) (by omega)
    have h2 : ¬ QuietPhase tr (i.1 + 2) := hnotq (i.1 + 2) (by omega) (by omega)
    rcases interrupted_decision_attempt_of_nonquiet_pair tr hsafe h1 h2 with ⟨k, p, hdec, hint⟩
    exact ⟨p, k, hdec, hint⟩
  let g : Fin (f + 1) → Fin n := fun i => Classical.choose (hex i)
  have hg_spec : ∀ i : Fin (f + 1),
      ∃ k, tr.AttemptedDecision k (g i) i.1 ∧ tr.interrupted k = true :=
    fun i => Classical.choose_spec (hex i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    rcases hg_spec i with ⟨ki, hdi, _⟩
    rcases hg_spec j with ⟨kj, hdj, _⟩
    rw [hij] at hdi
    have hval := (attemptedDecision_unique_cut tr hdi hdj).2
    exact Fin.ext hval
  have hg_mem : ∀ i : Fin (f + 1), g i ∈ physicalFaultSet tr := by
    intro i
    rcases hg_spec i with ⟨k, hdec, hint⟩
    rcases interrupted_implies_physicalFault tr hdec.1 hint with ⟨c, _, hpf, _⟩
    exact (mem_physicalFaultSet tr).mpr ⟨c, hpf⟩
  have hcard : f + 1 ≤ (physicalFaultSet tr).card :=
    card_ge_of_inj_into g hg_inj hg_mem
  unfold AtMostPhysicalFaults at hf
  omega

/-- Existence of the least quiet phase `h`, satisfying `1 ≤ h ≤ f + 2` and non-quietness
    of every positive phase strictly below `h`. -/
theorem exists_least_quietPhase (tr : Trace E) [Nonempty (Fin n)]
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f) :
    ∃ h, 1 ≤ h ∧ h ≤ f + 2 ∧ QuietPhase tr h ∧
      ∀ r, 1 ≤ r → r < h → ¬ QuietPhase tr r := by
  have hex : ∃ r, QuietPhase tr r := by
    rcases exists_quietPhase_le tr hsafe hf with ⟨r, _, _, hr⟩
    exact ⟨r, hr⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, Nat.find_spec hex, ?_⟩
  · rcases exists_quietPhase_le tr hsafe hf with ⟨r, _, hrf, hr⟩
    exact le_trans (Nat.find_min' hex hr) hrf
  · intro r _ hrh
    exact Nat.find_min hex hrh

/-! ### Part 4: Phase Advances, `FinishedBy`, and Disjoint Interrupted-Sender Counting -/

/-- Process `p` completes an advance out of phase `r` at cut `k` (`initAdvance` for `r = 0`,
    `relay r` for `r > 0`), broadcasting tag `r` to all peers and moving to `.running (r + 1)`. -/
def AdvancedFrom (tr : Trace E) (k : ℕ) (p : Fin n) (r : ℕ) : Prop :=
  E.event k = Event.tick p ∧ tr.interrupted k = false ∧
    ((r = 0 ∧ tr.move k p = Move.initAdvance) ∨ (0 < r ∧ tr.move k p = Move.relay r))

theorem advancedFrom_state_succ (tr : Trace E) {k r : ℕ} {p : Fin n}
    (ha : AdvancedFrom tr k p r) :
    tr.state (k + 1) p = .running (r + 1) := by
  rcases ha with ⟨htick, hni, ⟨rfl, hm⟩ | ⟨_, hm⟩⟩
  · rw [step_eq tr k p]
    unfold stepLocal
    rw [ite_eq_left ⟨htick, hni⟩, hm]
    rfl
  · rw [step_eq tr k p]
    unfold stepLocal
    rw [ite_eq_left ⟨htick, hni⟩, hm]
    rfl

theorem advancedFrom_broadcasts_all_peers (tr : Trace E) {k r : ℕ} {p q : Fin n}
    (ha : AdvancedFrom tr k p r) (hqp : q ≠ p) :
    tr.tag k p q = some r := by
  rcases ha with ⟨htick, hni, ⟨rfl, hm⟩ | ⟨_, hm⟩⟩
  · rw [tag_eq_move tr k p q, hni, tagOf_completed htick hqp, hm]
    rfl
  · rw [tag_eq_move tr k p q, hni, tagOf_completed htick hqp, hm]
    rfl

/-- Any process whose phase exceeds `r` at cut `s` must have completed an advance out of
    phase `r` at some strictly earlier cut `k < s`. -/
theorem exists_advancedFrom_of_phase_gt (tr : Trace E) {s r : ℕ} {p : Fin n}
    (hgt : r < (tr.state s p).phase) :
    ∃ k < s, AdvancedFrom tr k p r := by
  induction s with
  | zero =>
    rw [tr.init p] at hgt
    dsimp [LocalState.phase] at hgt
    omega
  | succ s ih =>
    by_cases hprev : r < (tr.state s p).phase
    · rcases ih hprev with ⟨k, hks, ha⟩
      exact ⟨k, Nat.lt_succ_of_lt hks, ha⟩
    · have hstep := (phase_step_bounds tr s p).2
      have heq : (tr.state s p).phase = r := by omega
      have hst_eq := step_eq tr s p
      unfold stepLocal at hst_eq
      by_cases hact : E.event s = Event.tick p ∧ tr.interrupted s = false
      · rw [ite_eq_left hact] at hst_eq
        cases hm : tr.move s p with
        | noop =>
          rw [hm] at hst_eq
          dsimp [Move.apply] at hst_eq
          rw [hst_eq] at hgt
          omega
        | initAdvance =>
          rcases eq_initAdvance_of_computedMove hm with ⟨hst, _⟩
          rw [hst] at heq
          dsimp [LocalState.phase] at heq
          exact ⟨s, Nat.lt_succ_self s, hact.1, hact.2, Or.inl ⟨heq.symm, hm⟩⟩
        | decide u =>
          rcases eq_decide_of_computedMove hm with ⟨hst, _⟩
          rw [hm] at hst_eq
          dsimp [Move.apply] at hst_eq
          rw [hst] at heq
          rw [hst_eq] at hgt
          dsimp [LocalState.phase] at heq hgt
          omega
        | relay u =>
          rcases eq_relay_of_computedMove hm with ⟨hupos, hst, _⟩
          rw [hst] at heq
          dsimp [LocalState.phase] at heq
          subst heq
          exact ⟨s, Nat.lt_succ_self s, hact.1, hact.2, Or.inr ⟨hupos, hm⟩⟩
      · rw [ite_eq_right hact] at hst_eq
        rw [hst_eq] at hgt
        omega

/-- Process `p` has finished phase `r` by real time `B`: by timestamp `≤ B`, it has either
    suffered a physical fault, completed a decision, or completed an advance out of phase `r`. -/
def FinishedBy (tr : Trace E) (r : ℕ) (B : ℝ) (p : Fin n) : Prop :=
  (∃ c, tr.PhysicalFault c p ∧ E.time c ≤ B) ∨
  (∃ k r', tr.CompletedDecision k p r' ∧ E.time k ≤ B) ∨
  (∃ k, AdvancedFrom tr k p r ∧ E.time k ≤ B)

theorem finishedBy_mono (tr : Trace E) {r : ℕ} {B₁ B₂ : ℝ} {p : Fin n}
    (hle : B₁ ≤ B₂) (h : FinishedBy tr r B₁ p) : FinishedBy tr r B₂ p := by
  rcases h with ⟨c, hpf, ht⟩ | ⟨k, r', hc, ht⟩ | ⟨k, ha, ht⟩
  · exact Or.inl ⟨c, hpf, le_trans ht hle⟩
  · exact Or.inr (Or.inl ⟨k, r', hc, le_trans ht hle⟩)
  · exact Or.inr (Or.inr ⟨k, ha, le_trans ht hle⟩)

/-- Any tick of `p` strictly after a `FinishedBy r B` cutoff must occur at phase at least `r + 1`. -/
theorem phase_ge_succ_of_finishedBy_lt (tr : Trace E) {r k : ℕ} {B : ℝ} {p : Fin n}
    (hfin : FinishedBy tr r B p) (htick : E.event k = Event.tick p) (hlt : B < E.time k) :
    r + 1 ≤ (tr.state k p).phase := by
  rcases hfin with ⟨c, hpf, htc⟩ | ⟨k₀, r', hc, htk₀⟩ | ⟨s, ha, hts⟩
  · have hkc : k < c := E.tick_lt_crash htick hpf.1
    have hle : E.time k ≤ E.time c := E.time_mono (le_of_lt hkc)
    linarith
  · have hle : k ≤ k₀ := no_tick_after_completed_decision tr hc htick
    have htle : E.time k ≤ E.time k₀ := E.time_mono hle
    linarith
  · have hsk : s < k := E.lt_of_time_lt (lt_of_le_of_lt hts hlt)
    have hmono : (tr.state (s + 1) p).phase ≤ (tr.state k p).phase := phase_mono tr hsk
    rw [advancedFrom_state_succ tr ha] at hmono
    exact hmono

/-- Contrapositive: any tick of `p` at phase `≤ r` occurs at or before any `FinishedBy r B` cutoff. -/
theorem time_le_of_phase_le_of_finishedBy (tr : Trace E) {r k : ℕ} {B : ℝ} {p : Fin n}
    (hfin : FinishedBy tr r B p) (htick : E.event k = Event.tick p)
    (hph : (tr.state k p).phase ≤ r) :
    E.time k ≤ B := by
  by_contra hnot
  have hlt : B < E.time k := lt_of_not_ge hnot
  have hge := phase_ge_succ_of_finishedBy_lt tr hfin htick hlt
  omega

/-- Any tick of `p` whose move carries positive tag `r` immediately witnesses `FinishedBy r`
    at that tick's timestamp (whether interrupted, a decision, or a relay). -/
theorem finishedBy_of_sentTag_tick (tr : Trace E) {r s : ℕ} {p : Fin n}
    (hr : 1 ≤ r) (htick : E.event s = Event.tick p)
    (hsent : (tr.move s p).sentTag = some r) :
    FinishedBy tr r (E.time s) p := by
  cases hi : tr.interrupted s with
  | true =>
    rcases interrupted_implies_physicalFault tr htick hi with ⟨c, _, hpf, htime⟩
    exact Or.inl ⟨c, hpf, le_of_eq htime⟩
  | false =>
    cases hm : tr.move s p with
    | noop =>
      simp only [hm, Move.sentTag] at hsent; cases hsent
    | initAdvance =>
      simp only [hm, Move.sentTag] at hsent
      have h0 : 0 = r := Option.some.inj hsent
      omega
    | decide u =>
      exact Or.inr (Or.inl ⟨s, u, ⟨htick, hi, hm⟩, le_rfl⟩)
    | relay u =>
      simp only [hm, Move.sentTag] at hsent
      have hur : u = r := Option.some.inj hsent
      subst u
      exact Or.inr (Or.inr ⟨s, ⟨htick, hi, Or.inr ⟨by omega, hm⟩⟩, le_rfl⟩)

/-- Phase `0` base case: within a horizon `H` with `2b < E.time H`, every process finishes
    phase `0` by timestamp `2b`. -/
theorem finishedBy_zero (tr : Trace E) {H : ℕ} {anchor : Fin n}
    (hanchor : E.alive H anchor) (hH : 2 * P.b < E.time H) :
    ∀ p : Fin n, FinishedBy tr 0 (2 * P.b) p := by
  intro p
  have hb := hb_pos P
  rcases tick_or_crash_after_horizon E hanchor le_rfl (by linarith) p with
    ⟨w, _, _, hwtick, hwtime⟩ | ⟨c, _, hcrash, hctime⟩
  · cases hi : tr.interrupted w with
    | true =>
      rcases interrupted_implies_physicalFault tr hwtick hi with ⟨c, _, hpf, htime⟩
      exact Or.inl ⟨c, hpf, by linarith⟩
    | false =>
      by_cases hgt : 0 < (tr.state w p).phase
      · rcases exists_advancedFrom_of_phase_gt tr hgt with ⟨s, hsw, ha⟩
        have hst : E.time s ≤ E.time w := E.time_mono (le_of_lt hsw)
        exact Or.inr (Or.inr ⟨s, ha, by linarith⟩)
      · rcases running_of_tick tr hwtick with ⟨ph, hst⟩
        have hph0 : ph = 0 := by
          rw [hst] at hgt
          dsimp [LocalState.phase] at hgt
          omega
        subst hph0
        cases hinp : tr.input p with
        | true =>
          have hm : tr.move w p = Move.initAdvance := by
            unfold Trace.move
            rw [hst]
            exact computedMove_running_zero_true hinp
          exact Or.inr (Or.inr ⟨w, ⟨hwtick, hi, Or.inl ⟨rfl, hm⟩⟩, by linarith⟩)
        | false =>
          have hm : tr.move w p = Move.decide 0 := by
            unfold Trace.move
            rw [hst]
            exact computedMove_running_zero_false hinp
          exact Or.inr (Or.inl ⟨w, 0, ⟨hwtick, hi, hm⟩, by linarith⟩)
  · rcases crash_is_graceful_or_fault tr hcrash with hg | hpf
    · rcases (gracefulStop_iff_completedDecision tr).mp hg with ⟨k, _, r', hc, _, htime⟩
      exact Or.inr (Or.inl ⟨k, r', hc, by linarith⟩)
    · exact Or.inl ⟨c, hpf, by linarith⟩

/-- Processes that perform an interrupted tick carrying protocol tag `r`. -/
noncomputable def interruptedTagSenders (tr : Trace E) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun q =>
    ∃ s, E.event s = Event.tick q ∧ tr.interrupted s = true ∧ (tr.move s q).sentTag = some r)

/-- Cumulative count of interrupted tag senders across phases `1 .. r`. -/
noncomputable def interruptedTagCount (tr : Trace E) : ℕ → ℕ
  | 0 => 0
  | r + 1 => interruptedTagCount tr r + (interruptedTagSenders tr (r + 1)).card

/-- Cumulative union of interrupted tag senders across phases `1 .. r`. -/
noncomputable def interruptedTagUnion (tr : Trace E) : ℕ → Finset (Fin n)
  | 0 => ∅
  | r + 1 => interruptedTagUnion tr r ∪ interruptedTagSenders tr (r + 1)

theorem mem_interruptedTagSenders (tr : Trace E) {r : ℕ} {q : Fin n} :
    q ∈ interruptedTagSenders tr r ↔
      ∃ s, E.event s = Event.tick q ∧ tr.interrupted s = true ∧ (tr.move s q).sentTag = some r := by
  simp [interruptedTagSenders]

theorem interruptedTagSenders_subset_physicalFaultSet (tr : Trace E) (r : ℕ) :
    interruptedTagSenders tr r ⊆ physicalFaultSet tr := by
  intro q hq
  rcases (mem_interruptedTagSenders tr).mp hq with ⟨s, hstick, hint, _⟩
  rcases interrupted_implies_physicalFault tr hstick hint with ⟨c, _, hpf, _⟩
  exact (mem_physicalFaultSet tr).mpr ⟨c, hpf⟩

/-- A process can have at most one interrupted tick, so it belongs to at most one tag set. -/
theorem interruptedTagSenders_unique (tr : Trace E) {r₁ r₂ : ℕ} {q : Fin n}
    (h₁ : q ∈ interruptedTagSenders tr r₁) (h₂ : q ∈ interruptedTagSenders tr r₂) :
    r₁ = r₂ := by
  rcases (mem_interruptedTagSenders tr).mp h₁ with ⟨s₁, ht₁, hi₁, hs₁⟩
  rcases (mem_interruptedTagSenders tr).mp h₂ with ⟨s₂, ht₂, hi₂, hs₂⟩
  have hle1 : s₁ ≤ s₂ := no_tick_after_interrupted tr ht₂ hi₂ ht₁
  have hle2 : s₂ ≤ s₁ := no_tick_after_interrupted tr ht₁ hi₁ ht₂
  have hs : s₁ = s₂ := le_antisymm hle1 hle2
  subst hs
  rw [hs₁] at hs₂
  exact Option.some.inj hs₂

theorem mem_interruptedTagUnion (tr : Trace E) (r : ℕ) {q : Fin n} :
    q ∈ interruptedTagUnion tr r ↔
      ∃ j, 1 ≤ j ∧ j ≤ r ∧ q ∈ interruptedTagSenders tr j := by
  induction r with
  | zero =>
    simp only [interruptedTagUnion, Finset.notMem_empty, false_iff]
    rintro ⟨j, hj1, hj0, _⟩
    omega
  | succ r ih =>
    simp only [interruptedTagUnion, Finset.mem_union, ih]
    constructor
    · rintro (⟨j, hj1, hjr, hmem⟩ | hmem)
      · exact ⟨j, hj1, by omega, hmem⟩
      · exact ⟨r + 1, by omega, le_rfl, hmem⟩
    · rintro ⟨j, hj1, hjr, hmem⟩
      by_cases hjeq : j = r + 1
      · subst hjeq
        exact Or.inr hmem
      · exact Or.inl ⟨j, hj1, by omega, hmem⟩

theorem interruptedTagUnion_disjoint_succ (tr : Trace E) (r : ℕ) :
    Disjoint (interruptedTagUnion tr r) (interruptedTagSenders tr (r + 1)) := by
  rw [Finset.disjoint_left]
  intro q hqu hqs
  rcases (mem_interruptedTagUnion tr r).mp hqu with ⟨j, _, hjr, hqj⟩
  have hEq : j = r + 1 := interruptedTagSenders_unique tr hqj hqs
  omega

theorem card_interruptedTagUnion (tr : Trace E) (r : ℕ) :
    (interruptedTagUnion tr r).card = interruptedTagCount tr r := by
  induction r with
  | zero =>
    simp [interruptedTagUnion, interruptedTagCount]
  | succ r ih =>
    rw [interruptedTagUnion,
      Finset.card_union_of_disjoint (interruptedTagUnion_disjoint_succ tr r),
      ih, interruptedTagCount]

theorem interruptedTagUnion_subset_physicalFaultSet (tr : Trace E) (r : ℕ) :
    interruptedTagUnion tr r ⊆ physicalFaultSet tr := by
  intro q hq
  rcases (mem_interruptedTagUnion tr r).mp hq with ⟨j, _, _, hqj⟩
  exact interruptedTagSenders_subset_physicalFaultSet tr j hqj

theorem interruptedTagCount_le_card (tr : Trace E) (r : ℕ) :
    interruptedTagCount tr r ≤ (physicalFaultSet tr).card := by
  rw [← card_interruptedTagUnion]
  exact Finset.card_le_card (interruptedTagUnion_subset_physicalFaultSet tr r)

theorem interruptedTagCount_le (tr : Trace E) {f : ℕ} (hf : AtMostPhysicalFaults tr f) (r : ℕ) :
    interruptedTagCount tr r ≤ f :=
  le_trans (interruptedTagCount_le_card tr r) hf

/-- Phase-`r` real-time progress cutoff charging `2b` startup plus one fast step per phase
    and one fast step per interrupted tag broadcast in `1 .. r`. -/
noncomputable def phaseCutoff (tr : Trace E) (r : ℕ) : ℝ :=
  2 * P.b + ((r + interruptedTagCount tr r : ℕ) : ℝ) * fastStep P

theorem phaseCutoff_zero (tr : Trace E) : phaseCutoff tr 0 = 2 * P.b := by
  simp [phaseCutoff, interruptedTagCount]

theorem phaseCutoff_nonneg (tr : Trace E) (r : ℕ) : 0 ≤ phaseCutoff tr r := by
  unfold phaseCutoff
  have hb := le_of_lt (hb_pos P)
  have hA := fastStep_nonneg P
  have hnat : (0 : ℝ) ≤ ((r + interruptedTagCount tr r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : 0 ≤ ((r + interruptedTagCount tr r : ℕ) : ℝ) * fastStep P :=
    mul_nonneg hnat hA
  linarith

theorem phaseCutoff_succ (tr : Trace E) (r : ℕ) :
    phaseCutoff tr (r + 1) =
      phaseCutoff tr r + (((interruptedTagSenders tr (r + 1)).card : ℝ) + 1) * fastStep P := by
  unfold phaseCutoff
  rw [interruptedTagCount]
  push_cast
  ring

theorem phaseCutoff_le_succ (tr : Trace E) (r : ℕ) :
    phaseCutoff tr r ≤ phaseCutoff tr (r + 1) := by
  rw [phaseCutoff_succ]
  have hA := fastStep_nonneg P
  have hc : (0 : ℝ) ≤ ((interruptedTagSenders tr (r + 1)).card : ℝ) := Nat.cast_nonneg _
  have hmul : 0 ≤ (((interruptedTagSenders tr (r + 1)).card : ℝ) + 1) * fastStep P :=
    mul_nonneg (by linarith) hA
  linarith

/-! ### Part 5: Non-Quiet Phase Fast Progress via Shortcut Provenance Chains -/

/-- Either `p` already finished phase `r` by `T`, or some peer sent tag `r` directly to `p`
    at a cut with timestamp `≤ T`. -/
def SentToOrByP (tr : Trace E) (r : ℕ) (p : Fin n) (T : ℝ) : Prop :=
  FinishedBy tr r T p ∨ ∃ s, ∃ src : Fin n, tr.tag s src p = some r ∧ E.time s ≤ T

theorem sentToOrByP_mono (tr : Trace E) {r : ℕ} {p : Fin n} {T₁ T₂ : ℝ}
    (hle : T₁ ≤ T₂) (h : SentToOrByP tr r p T₁) : SentToOrByP tr r p T₂ := by
  rcases h with hfin | ⟨s, src, htag, ht⟩
  · exact Or.inl (finishedBy_mono tr hle hfin)
  · exact Or.inr ⟨s, src, htag, le_trans ht hle⟩

/-- Interrupted senders of tag `r` whose interrupted tick occurred strictly before cut `s`. -/
noncomputable def earlierInterrupted (tr : Trace E) (r s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun q =>
    ∃ t < s, E.event t = Event.tick q ∧ tr.interrupted t = true ∧ (tr.move t q).sentTag = some r)

theorem mem_earlierInterrupted (tr : Trace E) {r s : ℕ} {q : Fin n} :
    q ∈ earlierInterrupted tr r s ↔
      ∃ t < s, E.event t = Event.tick q ∧ tr.interrupted t = true ∧ (tr.move t q).sentTag = some r := by
  simp [earlierInterrupted]

theorem earlierInterrupted_mono (tr : Trace E) {r s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    earlierInterrupted tr r s₁ ⊆ earlierInterrupted tr r s₂ := by
  intro q hq
  rcases (mem_earlierInterrupted tr).mp hq with ⟨t, hts, ht⟩
  exact (mem_earlierInterrupted tr).mpr ⟨t, lt_of_lt_of_le hts hle, ht⟩

theorem earlierInterrupted_subset (tr : Trace E) (r s : ℕ) :
    earlierInterrupted tr r s ⊆ interruptedTagSenders tr r := by
  intro q hq
  rcases (mem_earlierInterrupted tr).mp hq with ⟨t, _, ht⟩
  exact (mem_interruptedTagSenders tr).mpr ⟨t, ht⟩

/-- Every relay tick `s` at phase `r ≥ 1` triggered by a receipt of tag `r` sent at `s'`
    occurs at timestamp at most `max B_prev (E.time s' + P.d) + P.b` (using `s` itself as
    the live horizon, with no global anchor needed). -/
theorem relay_time_le (tr : Trace E) {r s rc s' : ℕ} {B_prev : ℝ} {src q : Fin n}
    (hr : 1 ≤ r) (hB0 : 0 ≤ B_prev)
    (hprev : FinishedBy tr (r - 1) B_prev src)
    (hstick : E.event s = Event.tick src)
    (hm : tr.move s src = Move.relay r)
    (hrecv : E.event rc = Event.recv src q s')
    (hqtag : tr.tag s' q src = some r) :
    E.time s ≤ max B_prev (E.time s' + P.d) + P.b := by
  obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
  have hb := hb_pos P
  let M : ℝ := max B_prev (E.time s' + P.d)
  have hM0 : 0 ≤ M := le_trans hB0 (le_max_left _ _)
  by_contra hnot
  have hgt : M + P.b < E.time s := lt_of_not_ge hnot
  have hs_alive : E.alive s src := E.tick_alive hstick
  rcases minimal_cut_after_horizon E hs_alive hM0 (by linarith) with ⟨j, jle, hj_gt, hj_min, _⟩
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hspec : M < E.time 0 := by rwa [hj0] at hj_gt
    rw [E.time_zero] at hspec
    linarith
  have hprev_le : E.time (j - 1) ≤ M := by
    by_contra hlt
    have hle : j ≤ j - 1 := hj_min (j - 1) (lt_of_not_ge hlt)
    omega
  have hgap : E.time (j - 1) + P.b < E.time s := by linarith
  rcases E.tick_max_gap (by omega : j - 1 ≤ s) hgap hs_alive with
    ⟨w, hjw, hws_le, hwtick, hwtime⟩
  have hjw_le : j ≤ w := by omega
  have hMw : M < E.time w := lt_of_lt_of_le hj_gt (E.time_mono hjw_le)
  have hws_lt : w < s := E.lt_of_time_lt (by linarith)
  have hni : tr.interrupted w = false := not_interrupted_of_lt_tick tr hwtick hstick hws_lt
  have hBw : B_prev < E.time w := lt_of_le_of_lt (le_max_left _ _) hMw
  have hph_ge : u + 1 ≤ (tr.state w src).phase := by
    have hge := phase_ge_succ_of_finishedBy_lt tr hprev hwtick hBw
    simpa using hge
  have hst_s : tr.state s src = .running (u + 1) := (eq_relay_of_computedMove hm).2.1
  have hph_le : (tr.state w src).phase ≤ u + 1 := by
    have hmono := phase_mono tr (p := src) (le_of_lt hws_lt)
    rw [hst_s] at hmono
    exact hmono
  rcases running_of_tick tr hwtick with ⟨rw_ph, hst_w⟩
  have hrw_eq : rw_ph = u + 1 := by
    rw [hst_w] at hph_ge hph_le
    dsimp [LocalState.phase] at hph_ge hph_le
    omega
  subst hrw_eq
  rcases E.recv_valid hrecv with ⟨hsrcq, hqtick, _, hrc_time⟩
  have hrcw : rc < w :=
    E.lt_of_time_lt (lt_of_le_of_lt (le_trans hrc_time (le_max_right _ _)) hMw)
  have hheard : HeardAny E tr.tag (u + 1) w src :=
    ⟨q, hsrcq.symm, ⟨rc, le_of_lt hrcw, s', hrecv, hqtick, hqtag⟩⟩
  have hmw : tr.move w src = Move.relay (u + 1) := by
    unfold Trace.move
    rw [hst_w]
    exact computedMove_running_succ_relay hheard
  have hst_succ : tr.state (w + 1) src = .running (u + 2) := by
    rw [step_eq tr w src]
    unfold stepLocal
    rw [ite_eq_left ⟨hwtick, hni⟩, hmw]
    rfl
  have hmono2 := phase_mono tr (p := src) (show w + 1 ≤ s by omega)
  rw [hst_succ, hst_s] at hmono2
  dsimp [LocalState.phase] at hmono2
  omega

/-- Strong-induction provenance bound: every tag-`r` broadcast either shortcuts through an
    uninterrupted ancestor (or `p` itself) to `SentToOrByP`, or occurs by
    `B_prev + (earlierInterrupted tr r s).card * (P.d + P.b)`. -/
private theorem tag_provenance_aux (tr : Trace E) {r : ℕ} (hr : 1 ≤ r)
    {B_prev : ℝ} (hB0 : 0 ≤ B_prev)
    (hprev : ∀ q : Fin n, FinishedBy tr (r - 1) B_prev q)
    (p : Fin n) :
    ∀ N s, s ≤ N → ∀ src dst : Fin n, tr.tag s src dst = some r →
      SentToOrByP tr r p (B_prev + ((earlierInterrupted tr r s).card : ℝ) * (P.d + P.b)) ∨
      E.time s ≤ B_prev + ((earlierInterrupted tr r s).card : ℝ) * (P.d + P.b) := by
  have hdb_nonneg : 0 ≤ P.d + P.b := add_nonneg P.hd_nonneg (le_of_lt (hb_pos P))
  intro N
  induction N with
  | zero =>
    intro s hs src dst htag
    have hs0 : s = 0 := by omega
    subst hs0
    rcases tag_some_implies tr htag with ⟨htick, _, _⟩
    rw [E.event_zero] at htick
    cases htick
  | succ N ih =>
    intro s hs src dst htag
    rcases tag_some_implies tr htag with ⟨hstick, _, hsent⟩
    cases hm : tr.move s src with
    | noop =>
      simp only [hm, Move.sentTag] at hsent; cases hsent
    | initAdvance =>
      simp only [hm, Move.sentTag] at hsent
      have h0 : 0 = r := Option.some.inj hsent
      omega
    | decide u =>
      simp only [hm, Move.sentTag] at hsent
      have hur : u + 1 = r := Option.some.inj hsent
      rcases eq_decide_of_computedMove hm with ⟨hst, _⟩
      have hph : (tr.state s src).phase ≤ r - 1 := by
        rw [hst]
        dsimp [LocalState.phase]
        omega
      have hts : E.time s ≤ B_prev :=
        time_le_of_phase_le_of_finishedBy tr (hprev src) hstick hph
      have hmul : 0 ≤ ((earlierInterrupted tr r s).card : ℝ) * (P.d + P.b) :=
        mul_nonneg (Nat.cast_nonneg _) hdb_nonneg
      exact Or.inr (by linarith)
    | relay u =>
      simp only [hm, Move.sentTag] at hsent
      have hur : u = r := Option.some.inj hsent
      subst u
      rcases relay_requires_distinct_earlier_send tr hm with
        ⟨_, q, _, rc, s', hs'rc, hrcs, hrecv, hqtick, hqtag⟩
      have hs's : s' < s := lt_of_lt_of_le hs'rc hrcs
      have hcard_le : (earlierInterrupted tr r s').card ≤ (earlierInterrupted tr r s).card :=
        Finset.card_le_card (earlierInterrupted_mono tr (le_of_lt hs's))
      have hbound_le :
          B_prev + ((earlierInterrupted tr r s').card : ℝ) * (P.d + P.b) ≤
            B_prev + ((earlierInterrupted tr r s).card : ℝ) * (P.d + P.b) := by
        have hcast : ((earlierInterrupted tr r s').card : ℝ) ≤
            ((earlierInterrupted tr r s).card : ℝ) := Nat.cast_le.mpr hcard_le
        have hmul := mul_le_mul_of_nonneg_right hcast hdb_nonneg
        linarith
      rcases ih s' (by omega) q src hqtag with hsent_p | hs'_time
      · exact Or.inl (sentToOrByP_mono tr hbound_le hsent_p)
      · rcases tag_some_implies tr hqtag with ⟨_, _, hqsent⟩
        by_cases hqp : q = p
        · subst hqp
          have hfin : FinishedBy tr r (E.time s') q :=
            finishedBy_of_sentTag_tick tr hr hqtick hqsent
          exact Or.inl (Or.inl (finishedBy_mono tr (le_trans hs'_time hbound_le) hfin))
        · cases hi : tr.interrupted s' with
          | false =>
            have htag_qp : tr.tag s' q p = some r := by
              rw [tag_eq_move tr s' q p, hi, tagOf_completed hqtick (Ne.symm hqp), hqsent]
            exact Or.inl (Or.inr ⟨s', q, htag_qp, le_trans hs'_time hbound_le⟩)
          | true =>
            have hq_not_mem : q ∉ earlierInterrupted tr r s' := by
              intro hmem
              rcases (mem_earlierInterrupted tr).mp hmem with ⟨t, hts', httick, htint, _⟩
              have hle : s' ≤ t := no_tick_after_interrupted tr httick htint hqtick
              omega
            have hsub : insert q (earlierInterrupted tr r s') ⊆ earlierInterrupted tr r s := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact (mem_earlierInterrupted tr).mpr ⟨s', hs's, hqtick, hi, hqsent⟩
              · exact earlierInterrupted_mono tr (le_of_lt hs's) hx'
            have hcard_lt :
                (earlierInterrupted tr r s').card + 1 ≤ (earlierInterrupted tr r s).card := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_insert_eq_ite, ite_eq_right hq_not_mem] at h1
              exact h1
            have hrel_time : E.time s ≤ max B_prev (E.time s' + P.d) + P.b :=
              relay_time_le tr hr hB0 (hprev src) hstick hm hrecv hqtag
            have hmul0 : 0 ≤ ((earlierInterrupted tr r s').card : ℝ) * (P.d + P.b) :=
              mul_nonneg (Nat.cast_nonneg _) hdb_nonneg
            have hd_nonneg : 0 ≤ P.d := P.hd_nonneg
            have hmax_le :
                max B_prev (E.time s' + P.d) ≤
                  B_prev + ((earlierInterrupted tr r s').card : ℝ) * (P.d + P.b) + P.d :=
              max_le (by linarith) (by linarith)
            have hcast_lt :
                ((earlierInterrupted tr r s').card : ℝ) + 1 ≤
                  ((earlierInterrupted tr r s).card : ℝ) := by
              have h : (((earlierInterrupted tr r s').card + 1 : ℕ) : ℝ) ≤
                  ((earlierInterrupted tr r s).card : ℝ) := Nat.cast_le.mpr hcard_lt
              push_cast at h
              exact h
            have hmul_le :
                (((earlierInterrupted tr r s').card : ℝ) + 1) * (P.d + P.b) ≤
                  ((earlierInterrupted tr r s).card : ℝ) * (P.d + P.b) :=
              mul_le_mul_of_nonneg_right hcast_lt hdb_nonneg
            exact Or.inr (by linarith)

/-- In any non-quiet phase `r ≥ 1`, every target `p` satisfies `SentToOrByP` by
    `B_prev + (interruptedTagSenders tr r).card * (P.d + P.b)`. -/
theorem nonquiet_sentToOrByP (tr : Trace E) {r : ℕ} (hr : 1 ≤ r)
    (hnonq : ¬ QuietPhase tr r) {B_prev : ℝ} (hB0 : 0 ≤ B_prev)
    (hprev : ∀ q : Fin n, FinishedBy tr (r - 1) B_prev q) (p : Fin n) :
    SentToOrByP tr r p
      (B_prev + ((interruptedTagSenders tr r).card : ℝ) * (P.d + P.b)) := by
  have htag_ex : ∃ s src, tr.tag s src p = some r := by
    by_contra hno
    apply hnonq
    refine ⟨by omega, p, ?_⟩
    intro s src htag
    exact hno ⟨s, src, htag⟩
  rcases htag_ex with ⟨s, src, htag⟩
  have hdb_nonneg : 0 ≤ P.d + P.b := add_nonneg P.hd_nonneg (le_of_lt (hb_pos P))
  have hcard_le : (earlierInterrupted tr r s).card ≤ (interruptedTagSenders tr r).card :=
    Finset.card_le_card (earlierInterrupted_subset tr r s)
  have hbound_le :
      B_prev + ((earlierInterrupted tr r s).card : ℝ) * (P.d + P.b) ≤
        B_prev + ((interruptedTagSenders tr r).card : ℝ) * (P.d + P.b) := by
    have hcast : ((earlierInterrupted tr r s).card : ℝ) ≤
        ((interruptedTagSenders tr r).card : ℝ) := Nat.cast_le.mpr hcard_le
    have hmul := mul_le_mul_of_nonneg_right hcast hdb_nonneg
    linarith
  rcases tag_provenance_aux tr hr hB0 hprev p s s le_rfl src p htag with hsent | htime
  · exact sentToOrByP_mono tr hbound_le hsent
  · exact Or.inr ⟨s, src, htag, le_trans htime hbound_le⟩

/-- Once `SentToOrByP tr r p T_send` holds, process `p` finishes phase `r` within one
    additional `fastStep P = P.d + 2 * P.b` inside any anchored horizon `H` above
    `T_send + fastStep P`. -/
theorem finishedBy_of_sentToOrByP (tr : Trace E) {r H : ℕ} {anchor p : Fin n}
    {B_prev T_send : ℝ}
    (hr : 1 ≤ r) (hB0 : 0 ≤ B_prev) (hBT : B_prev ≤ T_send)
    (hprev : FinishedBy tr (r - 1) B_prev p)
    (hsent : SentToOrByP tr r p T_send)
    (hanchor : E.alive H anchor)
    (hH : T_send + fastStep P < E.time H) :
    FinishedBy tr r (T_send + fastStep P) p := by
  obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
  have hb := hb_pos P
  have hd := P.hd_nonneg
  have hA := fastStep_nonneg P
  rcases hsent with hfin | ⟨s, src, htag, hts⟩
  · exact finishedBy_mono tr (by linarith) hfin
  · rcases tag_some_implies tr htag with ⟨hstick, hpne, _⟩
    rcases E.recv_deliver hstick hpne with ⟨rc, hrecv⟩
    rcases E.recv_valid hrecv with ⟨_, _, _, hrctime⟩
    have hTd0 : 0 ≤ T_send + P.d := by linarith
    have hH' : (T_send + P.d) + 2 * P.b < E.time H := by
      unfold fastStep at hH
      linarith
    rcases tick_or_crash_after_horizon E hanchor hTd0 hH' p with
      ⟨w, _, hw_gt, hwtick, hwtime⟩ | ⟨c, _, hcrash, hctime⟩
    · cases hi : tr.interrupted w with
      | true =>
        rcases interrupted_implies_physicalFault tr hwtick hi with ⟨c, _, hpf, htime⟩
        exact Or.inl ⟨c, hpf, by unfold fastStep; linarith⟩
      | false =>
        by_cases hgt : u + 1 < (tr.state w p).phase
        · rcases exists_advancedFrom_of_phase_gt tr hgt with ⟨s₀, hs₀w, ha⟩
          have hst : E.time s₀ ≤ E.time w := E.time_mono (le_of_lt hs₀w)
          exact Or.inr (Or.inr ⟨s₀, ha, by unfold fastStep; linarith⟩)
        · have hBw : B_prev < E.time w := by linarith
          have hph_ge : u + 1 ≤ (tr.state w p).phase := by
            have hge := phase_ge_succ_of_finishedBy_lt tr hprev hwtick hBw
            simpa using hge
          rcases running_of_tick tr hwtick with ⟨ph, hst⟩
          have hph_eq : ph = u + 1 := by
            rw [hst] at hgt hph_ge
            dsimp [LocalState.phase] at hgt hph_ge
            omega
          subst hph_eq
          have hrcw : rc < w := E.lt_of_time_lt (by linarith)
          have hheard : HeardAny E tr.tag (u + 1) w p :=
            ⟨src, hpne.symm, ⟨rc, le_of_lt hrcw, s, hrecv, hstick, htag⟩⟩
          have hmw : tr.move w p = Move.relay (u + 1) := by
            unfold Trace.move
            rw [hst]
            exact computedMove_running_succ_relay hheard
          exact Or.inr (Or.inr ⟨w, ⟨hwtick, hi, Or.inr ⟨Nat.succ_pos u, hmw⟩⟩,
            by unfold fastStep; linarith⟩)
    · rcases crash_is_graceful_or_fault tr hcrash with hg | hpf
      · rcases (gracefulStop_iff_completedDecision tr).mp hg with ⟨k, _, r', hc, _, htime⟩
        exact Or.inr (Or.inl ⟨k, r', hc, by unfold fastStep; linarith⟩)
      · exact Or.inl ⟨c, hpf, by unfold fastStep; linarith⟩

/-- Inductive phase progress through every non-quiet phase `r < h`: inside an anchored
    horizon `H` with `phaseCutoff tr r < E.time H`, every process finishes phase `r` by
    `phaseCutoff tr r`. -/
theorem finishedBy_phaseCutoff (tr : Trace E) {h H : ℕ} {anchor : Fin n}
    (hnonq : ∀ j, 1 ≤ j → j < h → ¬ QuietPhase tr j)
    (hanchor : E.alive H anchor) :
    ∀ r, r < h → phaseCutoff tr r < E.time H →
      ∀ p : Fin n, FinishedBy tr r (phaseCutoff tr r) p := by
  intro r
  induction r with
  | zero =>
    intro _ hH
    rw [phaseCutoff_zero] at hH ⊢
    exact finishedBy_zero tr hanchor hH
  | succ r ih =>
    intro hrh hH p
    have hprev_lt : phaseCutoff tr r < E.time H :=
      lt_of_le_of_lt (phaseCutoff_le_succ tr r) hH
    have hprev : ∀ q : Fin n, FinishedBy tr r (phaseCutoff tr r) q :=
      ih (by omega) hprev_lt
    have hnq : ¬ QuietPhase tr (r + 1) := hnonq (r + 1) (by omega) hrh
    let k_r : ℕ := (interruptedTagSenders tr (r + 1)).card
    let T_send : ℝ := phaseCutoff tr r + (k_r : ℝ) * (P.d + P.b)
    have hsent : SentToOrByP tr (r + 1) p T_send :=
      nonquiet_sentToOrByP tr (by omega) hnq (phaseCutoff_nonneg tr r) hprev p
    have hdb_le : P.d + P.b ≤ fastStep P := by
      unfold fastStep
      linarith [hb_pos P]
    have hdb_nonneg : 0 ≤ P.d + P.b := add_nonneg P.hd_nonneg (le_of_lt (hb_pos P))
    have hBT : phaseCutoff tr r ≤ T_send := by
      have hmul : 0 ≤ (k_r : ℝ) * (P.d + P.b) := mul_nonneg (Nat.cast_nonneg _) hdb_nonneg
      dsimp [T_send]
      linarith
    have hT_le : T_send + fastStep P ≤ phaseCutoff tr (r + 1) := by
      rw [phaseCutoff_succ]
      have hmul : (k_r : ℝ) * (P.d + P.b) ≤ (k_r : ℝ) * fastStep P :=
        mul_le_mul_of_nonneg_left hdb_le (Nat.cast_nonneg _)
      dsimp [T_send, k_r]
      linarith
    have hfin :=
      finishedBy_of_sentToOrByP tr (by omega : 1 ≤ r + 1) (phaseCutoff_nonneg tr r) hBT
        (hprev p) hsent hanchor (lt_of_le_of_lt hT_le hH)
    exact finishedBy_mono tr hT_le hfin

/-! ### Part 6: Quiet-Phase Decision Deadlines and Horizon Elimination -/

/-- At an uninterrupted tick `w` of `q` in `.running (u + 1)` strictly after `B_prev + P.d`
    with `¬ HeardAny E tr.tag (u + 1) w q`, any peer `p ≠ q` that finished phase `u` by `B_prev`
    without a physical fault (either via a completed decision or an advance) has already
    delivered tag `u` to `q` by cut `w`—no heartbeat timeout is needed for graceful stops. -/
private theorem heard_pred_of_nonfault_finishedBy (tr : Trace E)
    (hsafe : P.SafeTimeout) {u w : ℕ} {B_prev : ℝ} {p q : Fin n}
    (hpq : p ≠ q)
    (hst_q : tr.state w q = .running (u + 1))
    (hnot_heard : ¬ HeardAny E tr.tag (u + 1) w q)
    (hw_gt : B_prev + P.d < E.time w)
    (hfin : (∃ k r', tr.CompletedDecision k p r' ∧ E.time k ≤ B_prev) ∨
            (∃ k, AdvancedFrom tr k p u ∧ E.time k ≤ B_prev)) :
    Heard E tr.tag u w q p := by
  rcases hfin with ⟨k, r', hc, htk⟩ | ⟨k, ha, htk⟩
  · by_cases hlt : r' + 2 < u + 1
    · exfalso
      have hph := phase_le_add_two_of_completed_decision tr hsafe hc w q
      rw [hst_q] at hph
      dsimp [LocalState.phase] at hph
      omega
    · by_cases heq2 : r' + 2 = u + 1
      · have htag : tr.tag k p q = some u := by
          have h := completedDecision_broadcasts_all_peers tr hc hpq.symm
          have hr : r' + 1 = u := by omega
          rwa [hr] at h
        rcases E.recv_deliver hc.1 hpq.symm with ⟨rc, hrecv⟩
        rcases E.recv_valid hrecv with ⟨_, _, _, hrctime⟩
        have hrcw : rc < w := E.lt_of_time_lt (by linarith)
        exact ⟨rc, le_of_lt hrcw, k, hrecv, hc.1, htag⟩
      · by_cases heq1 : r' + 1 = u + 1
        · exfalso
          have htag : tr.tag k p q = some (u + 1) := by
            have h := completedDecision_broadcasts_all_peers tr hc hpq.symm
            rwa [heq1] at h
          rcases E.recv_deliver hc.1 hpq.symm with ⟨rc, hrecv⟩
          rcases E.recv_valid hrecv with ⟨_, _, _, hrctime⟩
          have hrcw : rc < w := E.lt_of_time_lt (by linarith)
          exact hnot_heard ⟨p, hpq, ⟨rc, le_of_lt hrcw, k, hrecv, hc.1, htag⟩⟩
        · have hge : u < (tr.state k p).phase := by
            rcases eq_decide_of_computedMove hc.2.2 with ⟨hst_p, _⟩
            rw [hst_p]
            dsimp [LocalState.phase]
            omega
          rcases exists_advancedFrom_of_phase_gt tr hge with ⟨s, hsk, ha⟩
          have hts : E.time s ≤ B_prev := le_trans (E.time_mono (le_of_lt hsk)) htk
          have htag : tr.tag s p q = some u := advancedFrom_broadcasts_all_peers tr ha hpq.symm
          rcases E.recv_deliver ha.1 hpq.symm with ⟨rc, hrecv⟩
          rcases E.recv_valid hrecv with ⟨_, _, _, hrctime⟩
          have hrcw : rc < w := E.lt_of_time_lt (by linarith)
          exact ⟨rc, le_of_lt hrcw, s, hrecv, ha.1, htag⟩
  · have htag : tr.tag k p q = some u := advancedFrom_broadcasts_all_peers tr ha hpq.symm
    rcases E.recv_deliver ha.1 hpq.symm with ⟨rc, hrecv⟩
    rcases E.recv_valid hrecv with ⟨_, _, _, hrctime⟩
    have hrcw : rc < w := E.lt_of_time_lt (by linarith)
    exact ⟨rc, le_of_lt hrcw, k, hrecv, ha.1, htag⟩

/-- Quiet-phase decision bound with no physical faults at or before `B_prev` (zero timeouts):
    every process either faults or completes a decision at phase `≤ h` by `B_prev + fastStep P`. -/
theorem quietPhase_decided_or_fault_no_faults (tr : Trace E)
    (hsafe : P.SafeTimeout) {h H : ℕ} {anchor : Fin n} {B_prev : ℝ}
    (hq : QuietPhase tr h) (hB0 : 0 ≤ B_prev)
    (hprev : ∀ p : Fin n, FinishedBy tr (h - 1) B_prev p)
    (hnofault : ∀ c (p : Fin n), tr.PhysicalFault c p → ¬ (E.time c ≤ B_prev))
    (hanchor : E.alive H anchor)
    (hH : B_prev + fastStep P < E.time H) :
    ∀ q : Fin n,
      (∃ c, tr.PhysicalFault c q ∧ E.time c ≤ B_prev + fastStep P) ∨
      (∃ k r, r ≤ h ∧ tr.CompletedDecision k q r ∧ E.time k ≤ B_prev + fastStep P) := by
  have hh := hq.1
  obtain ⟨u, rfl⟩ : ∃ u, h = u + 1 := ⟨h - 1, by omega⟩
  intro q
  have hb := hb_pos P
  have hd := P.hd_nonneg
  have hH' : (B_prev + P.d) + 2 * P.b < E.time H := by
    unfold fastStep at hH
    linarith
  rcases tick_or_crash_after_horizon E hanchor (by linarith) hH' q with
    ⟨w, _, hw_gt, hwtick, hwtime⟩ | ⟨c, _, hcrash, hctime⟩
  · cases hi : tr.interrupted w with
    | true =>
      rcases interrupted_implies_physicalFault tr hwtick hi with ⟨c, _, hpf, htime⟩
      exact Or.inl ⟨c, hpf, by unfold fastStep; linarith⟩
    | false =>
      have hph_ge : u + 1 ≤ (tr.state w q).phase := by
        have hge := phase_ge_succ_of_finishedBy_lt tr (hprev q) hwtick (by linarith)
        simpa using hge
      have hph_le : (tr.state w q).phase ≤ u + 1 := phase_le_of_quiet tr hq w q
      rcases running_of_tick tr hwtick with ⟨ph, hst_q⟩
      have hph_eq : ph = u + 1 := by
        rw [hst_q] at hph_ge hph_le
        dsimp [LocalState.phase] at hph_ge hph_le
        omega
      subst hph_eq
      have hnot_heard : ¬ HeardAny E tr.tag (u + 1) w q := by
        intro hh
        have hm : tr.move w q = Move.relay (u + 1) := by
          unfold Trace.move
          rw [hst_q]
          exact computedMove_running_succ_relay hh
        exact no_completed_relay_of_quiet tr hq hwtick hi hm
      have hready : Ready E tr.tag u w q := by
        intro p hpq
        rcases hprev p with ⟨c, hpf, htc⟩ | hrest
        · exact (hnofault c p hpf htc).elim
        · exact Or.inl (heard_pred_of_nonfault_finishedBy tr hsafe hpq hst_q hnot_heard hw_gt hrest)
      have hm : tr.move w q = Move.decide (u + 1) := by
        unfold Trace.move
        rw [hst_q]
        exact computedMove_running_succ_decide hnot_heard hready
      exact Or.inr ⟨w, u + 1, le_rfl, ⟨hwtick, hi, hm⟩, by unfold fastStep; linarith⟩
  · rcases crash_is_graceful_or_fault tr hcrash with hg | hpf
    · rcases (gracefulStop_iff_completedDecision tr).mp hg with ⟨k, _, r, hc, _, htime⟩
      exact Or.inr ⟨k, r, completedDecision_phase_le_of_quiet tr hq hc, hc,
        by unfold fastStep; linarith⟩
    · exact Or.inl ⟨c, hpf, by unfold fastStep; linarith⟩

/-- Quiet-phase decision bound charging at most one heartbeat timeout from `T_f`, where every
    physical fault at or before `B_prev` occurred by `T_f`: every process either faults or
    completes a decision at phase `≤ h` by `max (B_prev + fastStep P) (T_f + timeoutStep P)`. -/
theorem quietPhase_decided_or_fault_charged (tr : Trace E)
    (hsafe : P.SafeTimeout) {h H : ℕ} {anchor : Fin n} {B_prev T_f : ℝ}
    (hq : QuietPhase tr h) (hB0 : 0 ≤ B_prev)
    (hprev : ∀ p : Fin n, FinishedBy tr (h - 1) B_prev p)
    (hfaults : ∀ c (p : Fin n), tr.PhysicalFault c p → E.time c ≤ B_prev → E.time c ≤ T_f)
    (hanchor : E.alive H anchor)
    (hH : max (B_prev + fastStep P) (T_f + timeoutStep P) < E.time H) :
    ∀ q : Fin n,
      (∃ c, tr.PhysicalFault c q ∧
        E.time c ≤ max (B_prev + fastStep P) (T_f + timeoutStep P)) ∨
      (∃ k r, r ≤ h ∧ tr.CompletedDecision k q r ∧
        E.time k ≤ max (B_prev + fastStep P) (T_f + timeoutStep P)) := by
  have hh := hq.1
  obtain ⟨u, rfl⟩ : ∃ u, h = u + 1 := ⟨h - 1, by omega⟩
  intro q
  have hb := hb_pos P
  have hd := P.hd_nonneg
  let M : ℝ := max (B_prev + P.d) (T_f + rawTimeout P)
  have hM0 : 0 ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hM2b : M + 2 * P.b ≤ max (B_prev + fastStep P) (T_f + timeoutStep P) := by
    have h1 : (B_prev + P.d) + 2 * P.b = B_prev + fastStep P := by
      unfold fastStep; ring
    have h2 : (T_f + rawTimeout P) + 2 * P.b = T_f + timeoutStep P := by
      rw [add_assoc, rawTimeout_add_two_b]
    have hM_le : M ≤ max (B_prev + fastStep P) (T_f + timeoutStep P) - 2 * P.b := by
      apply max_le
      · linarith [le_max_left (B_prev + fastStep P) (T_f + timeoutStep P)]
      · linarith [le_max_right (B_prev + fastStep P) (T_f + timeoutStep P)]
    linarith
  rcases tick_or_crash_after_horizon E hanchor hM0 (lt_of_le_of_lt hM2b hH) q with
    ⟨w, hwH, hw_gt, hwtick, hwtime⟩ | ⟨c, _, hcrash, hctime⟩
  · cases hi : tr.interrupted w with
    | true =>
      rcases interrupted_implies_physicalFault tr hwtick hi with ⟨c, _, hpf, htime⟩
      exact Or.inl ⟨c, hpf, by linarith⟩
    | false =>
      have hw_gt_Bd : B_prev + P.d < E.time w :=
        lt_of_le_of_lt (le_max_left _ _) hw_gt
      have hw_gt_Tf : T_f + rawTimeout P < E.time w :=
        lt_of_le_of_lt (le_max_right _ _) hw_gt
      have hph_ge : u + 1 ≤ (tr.state w q).phase := by
        have hge := phase_ge_succ_of_finishedBy_lt tr (hprev q) hwtick (by linarith)
        simpa using hge
      have hph_le : (tr.state w q).phase ≤ u + 1 := phase_le_of_quiet tr hq w q
      rcases running_of_tick tr hwtick with ⟨ph, hst_q⟩
      have hph_eq : ph = u + 1 := by
        rw [hst_q] at hph_ge hph_le
        dsimp [LocalState.phase] at hph_ge hph_le
        omega
      subst hph_eq
      have hnot_heard : ¬ HeardAny E tr.tag (u + 1) w q := by
        intro hh
        have hm : tr.move w q = Move.relay (u + 1) := by
          unfold Trace.move
          rw [hst_q]
          exact computedMove_running_succ_relay hh
        exact no_completed_relay_of_quiet tr hq hwtick hi hm
      have hready : Ready E tr.tag u w q := by
        intro p hpq
        rcases hprev p with ⟨c, hpf, htc⟩ | hrest
        · have hctf : E.time c ≤ T_f := hfaults c p hpf htc
          have hrep : E.reported w q p = true :=
            crash_detection_horizon E hanchor hpq.symm hpf.1 hwH (E.tick_alive hwtick)
              (by linarith)
          exact Or.inr hrep
        · exact Or.inl
            (heard_pred_of_nonfault_finishedBy tr hsafe hpq hst_q hnot_heard hw_gt_Bd hrest)
      have hm : tr.move w q = Move.decide (u + 1) := by
        unfold Trace.move
        rw [hst_q]
        exact computedMove_running_succ_decide hnot_heard hready
      exact Or.inr ⟨w, u + 1, le_rfl, ⟨hwtick, hi, hm⟩, by linarith⟩
  · rcases crash_is_graceful_or_fault tr hcrash with hg | hpf
    · rcases (gracefulStop_iff_completedDecision tr).mp hg with ⟨k, _, r, hc, _, htime⟩
      exact Or.inr ⟨k, r, completedDecision_phase_le_of_quiet tr hq hc, hc, by linarith⟩
    · exact Or.inl ⟨c, hpf, by linarith⟩

/-- Eliminates the finite horizon `H` and live anchor: any deadline `B` that holds for all
    anchored horizons with `B < E.time H` holds unconditionally for every physically correct
    process `p` (even if `p` quiesces immediately after deciding). -/
theorem decided_from_horizon (tr : Trace E) {h : ℕ} {B : ℝ}
    (hq : QuietPhase tr h)
    (hhor : ∀ (H : ℕ) (anchor : Fin n), E.alive H anchor → B < E.time H →
      ∀ q : Fin n,
        (∃ c, tr.PhysicalFault c q ∧ E.time c ≤ B) ∨
        (∃ k r, r ≤ h ∧ tr.CompletedDecision k q r ∧ E.time k ≤ B))
    {p : Fin n} (hp : PhysicallyCorrect tr p) :
    ∃ k r, r ≤ h ∧ tr.CompletedDecision k p r ∧ E.time k ≤ B := by
  by_cases hdec : ∃ k₀ r₀, tr.CompletedDecision k₀ p r₀
  · rcases hdec with ⟨k₀, r₀, hc₀⟩
    by_cases hle : E.time k₀ ≤ B
    · exact ⟨k₀, r₀, completedDecision_phase_le_of_quiet tr hq hc₀, hc₀, hle⟩
    · have hlt : B < E.time k₀ := lt_of_not_ge hle
      rcases hhor k₀ p (E.tick_alive hc₀.1) hlt p with ⟨c, hpf, _⟩ | hres
      · exact (hp c hpf).elim
      · exact hres
  · have halive : ∀ j, E.alive j p :=
      alive_all_of_physicallyCorrect_no_decision tr hp hdec
    rcases E.time_divergent B with ⟨H, hBH⟩
    rcases hhor H p (halive H) hBH p with ⟨c, hpf, _⟩ | hres
    · exact (hp c hpf).elim
    · exact hres

/-! ### Part 7: General Single-Timeout Bound, Failure-Free Bound, and Sharp ADLS Bound -/

/-- General single-timeout termination and deadline theorem (all `f : ℕ`) exposed at the
    least quiet phase `h ≤ f + 2`. -/
theorem termination_at_least_quietPhase_general (tr : Trace E)
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f)
    {p : Fin n} (hp : PhysicallyCorrect tr p) :
    ∃ h, 1 ≤ h ∧ h ≤ f + 2 ∧ QuietPhase tr h ∧
      ∃ k r, r ≤ h ∧ tr.CompletedDecision k p r ∧ E.time k ≤ generalDeadline P f := by
  have : Nonempty (Fin n) := ⟨p⟩
  rcases exists_least_quietPhase tr hsafe hf with ⟨h, hh1, hhf, hq, hnonq⟩
  refine ⟨h, hh1, hhf, hq, ?_⟩
  apply decided_from_horizon tr hq _ hp
  intro H anchor hanchor hH q
  have hK : interruptedTagCount tr (h - 1) ≤ f := interruptedTagCount_le tr hf (h - 1)
  have hidx : (h - 1) + interruptedTagCount tr (h - 1) ≤ 2 * f + 1 := by omega
  have hA := fastStep_nonneg P
  have hT := timeoutStep_pos P
  have hAT := fastStep_le_timeoutStep P
  have hB_le : phaseCutoff tr (h - 1) ≤ 2 * P.b + ((2 * f + 1 : ℕ) : ℝ) * fastStep P := by
    unfold phaseCutoff
    have hcast : (((h - 1) + interruptedTagCount tr (h - 1) : ℕ) : ℝ) ≤
        ((2 * f + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hidx
    have hmul := mul_le_mul_of_nonneg_right hcast hA
    linarith
  have hBT_le :
      max (phaseCutoff tr (h - 1) + fastStep P) (phaseCutoff tr (h - 1) + timeoutStep P) ≤
        generalDeadline P f := by
    unfold generalDeadline
    apply max_le <;> linarith
  have hprev : ∀ u : Fin n, FinishedBy tr (h - 1) (phaseCutoff tr (h - 1)) u :=
    finishedBy_phaseCutoff tr hnonq hanchor (h - 1) (by omega)
      (by unfold generalDeadline at hH; linarith)
  rcases quietPhase_decided_or_fault_charged tr hsafe hq (phaseCutoff_nonneg tr (h - 1))
      hprev (fun _ _ _ hle => hle) hanchor (lt_of_le_of_lt hBT_le hH) q with
    ⟨c, hpf, ht⟩ | ⟨k, r, hr, hc, ht⟩
  · exact Or.inl ⟨c, hpf, le_trans ht hBT_le⟩
  · exact Or.inr ⟨k, r, hr, hc, le_trans ht hBT_le⟩

/-- General single-timeout termination and deadline theorem (all `f : ℕ`): every physically
    correct process completes a decision at phase `≤ f + 2` by `generalDeadline P f`. -/
theorem general_termination_and_deadline (tr : Trace E)
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f)
    {p : Fin n} (hp : PhysicallyCorrect tr p) :
    ∃ k r, r ≤ f + 2 ∧ tr.CompletedDecision k p r ∧ E.time k ≤ generalDeadline P f := by
  rcases termination_at_least_quietPhase_general tr hsafe hf hp with
    ⟨h, _, hhf, _, k, r, hrh, hc, ht⟩
  exact ⟨k, r, le_trans hrh hhf, hc, ht⟩

/-- Failure-free fast termination (`f = 0`): with no physical faults, every process completes
    a decision in phase at most `2` within `2b + 2 * (d + 2b) = 2d + 6b` (zero timeouts). -/
theorem termination_and_deadline_zero_faults (tr : Trace E)
    (hsafe : P.SafeTimeout) (hf : AtMostPhysicalFaults tr 0) (p : Fin n) :
    ∃ k r, r ≤ 2 ∧ tr.CompletedDecision k p r ∧ E.time k ≤ 2 * P.b + 2 * fastStep P := by
  have : Nonempty (Fin n) := ⟨p⟩
  have hp : PhysicallyCorrect tr p := physicallyCorrect_of_atMost_zero tr hf p
  rcases exists_least_quietPhase tr hsafe hf with ⟨h, hh1, hhf, hq, hnonq⟩
  have hdec := decided_from_horizon tr hq (B := 2 * P.b + 2 * fastStep P) (fun H anchor hanchor hH q => by
    have hK : interruptedTagCount tr (h - 1) ≤ 0 := interruptedTagCount_le tr hf (h - 1)
    have hidx : (h - 1) + interruptedTagCount tr (h - 1) ≤ 1 := by omega
    have hA := fastStep_pos P
    have hB_le : phaseCutoff tr (h - 1) ≤ 2 * P.b + fastStep P := by
      unfold phaseCutoff
      have hcast : (((h - 1) + interruptedTagCount tr (h - 1) : ℕ) : ℝ) ≤ (1 : ℝ) := by
        have h1 : (((h - 1) + interruptedTagCount tr (h - 1) : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hidx
        simpa using h1
      have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hA)
      linarith
    have hprev := finishedBy_phaseCutoff tr hnonq hanchor (h - 1) (by omega) (by linarith)
    have hnofault : ∀ c (u : Fin n), tr.PhysicalFault c u → ¬ (E.time c ≤ phaseCutoff tr (h - 1)) :=
      fun c u hpf _ => physicallyCorrect_of_atMost_zero tr hf u c hpf
    rcases quietPhase_decided_or_fault_no_faults tr hsafe hq (phaseCutoff_nonneg tr (h - 1))
        hprev hnofault hanchor (by linarith) q with
      ⟨c, hpf, ht⟩ | ⟨k, r, hr, hc, ht⟩
    · exact Or.inl ⟨c, hpf, by linarith⟩
    · exact Or.inr ⟨k, r, hr, hc, by linarith⟩) hp
  rcases hdec with ⟨k, r, hrh, hc, ht⟩
  exact ⟨k, r, le_trans hrh hhf, hc, ht⟩

/-! #### Auxiliary Lemmas for the Sharp Late-Failure Case (`f > 0`) -/

/-- Any process whose physical fault occurs strictly after `phaseCutoff tr r` (once phase `r`
    has finished for all processes) cannot lie in `interruptedTagUnion tr r`. -/
private theorem late_fault_not_mem_interruptedTagUnion (tr : Trace E) {r c : ℕ} {p : Fin n}
    (hfin : ∀ q : Fin n, FinishedBy tr r (phaseCutoff tr r) q)
    (hpf : tr.PhysicalFault c p)
    (hgt : phaseCutoff tr r < E.time c) :
    p ∉ interruptedTagUnion tr r := by
  intro hmem
  rcases (mem_interruptedTagUnion tr r).mp hmem with ⟨j, hj1, hjr, hqj⟩
  rcases (mem_interruptedTagSenders tr).mp hqj with ⟨s, hstick, hint, hsent⟩
  have hph : (tr.state s p).phase ≤ r := by
    cases hm : tr.move s p with
    | noop =>
      simp only [hm, Move.sentTag] at hsent; cases hsent
    | initAdvance =>
      simp only [hm, Move.sentTag] at hsent
      have h0 : 0 = j := Option.some.inj hsent
      omega
    | decide u =>
      simp only [hm, Move.sentTag] at hsent
      have huj : u + 1 = j := Option.some.inj hsent
      rcases eq_decide_of_computedMove hm with ⟨hst, _⟩
      rw [hst]
      dsimp [LocalState.phase]
      omega
    | relay u =>
      simp only [hm, Move.sentTag] at hsent
      have huj : u = j := Option.some.inj hsent
      rcases eq_relay_of_computedMove hm with ⟨_, hst, _⟩
      rw [hst]
      dsimp [LocalState.phase]
      omega
  have hts : E.time s ≤ phaseCutoff tr r :=
    time_le_of_phase_le_of_finishedBy tr (hfin p) hstick hph
  rcases interrupted_implies_physicalFault tr hstick hint with ⟨c', _, hpf', htc'⟩
  have hceq : c' = c := E.crash_unique hpf'.1 hpf.1
  subst hceq
  linarith

/-- In the late-failure case (`f ≥ 1`, `f + 1 ≤ h`, and some physical fault occurs strictly
    after `phaseCutoff tr (f - 1)`), the origin decision attempt of tag `f` at phase `f - 1`
    must be a completed decision (otherwise all `f` physical faults would already be exhausted
    at or before `phaseCutoff tr (f - 1)`), forcing `QuietPhase tr (f + 1)` and `h = f + 1`. -/
private theorem late_fault_forces_completed_origin_and_quiet_succ (tr : Trace E)
    (hsafe : P.SafeTimeout) {f h cstar : ℕ} {pstar : Fin n}
    (hf_pos : 0 < f) (hf : AtMostPhysicalFaults tr f)
    (hh_ge : f + 1 ≤ h)
    (hnonq : ∀ r, 1 ≤ r → r < h → ¬ QuietPhase tr r)
    (hfin : ∀ q : Fin n, FinishedBy tr (f - 1) (phaseCutoff tr (f - 1)) q)
    (hpf_star : tr.PhysicalFault cstar pstar)
    (hgt_star : phaseCutoff tr (f - 1) < E.time cstar) :
    QuietPhase tr (f + 1) ∧
      ∃ k_f, ∃ q_f : Fin n, tr.CompletedDecision k_f q_f (f - 1) ∧
        E.time k_f ≤ phaseCutoff tr (f - 1) := by
  have : Nonempty (Fin n) := ⟨pstar⟩
  have hnq_f : ¬ QuietPhase tr f := hnonq f (by omega) (by omega)
  have htag_ex : ∃ s src, tr.tag s src pstar = some f := by
    by_contra hno
    apply hnq_f
    refine ⟨hf_pos, pstar, ?_⟩
    intro s src htag
    exact hno ⟨s, src, htag⟩
  rcases htag_ex with ⟨s, src, htag⟩
  rcases tag_pos_originates_from_decision_attempt tr hf_pos htag with
    ⟨k_f, _, q_f, hdec_f⟩
  have hni_f : tr.interrupted k_f = false := by
    cases hi : tr.interrupted k_f with
    | false => rfl
    | true =>
      exfalso
      have hex : ∀ i : Fin f,
          ∃ q : Fin n, ∃ k, tr.AttemptedDecision k q i.1 ∧ tr.interrupted k = true := by
        intro i
        by_cases hlast : i.1 = f - 1
        · exact ⟨q_f, k_f, hlast ▸ hdec_f, hi⟩
        · have h1 : ¬ QuietPhase tr (i.1 + 1) := hnonq (i.1 + 1) (by omega) (by omega)
          have h2 : ¬ QuietPhase tr (i.1 + 2) := hnonq (i.1 + 2) (by omega) (by omega)
          rcases interrupted_decision_attempt_of_nonquiet_pair tr hsafe h1 h2 with
            ⟨k, q, hdec, hint⟩
          exact ⟨q, k, hdec, hint⟩
      let g : Fin f → Fin n := fun i => Classical.choose (hex i)
      have hg_spec : ∀ i : Fin f,
          ∃ k, tr.AttemptedDecision k (g i) i.1 ∧ tr.interrupted k = true :=
        fun i => Classical.choose_spec (hex i)
      have hg_inj : Function.Injective g := by
        intro i j hij
        rcases hg_spec i with ⟨ki, hdi, _⟩
        rcases hg_spec j with ⟨kj, hdj, _⟩
        rw [hij] at hdi
        exact Fin.ext (attemptedDecision_unique_cut tr hdi hdj).2
      have hg_mem : ∀ i : Fin f, g i ∈ (physicalFaultSet tr).erase pstar := by
        intro i
        rcases hg_spec i with ⟨k, hdec, hint⟩
        rcases eq_decide_of_computedMove hdec.2 with ⟨hst, _⟩
        have hph : (tr.state k (g i)).phase ≤ f - 1 := by
          rw [hst]
          dsimp [LocalState.phase]
          omega
        have htk : E.time k ≤ phaseCutoff tr (f - 1) :=
          time_le_of_phase_le_of_finishedBy tr (hfin (g i)) hdec.1 hph
        rcases interrupted_implies_physicalFault tr hdec.1 hint with ⟨c, _, hpf, htc⟩
        have hne : g i ≠ pstar := by
          intro hEq
          subst hEq
          have hceq : c = cstar := E.crash_unique hpf.1 hpf_star.1
          subst hceq
          linarith
        exact Finset.mem_erase.mpr ⟨hne, (mem_physicalFaultSet tr).mpr ⟨c, hpf⟩⟩
      have hcard : f ≤ ((physicalFaultSet tr).erase pstar).card :=
        card_ge_of_inj_into g hg_inj hg_mem
      have hpstar_mem : pstar ∈ physicalFaultSet tr :=
        (mem_physicalFaultSet tr).mpr ⟨cstar, hpf_star⟩
      rw [Finset.card_erase_of_mem hpstar_mem] at hcard
      have hpos : 0 < (physicalFaultSet tr).card := Finset.card_pos.mpr ⟨pstar, hpstar_mem⟩
      unfold AtMostPhysicalFaults at hf
      omega
  have hcomp_f : tr.CompletedDecision k_f q_f (f - 1) := ⟨hdec_f.1, hni_f, hdec_f.2⟩
  have hqf1 : QuietPhase tr (f + 1) := by
    have hno := no_tag_add_two_of_completed_decision tr hsafe hcomp_f
    have hfeq : (f - 1) + 2 = f + 1 := by omega
    rw [hfeq] at hno
    exact quietPhase_of_no_tag tr (by omega) hno
  have htk_f : E.time k_f ≤ phaseCutoff tr (f - 1) := by
    rcases eq_decide_of_computedMove hcomp_f.2.2 with ⟨hst, _⟩
    exact time_le_of_phase_le_of_finishedBy tr (hfin q_f) hcomp_f.1
      (by rw [hst]; dsimp [LocalState.phase]; exact le_rfl)
  exact ⟨hqf1, k_f, q_f, hcomp_f, htk_f⟩

/-- Sharp ADLS/Lynch termination and real-time deadline for `f > 0`:
    every physically correct process completes a decision at phase `≤ f + 2` by
    `2b + max ((2f + 2) * (d + 2b), (2f - 1) * (d + 2b) + (d + (m + 3)b))`. -/
theorem sharp_termination_and_deadline_pos (tr : Trace E)
    (hsafe : P.SafeTimeout) {f : ℕ} (hf_pos : 0 < f) (hf : AtMostPhysicalFaults tr f)
    {p : Fin n} (hp : PhysicallyCorrect tr p) :
    ∃ k r, r ≤ f + 2 ∧ tr.CompletedDecision k p r ∧
      E.time k ≤
        2 * P.b +
          max (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
            (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P) := by
  have : Nonempty (Fin n) := ⟨p⟩
  let S : ℝ :=
    2 * P.b +
      max (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
        (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
  rcases exists_least_quietPhase tr hsafe hf with ⟨h, hh1, hhf, hq, hnonq⟩
  have hA := fastStep_nonneg P
  have hA_pos := fastStep_pos P
  have hT_pos := timeoutStep_pos P
  have hAT := fastStep_le_timeoutStep P
  have hdec := decided_from_horizon tr hq (B := S) (fun H anchor hanchor hH q => by
    by_cases hhf_le : h ≤ f
    · -- Case 1: early quiet phase `h ≤ f`
      have hK := interruptedTagCount_le tr hf (h - 1)
      have hidx : (h - 1) + interruptedTagCount tr (h - 1) ≤ 2 * f - 1 := by omega
      have hB_le : phaseCutoff tr (h - 1) ≤ 2 * P.b + ((2 * f - 1 : ℕ) : ℝ) * fastStep P := by
        unfold phaseCutoff
        have hcast : (((h - 1) + interruptedTagCount tr (h - 1) : ℕ) : ℝ) ≤
            ((2 * f - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hidx
        linarith [mul_le_mul_of_nonneg_right hcast hA]
      have hM_le :
          max (phaseCutoff tr (h - 1) + fastStep P)
            (phaseCutoff tr (h - 1) + timeoutStep P) ≤ S := by
        dsimp [S]
        have hrm := le_max_right (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
          (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
        apply max_le <;> linarith
      have hprev := finishedBy_phaseCutoff tr hnonq hanchor (h - 1) (by omega)
        (by
          have hrm := le_max_right (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
            (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
          dsimp [S] at hH
          linarith)
      rcases quietPhase_decided_or_fault_charged tr hsafe hq (phaseCutoff_nonneg tr (h - 1))
          hprev (fun _ _ _ hle => hle) hanchor (lt_of_le_of_lt hM_le hH) q with
        ⟨c, hpf, ht⟩ | ⟨k, r, hr, hc, ht⟩
      · exact Or.inl ⟨c, hpf, le_trans ht hM_le⟩
      · exact Or.inr ⟨k, r, hr, hc, le_trans ht hM_le⟩
    · -- Late quiet phase `f + 1 ≤ h`
      have hh_ge : f + 1 ≤ h := by omega
      have hK_fm1 := interruptedTagCount_le tr hf (f - 1)
      have hidx_fm1 : (f - 1) + interruptedTagCount tr (f - 1) ≤ 2 * f - 1 := by omega
      have hB_fm1_le :
          phaseCutoff tr (f - 1) ≤ 2 * P.b + ((2 * f - 1 : ℕ) : ℝ) * fastStep P := by
        unfold phaseCutoff
        have hcast : (((f - 1) + interruptedTagCount tr (f - 1) : ℕ) : ℝ) ≤
            ((2 * f - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hidx_fm1
        linarith [mul_le_mul_of_nonneg_right hcast hA]
      have hB_fm1_lt_H : phaseCutoff tr (f - 1) < E.time H := by
        have hrm := le_max_right (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
          (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
        dsimp [S] at hH
        linarith
      by_cases hlate : ∃ cstar pstar,
          tr.PhysicalFault cstar pstar ∧ phaseCutoff tr (f - 1) < E.time cstar
      · -- Case 3: late physical fault after `phaseCutoff tr (f - 1)`
        rcases hlate with ⟨cstar, pstar, hpf_star, hgt_star⟩
        have hfin_fm1 : ∀ u : Fin n, FinishedBy tr (f - 1) (phaseCutoff tr (f - 1)) u :=
          finishedBy_phaseCutoff tr hnonq hanchor (f - 1) (by omega) hB_fm1_lt_H
        have hpstar_not_mem : pstar ∉ interruptedTagUnion tr (f - 1) :=
          late_fault_not_mem_interruptedTagUnion tr hfin_fm1 hpf_star hgt_star
        have hpstar_mem : pstar ∈ physicalFaultSet tr :=
          (mem_physicalFaultSet tr).mpr ⟨cstar, hpf_star⟩
        have hsub : interruptedTagUnion tr (f - 1) ⊆ (physicalFaultSet tr).erase pstar := by
          intro x hx
          refine Finset.mem_erase.mpr ⟨?_, interruptedTagUnion_subset_physicalFaultSet tr (f - 1) hx⟩
          intro hEq
          subst hEq
          exact hpstar_not_mem hx
        have hK_tight : interruptedTagCount tr (f - 1) ≤ f - 1 := by
          rw [← card_interruptedTagUnion]
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hpstar_mem] at h1
          unfold AtMostPhysicalFaults at hf
          omega
        rcases late_fault_forces_completed_origin_and_quiet_succ tr hsafe hf_pos hf hh_ge hnonq
            hfin_fm1 hpf_star hgt_star with ⟨hqf1, k_f, q_f, hcomp_f, htk_f⟩
        have hh_eq : h = f + 1 := by
          by_contra hne
          exact hnonq (f + 1) (by omega) (by omega) hqf1
        have hidx_tight : (f - 1) + interruptedTagCount tr (f - 1) + 1 ≤ 2 * f - 1 := by omega
        have hB_next_le :
            phaseCutoff tr (f - 1) + fastStep P ≤
              2 * P.b + ((2 * f - 1 : ℕ) : ℝ) * fastStep P := by
          unfold phaseCutoff
          have hcast : (((f - 1) + interruptedTagCount tr (f - 1) + 1 : ℕ) : ℝ) ≤
              ((2 * f - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hidx_tight
          push_cast at hcast
          have hmul := mul_le_mul_of_nonneg_right hcast hA
          push_cast
          linarith
        have hB_next_lt_H : phaseCutoff tr (f - 1) + fastStep P < E.time H := by
          have hrm := le_max_right (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
            (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
          dsimp [S] at hH
          linarith
        have hfin_f : ∀ u : Fin n, FinishedBy tr f (phaseCutoff tr (f - 1) + fastStep P) u := by
          intro u
          have hsent_u : SentToOrByP tr f u (phaseCutoff tr (f - 1)) := by
            by_cases huq : u = q_f
            · subst huq
              exact Or.inl (Or.inr (Or.inl ⟨k_f, f - 1, hcomp_f, htk_f⟩))
            · have htag_f : tr.tag k_f q_f u = some f := by
                have h := completedDecision_broadcasts_all_peers tr hcomp_f huq
                have hfeq : (f - 1) + 1 = f := by omega
                rwa [hfeq] at h
              exact Or.inr ⟨k_f, q_f, htag_f, htk_f⟩
          exact finishedBy_of_sentToOrByP tr hf_pos (phaseCutoff_nonneg tr (f - 1)) le_rfl
            (hfin_fm1 u) hsent_u hanchor hB_next_lt_H
        have hM_le :
            max ((phaseCutoff tr (f - 1) + fastStep P) + fastStep P)
              ((phaseCutoff tr (f - 1) + fastStep P) + timeoutStep P) ≤ S := by
          dsimp [S]
          have hrm := le_max_right (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
            (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
          apply max_le <;> linarith
        have hfin_hm1 : ∀ u : Fin n,
            FinishedBy tr (h - 1) (phaseCutoff tr (f - 1) + fastStep P) u := by
          have hsub_eq : h - 1 = f := by omega
          rwa [hsub_eq]
        rcases quietPhase_decided_or_fault_charged tr hsafe hq
            (add_nonneg (phaseCutoff_nonneg tr (f - 1)) hA)
            hfin_hm1 (fun _ _ _ hle => hle) hanchor (lt_of_le_of_lt hM_le hH) q with
          ⟨c, hpf, ht⟩ | ⟨k, r, hr, hc, ht⟩
        · exact Or.inl ⟨c, hpf, le_trans ht hM_le⟩
        · exact Or.inr ⟨k, r, hr, hc, le_trans ht hM_le⟩
      · -- Case 2: all physical faults occur at or before `phaseCutoff tr (f - 1)`
        have hK_hm1 := interruptedTagCount_le tr hf (h - 1)
        have hidx_hm1 : (h - 1) + interruptedTagCount tr (h - 1) + 1 ≤ 2 * f + 2 := by omega
        have hB_hm1_A_le :
            phaseCutoff tr (h - 1) + fastStep P ≤
              2 * P.b + ((2 * f + 2 : ℕ) : ℝ) * fastStep P := by
          unfold phaseCutoff
          have hcast : (((h - 1) + interruptedTagCount tr (h - 1) + 1 : ℕ) : ℝ) ≤
              ((2 * f + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hidx_hm1
          push_cast at hcast
          have hmul := mul_le_mul_of_nonneg_right hcast hA
          push_cast
          linarith
        have hM_le :
            max (phaseCutoff tr (h - 1) + fastStep P)
              (phaseCutoff tr (f - 1) + timeoutStep P) ≤ S := by
          dsimp [S]
          have hlm := le_max_left (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
            (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
          have hrm := le_max_right (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
            (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
          apply max_le <;> linarith
        have hB_hm1_lt_H : phaseCutoff tr (h - 1) < E.time H := by
          have hlm := le_max_left (((2 * f + 2 : ℕ) : ℝ) * fastStep P)
            (((2 * f - 1 : ℕ) : ℝ) * fastStep P + timeoutStep P)
          dsimp [S] at hH
          linarith
        have hprev := finishedBy_phaseCutoff tr hnonq hanchor (h - 1) (by omega) hB_hm1_lt_H
        have hfaults_early :
            ∀ c (u : Fin n), tr.PhysicalFault c u →
              E.time c ≤ phaseCutoff tr (h - 1) → E.time c ≤ phaseCutoff tr (f - 1) := by
          intro c u hpf _
          by_contra hnot
          exact hlate ⟨c, u, hpf, lt_of_not_ge hnot⟩
        rcases quietPhase_decided_or_fault_charged tr hsafe hq (phaseCutoff_nonneg tr (h - 1))
            hprev hfaults_early hanchor (lt_of_le_of_lt hM_le hH) q with
          ⟨c, hpf, ht⟩ | ⟨k, r, hr, hc, ht⟩
        · exact Or.inl ⟨c, hpf, le_trans ht hM_le⟩
        · exact Or.inr ⟨k, r, hr, hc, le_trans ht hM_le⟩) hp
  rcases hdec with ⟨k, r, hrh, hc, ht⟩
  exact ⟨k, r, le_trans hrh hhf, hc, ht⟩

/-- Unified sharp termination and real-time deadline theorem for all `f : ℕ`:
    under `P.SafeTimeout` and at most `f` physical crash-stop faults, every physically
    correct process `p` has a genuine `CompletedDecision` tick in phase at most `f + 2`
    with timestamp at most `sharpDeadline P f`. -/
theorem sharp_termination_and_deadline (tr : Trace E)
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f)
    {p : Fin n} (hp : PhysicallyCorrect tr p) :
    ∃ k r, r ≤ f + 2 ∧ tr.CompletedDecision k p r ∧ E.time k ≤ sharpDeadline P f := by
  by_cases hf0 : f = 0
  · subst hf0
    rw [sharpDeadline_zero]
    exact termination_and_deadline_zero_faults tr hsafe hf p
  · rw [sharpDeadline_pos P (by omega)]
    exact sharp_termination_and_deadline_pos tr hsafe (by omega) hf hp

/-- Any completed decision tick of a physically correct process satisfies both the
    early-stopping phase bound `r ≤ f + 2` and the sharp real-time deadline `sharpDeadline P f`. -/
theorem completedDecision_bounds_of_physicallyCorrect (tr : Trace E)
    (hsafe : P.SafeTimeout) {f k r : ℕ} (hf : AtMostPhysicalFaults tr f)
    {p : Fin n} (hp : PhysicallyCorrect tr p) (hc : tr.CompletedDecision k p r) :
    r ≤ f + 2 ∧ E.time k ≤ sharpDeadline P f ∧ E.time k ≤ generalDeadline P f := by
  rcases sharp_termination_and_deadline tr hsafe hf hp with ⟨k', r', hr', hc', ht'⟩
  rcases completedDecision_unique tr hc hc' with ⟨rfl, rfl⟩
  exact ⟨hr', ht', le_trans ht' (sharpDeadline_le_generalDeadline P f)⟩

/-- End-to-end consensus progress, committed-state persistence, validity, and uniform
    agreement for every physically correct process under `P.SafeTimeout` and at most `f`
    physical crash-stop faults. -/
theorem consensus_termination_agreement_validity (tr : Trace E)
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f)
    {p : Fin n} (hp : PhysicallyCorrect tr p) :
    ∃ k r,
      r ≤ f + 2 ∧
      tr.CompletedDecision k p r ∧
      E.time k ≤ sharpDeadline P f ∧
      (∀ t > k, tr.Decided t p r ∧ tr.DecidedVal t p (phaseVal r)) ∧
      (∃ q : Fin n, tr.input q = phaseVal r) ∧
      (∀ k' r' (q : Fin n), tr.CompletedDecision k' q r' → phaseVal r = phaseVal r') := by
  rcases sharp_termination_and_deadline tr hsafe hf hp with ⟨k, r, hr, hc, ht⟩
  have hdec_succ : tr.state (k + 1) p = .decided r := completedDecision_state_succ tr hc
  have hval_succ : (tr.state (k + 1) p).decision = some (phaseVal r) := by
    rw [hdec_succ]
    rfl
  refine ⟨k, r, hr, hc, ht, ?_, binary_validity tr hval_succ, ?_⟩
  · intro t hkt
    have hst : tr.state t p = .decided r := completedDecision_persists tr hc hkt
    exact ⟨hst, by unfold Trace.DecidedVal; rw [hst]; rfl⟩
  · intro k' r' q hc'
    exact uniform_agreement_completed tr hsafe hc hc'

end

end DistributedAlgorithms.IOA.TimedAlternatingConsensusProgress

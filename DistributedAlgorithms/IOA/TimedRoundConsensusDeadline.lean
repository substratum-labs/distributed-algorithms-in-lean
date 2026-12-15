import DistributedAlgorithms.IOA.TimedRoundConsensus

/-!
# Quantitative Decision Deadlines for Timed Round Consensus

This module proves a quantitative real-time deadline for every physically correct
process's actual round-`f` finishing cut and observed decision in `TimedRoundConsensus`
under at most `f` physical crashes.

The bound separates normal round progress from crash-detection overhead:
each round pays `d + 5 * b`, and a slow round paying an additional `(m + 1) * b`
occurs only when at least one new process crashes in the current round's broadcast
window `(z, v]`. Charging each slow round to a newly crashed process yields the
two-rate deadline `(f + 1) * (d + 5 * b) + f * (m + 1) * b`.

To avoid assuming that intermediate receivers remain permanently correct, crash
detection is first established over a finite horizon `t` for any observer alive at `t`,
using a single permanently correct anchor process solely to bound minimal real-time
crossing cuts via `minimal_cut_after`.
-/

namespace DistributedAlgorithms.IOA.TimedRoundConsensusDeadline

open DistributedAlgorithms.IOA.TimedHeartbeatDetector
open DistributedAlgorithms.IOA.TimedRoundBarrier
open DistributedAlgorithms.IOA.TimedRoundConsensus
open Classical

section

variable {n : ℕ} {P : TimingParams}

/-! ### Part 1: Finite-Horizon Crash Detection -/

/-- Finite-horizon crash detection: if `obs ≠ p` is alive at cut `t` (without assuming
    `obs` is permanently correct) and `time c + d + (m + 1) * b < time t` for `p`'s crash
    cut `c`, then `obs` has already reported `p` by cut `t`. A permanently correct `anchor`
    is used solely to bound the minimal crossing cut strictly after `time c + d`. -/
theorem crash_detection_finite_horizon (E : Execution n P) {anchor obs p : Fin n}
    (hanchor : Correct E anchor) {c t : ℕ}
    (hobs_ne : obs ≠ p) (hcrash : E.event c = Event.crash p)
    (hobs_alive : E.alive t obs)
    (htime : E.time c + P.d + ((P.m : ℝ) + 1) * P.b < E.time t) :
    E.reported t obs p = true := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hb_nonneg : 0 ≤ P.b := le_of_lt hb_pos
  have hT₀ : 0 ≤ E.time c + P.d := add_nonneg (E.time_nonneg c) P.hd_nonneg
  rcases minimal_cut_after E hanchor hT₀ with ⟨u₀, hu₀_gt, hu₀_min, hu₀_le⟩
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hT₀_lt_t : E.time c + P.d < E.time t := by
    have hmb : 0 < ((P.m : ℝ) + 1) * P.b := mul_pos (by linarith) hb_pos
    linarith
  have hu₀_le_t : u₀ ≤ t := hu₀_min t hT₀_lt_t
  -- Induct up to `m` ticks of `obs` strictly after `u₀`, using the fixed horizon `t`.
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
      have hj1 : j + 1 ≤ P.m := by omega
      rcases ih hj1 with ⟨w, hu₀w, hwt, _, hwage, hwtime⟩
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
      have hw_le_pred : w ≤ w' - 1 := by omega
      have hage_mono : E.age w obs p ≤ E.age (w' - 1) obs p :=
        E.age_mono_after_deadline hobs_ne hcrash hw_gt hw_le_pred
      have hage' : E.age w' obs p = E.age (w' - 1) obs p + 1 :=
        E.age_at_tick hobs_ne hw'tick
      have hcast_next :
          (((j + 1) + 1 : ℕ) : ℝ) * P.b = ((j + 1 : ℕ) : ℝ) * P.b + P.b := by
        push_cast
        ring
      refine ⟨w', lt_trans hu₀w hww', hw't, hw'tick, by omega, ?_⟩
      linarith
  have hm_ge_two : 2 ≤ P.m := P.hm_ge_two
  have hlast : (P.m - 1) + 1 ≤ P.m := by omega
  rcases hticks (P.m - 1) hlast with ⟨w, _, hwt, hwtick, hwage, _⟩
  have hwage_m : P.m ≤ E.age w obs p := by omega
  have hrep_w : E.reported w obs p = true :=
    (E.reported_eq_true_iff w obs p).mpr
      ⟨w, le_rfl, hobs_ne, E.tick_alive hwtick, hwtick, hwage_m⟩
  exact E.reported_mono hwt hrep_w

/-! ### Part 2: Monotone Counting of Distinct Actual Crashes by Cutoff -/

private lemma list_filter_length_zero {α : Type*} (l : List α) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = false) :
    (l.filter p).length = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : p a = false := hp a (by simp)
    have hl : ∀ x ∈ l, p x = false := fun x hx => hp x (by simp [hx])
    simp [ha, ih hl]

private lemma list_filter_length_le {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have htail : (l.filter p).length ≤ (l.filter q).length :=
      ih (fun x hx hpx => hpq x (by simp [hx]) hpx)
    cases hpa : p a with
    | false =>
      cases hqa : q a <;> simp [hpa, hqa] <;> omega
    | true =>
      have hqa : q a = true := hpq a (by simp) hpa
      simp [hpa, hqa]
      omega

private lemma list_filter_length_lt {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, p x = true → q x = true)
    (hstrict : ∃ y ∈ l, p y = false ∧ q y = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil =>
    rcases hstrict with ⟨y, hy, _⟩
    cases hy
  | cons a l ih =>
    have htail_le : (l.filter p).length ≤ (l.filter q).length :=
      list_filter_length_le l p q (fun x hx hpx => hpq x (by simp [hx]) hpx)
    rcases hstrict with ⟨y, hy, hpy, hqy⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hyl
    · simp [hpy, hqy]
      omega
    · have htail_lt : (l.filter p).length < (l.filter q).length :=
        ih (fun x hx hpx => hpq x (by simp [hx]) hpx) ⟨y, hyl, hpy, hqy⟩
      cases hpa : p a with
      | false =>
        cases hqa : q a <;> simp [hpa, hqa] <;> omega
      | true =>
        have hqa : q a = true := hpq a (by simp) hpa
        simp [hpa, hqa]
        omega

private lemma list_filter_length_le_filterMap {α β : Type*} (l : List α)
    (p : α → Bool) (g : α → Option β)
    (hpg : ∀ x ∈ l, p x = true → (g x).isSome = true) :
    (l.filter p).length ≤ (l.filterMap g).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have htail : (l.filter p).length ≤ (l.filterMap g).length :=
      ih (fun x hx hpx => hpg x (by simp [hx]) hpx)
    cases hpa : p a with
    | false =>
      cases hga : g a <;> simp [hpa, hga] <;> omega
    | true =>
      have hsome : (g a).isSome = true := hpg a (by simp) hpa
      cases hga : g a with
      | none => simp [hga] at hsome
      | some b =>
        simp [hpa, hga]
        omega

private lemma exists_crash_le_of_not_alive {E : Execution n P} {v : ℕ} {p : Fin n}
    (hnot : ¬ E.alive v p) : ∃ c ≤ v, E.event c = Event.crash p := by
  by_contra h
  apply hnot
  intro c hcv hcrash
  exact h ⟨c, hcv, hcrash⟩

/-- Distinct processes (ordered along `List.finRange n`) that have crashed at or before
    cut `z`. -/
noncomputable def crashedListBy (E : Execution n P) (z : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun p => decide (∃ c ≤ z, E.event c = Event.crash p))

/-- Number of distinct processes that have crashed at or before cut `z`. -/
noncomputable def crashedCountBy (E : Execution n P) (z : ℕ) : ℕ :=
  (crashedListBy E z).length

/-- No process has crashed at cut `0`. -/
theorem crashedCountBy_zero (E : Execution n P) : crashedCountBy E 0 = 0 := by
  unfold crashedCountBy crashedListBy
  apply list_filter_length_zero
  intro p _
  apply decide_eq_false
  rintro ⟨c, hc0, hcrash⟩
  have hc : c = 0 := by omega
  subst hc
  rw [E.event_zero] at hcrash
  cases hcrash

/-- The number of distinct crashed processes grows monotonically with the cutoff. -/
theorem crashedCountBy_mono (E : Execution n P) {z w : ℕ} (hzw : z ≤ w) :
    crashedCountBy E z ≤ crashedCountBy E w := by
  unfold crashedCountBy crashedListBy
  apply list_filter_length_le
  intro p _ hp
  rcases of_decide_eq_true hp with ⟨c, hcz, hcrash⟩
  exact decide_eq_true ⟨c, le_trans hcz hzw, hcrash⟩

/-- Witnessing any physical crash in `(z, v]` strictly increases `crashedCountBy`, because
    each process can crash at most once (`E.crash_unique`). -/
theorem crashedCountBy_lt_of_new_crash (E : Execution n P) {z v : ℕ} (hzv : z ≤ v)
    (hnew : ∃ p c, z < c ∧ c ≤ v ∧ E.event c = Event.crash p) :
    crashedCountBy E z < crashedCountBy E v := by
  unfold crashedCountBy crashedListBy
  apply list_filter_length_lt
  · intro p _ hp
    rcases of_decide_eq_true hp with ⟨c, hcz, hcrash⟩
    exact decide_eq_true ⟨c, le_trans hcz hzv, hcrash⟩
  · rcases hnew with ⟨p, c, hzc, hcv, hcrash⟩
    refine ⟨p, List.mem_finRange p, ?_, decide_eq_true ⟨c, hcv, hcrash⟩⟩
    apply decide_eq_false
    rintro ⟨c', hc'z, hc'⟩
    have hEq : c' = c := E.crash_unique hc' hcrash
    omega

/-- At every cutoff `z`, the number of processes crashed by `z` is bounded by the total
    number of physically crashed processes `crashedCount E`. -/
theorem crashedCountBy_le_crashedCount (E : Execution n P) (z : ℕ) :
    crashedCountBy E z ≤ crashedCount E := by
  unfold crashedCountBy crashedListBy crashedCount
  apply list_filter_length_le_filterMap
  intro p _ hp
  rcases of_decide_eq_true hp with ⟨c, _, hcrash⟩
  have hsched : crashSchedule E p = some c := (crashSchedule_eq_some_iff E p c).mpr hcrash
  simp [hsched]

/-! ### Part 3: Round-Boundary Invariants and Single-Round Timing Step -/

/-- Round-`r` start prerequisite at global cut `u`: round `0` has no prerequisite, and for
    round `r' + 1`, every process alive at `u` has already finished round `r'` by `u`. -/
def PrevFinished {E : Execution n P} (proto : Protocol E) (r u : ℕ) : Prop :=
  match r with
  | 0 => True
  | r' + 1 => ∀ p : Fin n, E.alive u p → ∃ c ≤ u, proto.finish r' p = some c

/-- Crash-reporting invariant between a registered crash cutoff `z` and global cut `u`:
    every crash occurring at or before `z` is already reported at `u` by every distinct
    observer alive at `u`. -/
def CrashesReported (E : Execution n P) (z u : ℕ) : Prop :=
  ∀ p c, c ≤ z → E.event c = Event.crash p →
    ∀ obs, obs ≠ p → E.alive u obs → E.reported u obs p = true

/-- Single-round timing step: from a cut `u` and prior registered crash cutoff `z ≤ u`
    satisfying `PrevFinished proto r u` and `CrashesReported E z u`, produce the next
    round's cut `u'` and registered crash cutoff `z' ≤ u'` (with `z ≤ z'`) satisfying
    `PrevFinished proto (r + 1) u'` and `CrashesReported E z' u'`.
    A fast round (no new crash in `(z, z']`) costs at most `d + 5 * b`; a slow round
    (some new crash in `(z, z']`) costs at most `d + 5 * b + (m + 1) * b` and strictly
    increases `crashedCountBy`. -/
theorem round_step_bound {E : Execution n P} (proto : Protocol E)
    {anchor : Fin n} (hanchor : Correct E anchor) {r u z : ℕ}
    (hzu : z ≤ u) (hprev : PrevFinished proto r u) (hrep : CrashesReported E z u) :
    ∃ u' z',
      z' ≤ u' ∧
      z ≤ z' ∧
      PrevFinished proto (r + 1) u' ∧
      CrashesReported E z' u' ∧
      ((E.time u' ≤ E.time u + (P.d + 5 * P.b) ∧
          crashedCountBy E z ≤ crashedCountBy E z') ∨
       (E.time u' ≤ E.time u + (P.d + 5 * P.b) + ((P.m : ℝ) + 1) * P.b ∧
          crashedCountBy E z + 1 ≤ crashedCountBy E z')) := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hb_nonneg : 0 ≤ P.b := le_of_lt hb_pos
  have hd_nonneg : 0 ≤ P.d := P.hd_nonneg
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  -- Broadcast cutoff `v`: minimal cut strictly past `time u + b` (hence `time v ≤ time u + 2 * b`).
  have hTv : 0 ≤ E.time u + P.b := add_nonneg (E.time_nonneg u) hb_nonneg
  rcases minimal_cut_after E hanchor hTv with ⟨v, hv_gt, _, hv_le⟩
  have huv : u < v := E.lt_of_time_lt (by linarith)
  have hzv : z ≤ v := le_trans hzu (le_of_lt huv)
  -- Every peer alive at `v` performs a tick by `time u + b`, eagerly sends round `r`,
  -- and cannot omit any slot without crashing strictly before `v`.
  have hsend_of_alive_v :
      ∀ p : Fin n, E.alive v p →
        ∃ s ≤ v, proto.send r p = some s ∧
          ∀ q : Fin n, p ≠ q → proto.slots r p q = true := by
    intro p hpv
    rcases E.tick_max_gap (le_of_lt huv) hv_gt hpv with ⟨k, huk, hkv, hktick, hktime⟩
    have hsend_ex : ∃ s ≤ k, proto.send r p = some s := by
      cases r with
      | zero =>
        exact proto.eager_send_zero hktick
      | succ r' =>
        have hpu : E.alive u p := E.alive_mono (le_of_lt huv) hpv
        rcases hprev p hpu with ⟨c, hcu, hfin⟩
        exact proto.eager_send_succ hfin (lt_of_le_of_lt hcu huk) hktick
    rcases hsend_ex with ⟨s, hsk, hsend⟩
    refine ⟨s, le_trans hsk hkv, hsend, ?_⟩
    intro q hpq
    cases hslot : proto.slots r p q with
    | true => rfl
    | false =>
      rcases proto.crash_of_omitted_slot hsend hpq hslot with ⟨c, _, hctime, hcrash⟩
      have hs_le_k_time : E.time s ≤ E.time k := E.time_mono hsk
      have hcv : c < v := E.lt_of_time_lt (by linarith)
      exact (E.not_alive_of_crash hcrash (le_of_lt hcv) hpv).elim
  -- Every complete broadcast from a peer alive at `v` is delivered strictly before any cut
  -- past `time v + d`.
  have hheard_of_alive_v :
      ∀ w : ℕ, E.time v + P.d < E.time w →
        ∀ obs p : Fin n, p ≠ obs → E.alive v p →
          Heard E (tagOf proto.send proto.slots) r w obs p := by
    intro w hw_d obs p hp_ne hpv
    rcases hsend_of_alive_v p hpv with ⟨s, hsv, hsend, hslots⟩
    have hstick : E.event s = Event.tick p := proto.send_tick hsend
    rcases E.recv_deliver hstick (Ne.symm hp_ne) with ⟨rcut, hrecv⟩
    rcases E.recv_valid hrecv with ⟨_, _, _, hrtime⟩
    have hstime : E.time s ≤ E.time v := E.time_mono hsv
    have hrw : rcut < w := E.lt_of_time_lt (by linarith)
    have htag : tagOf proto.send proto.slots s p obs = some r :=
      (tagOf_eq_some_iff proto s p obs r).mpr ⟨hsend, hslots obs hp_ne⟩
    exact ⟨rcut, le_of_lt hrw, s, hrecv, hstick, htag⟩
  -- Once `Ready` and `CrashesReported E v w` hold at `w > v`, every receiver alive at the
  -- minimal cut `j` past `time w + b` ticks after `w` and eagerly finishes round `r` by `j`.
  have hfinish_from_w :
      ∀ w : ℕ, v < w →
        CrashesReported E v w →
        (∀ obs : Fin n, E.alive w obs → Ready E (tagOf proto.send proto.slots) r w obs) →
        ∃ j, v ≤ j ∧
          PrevFinished proto (r + 1) j ∧
          CrashesReported E v j ∧
          E.time j ≤ E.time w + 2 * P.b := by
    intro w hvw hrep_w hready_w
    have hTj : 0 ≤ E.time w + P.b := add_nonneg (E.time_nonneg w) hb_nonneg
    rcases minimal_cut_after E hanchor hTj with ⟨j, hj_gt, _, hj_le⟩
    have hwj : w < j := E.lt_of_time_lt (by linarith)
    have hvj : v ≤ j := le_of_lt (lt_trans hvw hwj)
    refine ⟨j, hvj, ?_, ?_, by linarith⟩
    · intro obs hobs_j
      rcases E.tick_max_gap (le_of_lt hwj) hj_gt hobs_j with ⟨k, hwk, hkj, hktick, _⟩
      have hobs_v : E.alive v obs := E.alive_mono hvj hobs_j
      rcases hsend_of_alive_v obs hobs_v with ⟨s, hsv, hsend, _⟩
      have hsk : s < k := lt_of_le_of_lt hsv (lt_trans hvw hwk)
      have hobs_w : E.alive w obs := E.alive_mono (le_of_lt hwj) hobs_j
      have hready_k : Ready E (tagOf proto.send proto.slots) r k obs :=
        ready_mono E (tagOf proto.send proto.slots) (le_of_lt hwk) (hready_w obs hobs_w)
      have hadv : Advance E (tagOf proto.send proto.slots) r k obs := ⟨hktick, hready_k⟩
      rcases proto.eager_finish hsend hsk hadv with ⟨c, hck, hfin⟩
      exact ⟨c, le_trans hck hkj, hfin⟩
    · intro p c hcv hcrash obs hobs_ne hobs_j
      have hobs_w : E.alive w obs := E.alive_mono (le_of_lt hwj) hobs_j
      exact E.reported_mono (le_of_lt hwj) (hrep_w p c hcv hcrash obs hobs_ne hobs_w)
  -- Split on whether any new physical crash occurs in `(z, v]`.
  by_cases hnew : ∃ p c, z < c ∧ c ≤ v ∧ E.event c = Event.crash p
  · -- Slow round: wait past `time v + d + (m + 1) * b` so every crash by `v` is detected.
    have hTw : 0 ≤ E.time v + P.d + ((P.m : ℝ) + 1) * P.b := by
      have hmb : 0 ≤ ((P.m : ℝ) + 1) * P.b := mul_nonneg (by linarith) hb_nonneg
      have hv0 : 0 ≤ E.time v := E.time_nonneg v
      linarith
    rcases minimal_cut_after E hanchor hTw with ⟨w, hw_gt, _, hw_le⟩
    have hmb_pos : 0 < ((P.m : ℝ) + 1) * P.b := mul_pos (by linarith) hb_pos
    have hw_d : E.time v + P.d < E.time w := by linarith
    have hvw : v < w := E.lt_of_time_lt (by linarith)
    have hrep_w : CrashesReported E v w := by
      intro p c hcv hcrash obs hobs_ne hobs_w
      have hctime : E.time c ≤ E.time v := E.time_mono hcv
      exact crash_detection_finite_horizon E hanchor hobs_ne hcrash hobs_w (by linarith)
    have hready_w :
        ∀ obs : Fin n, E.alive w obs → Ready E (tagOf proto.send proto.slots) r w obs := by
      intro obs hobs_w p hp_ne
      by_cases hpv : E.alive v p
      · exact Or.inl (hheard_of_alive_v w hw_d obs p hp_ne hpv)
      · rcases exists_crash_le_of_not_alive hpv with ⟨c, hcv, hcrash⟩
        exact Or.inr (hrep_w p c hcv hcrash obs (Ne.symm hp_ne) hobs_w)
    rcases hfinish_from_w w hvw hrep_w hready_w with ⟨j, hvj, hprev_j, hrep_j, hj_time⟩
    have hcnt_lt : crashedCountBy E z < crashedCountBy E v :=
      crashedCountBy_lt_of_new_crash E hzv hnew
    refine ⟨j, v, hvj, hzv, hprev_j, hrep_j, Or.inr ⟨by linarith, by omega⟩⟩
  · -- Fast round: no crash occurred in `(z, v]`, so waiting past `time v + d` suffices.
    have hTw : 0 ≤ E.time v + P.d := add_nonneg (E.time_nonneg v) hd_nonneg
    rcases minimal_cut_after E hanchor hTw with ⟨w, hw_gt, _, hw_le⟩
    have hvw : v < w := E.lt_of_time_lt (by linarith)
    have huw : u ≤ w := le_of_lt (lt_trans huv hvw)
    have hrep_w : CrashesReported E v w := by
      intro p c hcv hcrash obs hobs_ne hobs_w
      have hcz : c ≤ z := by
        by_contra hgt
        have hzc : z < c := by omega
        exact hnew ⟨p, c, hzc, hcv, hcrash⟩
      have hobs_u : E.alive u obs := E.alive_mono huw hobs_w
      exact E.reported_mono huw (hrep p c hcz hcrash obs hobs_ne hobs_u)
    have hready_w :
        ∀ obs : Fin n, E.alive w obs → Ready E (tagOf proto.send proto.slots) r w obs := by
      intro obs hobs_w p hp_ne
      by_cases hpv : E.alive v p
      · exact Or.inl (hheard_of_alive_v w hw_gt obs p hp_ne hpv)
      · rcases exists_crash_le_of_not_alive hpv with ⟨c, hcv, hcrash⟩
        exact Or.inr (hrep_w p c hcv hcrash obs (Ne.symm hp_ne) hobs_w)
    rcases hfinish_from_w w hvw hrep_w hready_w with ⟨j, hvj, hprev_j, hrep_j, hj_time⟩
    have hcnt_le : crashedCountBy E z ≤ crashedCountBy E v :=
      crashedCountBy_mono E hzv
    refine ⟨j, v, hvj, hzv, hprev_j, hrep_j, Or.inl ⟨by linarith, hcnt_le⟩⟩

/-! ### Part 4: Multi-Round Bound Charging Distinct Actual Crashes -/

/-- Multi-round invariant bound charging only distinct actual crashes registered by the
    cutoff `z ≤ u`: after `r` completed rounds, `PrevFinished proto r u` and
    `CrashesReported E z u` hold at a global cut `u` with
    `time u ≤ r * (d + 5 * b) + crashedCountBy E z * (m + 1) * b`. -/
theorem round_invariant_deadline {E : Execution n P} (proto : Protocol E)
    {anchor : Fin n} (hanchor : Correct E anchor) (r : ℕ) :
    ∃ u z,
      z ≤ u ∧
      PrevFinished proto r u ∧
      CrashesReported E z u ∧
      E.time u ≤
        (r : ℝ) * (P.d + 5 * P.b) +
          (crashedCountBy E z : ℝ) * ((P.m : ℝ) + 1) * P.b := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hm1_nonneg : 0 ≤ ((P.m : ℝ) + 1) * P.b :=
    mul_nonneg (by linarith) (le_of_lt hb_pos)
  induction r with
  | zero =>
    refine ⟨0, 0, le_rfl, trivial, ?_, ?_⟩
    · intro p c hc0 hcrash
      have hc : c = 0 := by omega
      subst hc
      rw [E.event_zero] at hcrash
      cases hcrash
    · simp [E.time_zero, crashedCountBy_zero]
  | succ r ih =>
    rcases ih with ⟨u, z, hzu, hprev, hrep, htime⟩
    rcases round_step_bound proto hanchor hzu hprev hrep with
      ⟨u', z', hz'u', _, hprev', hrep', hbranch⟩
    have hr_cast :
        ((r + 1 : ℕ) : ℝ) * (P.d + 5 * P.b) =
          (r : ℝ) * (P.d + 5 * P.b) + (P.d + 5 * P.b) := by
      push_cast
      ring
    refine ⟨u', z', hz'u', hprev', hrep', ?_⟩
    rcases hbranch with ⟨hfast_time, hcnt_le⟩ | ⟨hslow_time, hcnt_lt⟩
    · have hcnt_real : (crashedCountBy E z : ℝ) ≤ (crashedCountBy E z' : ℝ) :=
        Nat.cast_le.mpr hcnt_le
      have hmul :
          (crashedCountBy E z : ℝ) * ((P.m : ℝ) + 1) * P.b ≤
            (crashedCountBy E z' : ℝ) * ((P.m : ℝ) + 1) * P.b := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcnt_real hm1_nonneg
      linarith
    · have hcnt_real : (crashedCountBy E z : ℝ) + 1 ≤ (crashedCountBy E z' : ℝ) := by
        have h : ((crashedCountBy E z + 1 : ℕ) : ℝ) ≤ (crashedCountBy E z' : ℝ) :=
          Nat.cast_le.mpr hcnt_lt
        push_cast at h
        exact h
      have hmul_raw :
          ((crashedCountBy E z : ℝ) + 1) * (((P.m : ℝ) + 1) * P.b) ≤
            (crashedCountBy E z' : ℝ) * (((P.m : ℝ) + 1) * P.b) :=
        mul_le_mul_of_nonneg_right hcnt_real hm1_nonneg
      have hmul_lhs :
          ((crashedCountBy E z : ℝ) + 1) * (((P.m : ℝ) + 1) * P.b) =
            (crashedCountBy E z : ℝ) * ((P.m : ℝ) + 1) * P.b + ((P.m : ℝ) + 1) * P.b := by
        ring
      have hmul_rhs :
          (crashedCountBy E z' : ℝ) * (((P.m : ℝ) + 1) * P.b) =
            (crashedCountBy E z' : ℝ) * ((P.m : ℝ) + 1) * P.b := by
        ring
      linarith

/-- Supporting round bound charging distinct actual crashes: for any round `r`, if some
    process `anchor` is permanently correct, there exist a global cut `u` and registered
    crash cutoff `z ≤ u` by which every process alive at `u` has actually finished round `r`,
    with `time u ≤ (r + 1) * (d + 5 * b) + crashedCountBy E z * (m + 1) * b` and
    `crashedCountBy E z ≤ crashedCount E`. -/
theorem round_finish_deadline_by_crashes {E : Execution n P} (proto : Protocol E)
    {anchor : Fin n} (hanchor : Correct E anchor) (r : ℕ) :
    ∃ u z,
      z ≤ u ∧
      (∀ p : Fin n, E.alive u p → ∃ c ≤ u, proto.finish r p = some c) ∧
      E.time u ≤
        ((r : ℝ) + 1) * (P.d + 5 * P.b) +
          (crashedCountBy E z : ℝ) * ((P.m : ℝ) + 1) * P.b ∧
      crashedCountBy E z ≤ crashedCount E := by
  rcases round_invariant_deadline proto hanchor (r + 1) with ⟨u, z, hzu, hprev, _, htime⟩
  have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast] at htime
  exact ⟨u, z, hzu, hprev, htime, crashedCountBy_le_crashedCount E z⟩

/-- Quantitative round-`r` finishing deadline for any physically correct process `q`,
    charging only the actual number of distinct physical crashes `crashedCount E`. -/
theorem correct_round_finish_deadline_actual_crashes {E : Execution n P} (proto : Protocol E)
    (r : ℕ) {q : Fin n} (hq : Correct E q) :
    ∃ c,
      proto.finish r q = some c ∧
      E.time c ≤
        ((r : ℝ) + 1) * (P.d + 5 * P.b) +
          (crashedCount E : ℝ) * ((P.m : ℝ) + 1) * P.b := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hm1_nonneg : 0 ≤ ((P.m : ℝ) + 1) * P.b :=
    mul_nonneg (by linarith) (le_of_lt hb_pos)
  rcases round_finish_deadline_by_crashes proto hq r with ⟨u, z, _, hfin_all, hutime, hcnt_le⟩
  rcases hfin_all q (hq u) with ⟨c, hcu, hfin⟩
  have hctime : E.time c ≤ E.time u := E.time_mono hcu
  have hcnt_real : (crashedCountBy E z : ℝ) ≤ (crashedCount E : ℝ) :=
    Nat.cast_le.mpr hcnt_le
  have hmul :
      (crashedCountBy E z : ℝ) * ((P.m : ℝ) + 1) * P.b ≤
        (crashedCount E : ℝ) * ((P.m : ℝ) + 1) * P.b := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcnt_real hm1_nonneg
  exact ⟨c, hfin, by linarith⟩

/-! ### Part 5: Round-`f` Finishing Cut and Observed Decision Deadlines -/

/-- Quantitative round-`f` finishing deadline under at most `f` physical crashes:
    every physically correct process `q` finishes round `f` at an actual cut `c` with
    `time c ≤ (f + 1) * (d + 5 * b) + f * (m + 1) * b`. -/
theorem correct_finish_deadline {E : Execution n P} (proto : Protocol E)
    (f : ℕ) (hcrash : crashedCount E ≤ f) {q : Fin n} (hq : Correct E q) :
    ∃ c,
      proto.finish f q = some c ∧
      E.time c ≤
        ((f : ℝ) + 1) * (P.d + 5 * P.b) + (f : ℝ) * ((P.m : ℝ) + 1) * P.b := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hm1_nonneg : 0 ≤ ((P.m : ℝ) + 1) * P.b :=
    mul_nonneg (by linarith) (le_of_lt hb_pos)
  rcases correct_round_finish_deadline_actual_crashes proto f hq with ⟨c, hfin, hctime⟩
  have hcnt_real : (crashedCount E : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr hcrash
  have hmul :
      (crashedCount E : ℝ) * ((P.m : ℝ) + 1) * P.b ≤
        (f : ℝ) * ((P.m : ℝ) + 1) * P.b := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcnt_real hm1_nonneg
  exact ⟨c, hfin, by linarith⟩

/-- Quantitative decision deadline under at most `f` physical crashes:
    every physically correct process `q` finishes round `f` at an actual cut `c` with
    `time c ≤ (f + 1) * (d + 5 * b) + f * (m + 1) * b` and observes its decision at `c`
    and every subsequent cut `k ≥ c`. -/
theorem correct_decides_by {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (f : ℕ) (hcrash : crashedCount E ≤ f)
    {q : Fin n} (hq : Correct E q) :
    ∃ c b,
      proto.finish f q = some c ∧
      E.time c ≤
        ((f : ℝ) + 1) * (P.d + 5 * P.b) + (f : ℝ) * ((P.m : ℝ) + 1) * P.b ∧
      ∀ k, c ≤ k → observedDecision proto input f k q = some b := by
  rcases correct_finish_deadline proto f hcrash hq with ⟨c, hfin, htime⟩
  exact ⟨c, _, hfin, htime, fun _ hck => observedDecision_of_finish proto input hfin hck⟩

/-- Real-time corollary: under at most `f` physical crashes, at any cut `k` strictly after
    `(f + 1) * (d + 5 * b) + f * (m + 1) * b`, every physically correct process `q` already
    observes a decision. -/
theorem correct_observedDecision_after_deadline {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (f : ℕ) (hcrash : crashedCount E ≤ f)
    {q : Fin n} (hq : Correct E q) {k : ℕ}
    (hk : ((f : ℝ) + 1) * (P.d + 5 * P.b) + (f : ℝ) * ((P.m : ℝ) + 1) * P.b < E.time k) :
    ∃ b, observedDecision proto input f k q = some b := by
  rcases correct_decides_by proto input f hcrash hq with ⟨c, b, _, hctime, hdec⟩
  have hck : c < k := E.lt_of_time_lt (lt_of_le_of_lt hctime hk)
  exact ⟨b, hdec k (le_of_lt hck)⟩

/-- Choose a safe heartbeat threshold by rounding up the ratio of the receipt window
    to the minimum tick spacing, then adding two ticks for the strict check. -/
theorem exists_safe_threshold (P : TimingParams) :
    ∃ m : ℕ, 2 ≤ m ∧ P.d + 2 * P.b < ((m : ℝ) - 1) * P.a ∧
      ((m : ℝ) + 1) * P.b ≤ (P.b / P.a) * (P.d + 2 * P.b) + 4 * P.b := by
  let x := (P.d + 2 * P.b) / P.a
  have hb : 0 < P.b := P.ha_pos.trans_le P.ha_le_b
  have hx : 0 ≤ x := div_nonneg (by linarith [P.hd_nonneg]) P.ha_pos.le
  have hx_mul : x * P.a = P.d + 2 * P.b := div_mul_cancel₀ _ P.ha_pos.ne'
  have hround : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hround_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  refine ⟨⌈x⌉₊ + 2, by omega, ?_, ?_⟩
  · push_cast
    have hspacing := mul_lt_mul_of_pos_right (show x < (⌈x⌉₊ : ℝ) + 1 by linarith) P.ha_pos
    calc
      P.d + 2 * P.b = x * P.a := hx_mul.symm
      _ < (↑⌈x⌉₊ + 1) * P.a := hspacing
      _ = (↑⌈x⌉₊ + 2 - 1) * P.a := by ring
  · push_cast
    have hcost := mul_lt_mul_of_pos_right hround_lt hb
    have hratio : x * P.b = P.b / P.a * (P.d + 2 * P.b) := by
      dsimp only [x]
      ring
    calc
      (↑⌈x⌉₊ + 2 + 1) * P.b ≤ x * P.b + 4 * P.b := by linarith only [hcost]
      _ = _ := by rw [hratio]

end

end DistributedAlgorithms.IOA.TimedRoundConsensusDeadline

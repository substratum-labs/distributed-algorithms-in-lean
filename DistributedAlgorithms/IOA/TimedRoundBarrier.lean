import Mathlib
import DistributedAlgorithms.IOA.TimedHeartbeatDetector

/-!
# Timed Receive-or-Timeout Round Barrier

This module defines and proves the core receive-or-timeout barrier for a bounded-time
rounds emulation built directly on `DistributedAlgorithms.IOA.TimedHeartbeatDetector`.
The barrier describes which local ticks may advance an emulated round.

## Wire Representation and Semantics

- Exact real timestamps, FIFO cut order, and the latched detector `E.reported` are
  inherited from the timed heartbeat execution.
- A round payload sent from `p` to `q` at heartbeat tick `sendCut` is carried atomically
  in `p`'s heartbeat packet itself, so its matching delivery is `Event.recv q p sendCut`
  with no separately scheduled payload channel.
- A `RoundTagMap` assigns an optional round tag per directed slot `(sendCut, src, dst)`.
  A heartbeat tick lacking the target round tag for `(src, dst)` cannot satisfy `Heard`.
- `Advance` characterizes an *advance opportunity* (a genuine tick of `q` at which `Ready`
  holds under the latched detector).
- This module establishes channel drainage under latched reports, barrier safety, and a
  finite real-time bound (`d + (m + 3) * b`) for advance opportunities.
-/

namespace DistributedAlgorithms.IOA.TimedRoundBarrier

open DistributedAlgorithms.IOA.TimedHeartbeatDetector

section
variable {n : ℕ} {P : TimingParams}

/-! ### Channel Drainage Under Latched Suspicion Reports -/

/-- If `E.reported k q p = true` under `P.SafeTimeout`, then every real heartbeat tick `s`
    of `p` has already been delivered to `q` strictly before cut `k`.

    This holds even when `q` crashes between its timeout witness tick and cut `k`, and
    allows tied timestamps on cuts. -/
theorem reported_drains (E : Execution n P) {k s : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout)
    (hrep : E.reported k q p = true)
    (hsend : E.event s = Event.tick p) :
    ∃ r < k, E.event r = Event.recv q p s := by
  rcases (E.reported_eq_true_iff k q p).mp hrep with
    ⟨t, htk, hqp, halive_q, htick_q, hage⟩
  rcases E.timeout_window_and_elapsed hqp halive_q hage with
    ⟨u, _, _, hnorecv, _, _, helapsed⟩
  have hs_alive : E.alive s p := E.tick_alive hsend
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hsafe' : P.d + 2 * P.b < ((P.m : ℝ) - 1) * P.a := hsafe
  have hs_time : E.time s ≤ E.time u + P.b := by
    by_contra hnot
    have hgt : E.time u + P.b < E.time s := lt_of_not_ge hnot
    have hus : u ≤ s := le_of_lt (E.lt_of_time_lt (by linarith))
    rcases E.tick_max_gap hus hgt hs_alive with ⟨w, huw, _, hwtick, hwtime⟩
    rcases E.recv_deliver hwtick hqp with ⟨rw_cut, hrw⟩
    rcases E.recv_valid hrw with ⟨_, _, hw_lt_r, hrw_time⟩
    have hrw_lt_t : rw_cut < t := E.lt_of_time_lt (by linarith)
    exact hnorecv rw_cut (by omega) (le_of_lt hrw_lt_t) w hrw
  rcases E.recv_deliver hsend hqp with ⟨r, hr⟩
  rcases E.recv_valid hr with ⟨_, _, _, hr_time⟩
  have hrt : r < t := E.lt_of_time_lt (by linarith)
  exact ⟨r, by omega, hr⟩

/-! ### Round Tag Map and Receive-or-Timeout Barrier -/

/-- Optional round payload tags indexed by `(sendCut, src, dst)`:
    `tag s p q = some rnd` means `p`'s heartbeat tick at cut `s` carries a round-`rnd`
    payload destined for `q`. -/
abbrev RoundTagMap (n : ℕ) := ℕ → Fin n → Fin n → Option ℕ

/-- Observer `q` has heard from peer `p` for round `rnd` by cut `k` iff some receipt
    cut `r ≤ k` delivers a real heartbeat tick `s` of `p` carrying round tag `rnd` for `q`. -/
def Heard (E : Execution n P) (tag : RoundTagMap n) (rnd : ℕ) (k : ℕ) (q p : Fin n) : Prop :=
  ∃ r ≤ k, ∃ s,
    E.event r = Event.recv q p s ∧ E.event s = Event.tick p ∧ tag s p q = some rnd

/-- Receiver `q` satisfies the round-`rnd` receive-or-timeout barrier at cut `k` iff every
    distinct peer `p ≠ q` has either been heard for round `rnd` by cut `k` or is latched as
    reported by cut `k`. -/
def Ready (E : Execution n P) (tag : RoundTagMap n) (rnd : ℕ) (k : ℕ) (q : Fin n) : Prop :=
  ∀ p : Fin n, p ≠ q → Heard E tag rnd k q p ∨ E.reported k q p = true

/-- An admissible round-`rnd` advance opportunity for `q` at cut `k`: a genuine local
    tick of `q` at which `Ready` holds under the latched detector at that tick. -/
def Advance (E : Execution n P) (tag : RoundTagMap n) (rnd : ℕ) (k : ℕ) (q : Fin n) : Prop :=
  E.event k = Event.tick q ∧ Ready E tag rnd k q

/-! ### Monotonicity and Safety of Barrier Crossing -/

/-- `Heard` is monotone in the observation cut. -/
theorem heard_mono (E : Execution n P) (tag : RoundTagMap n) {rnd s t : ℕ} {q p : Fin n}
    (hst : s ≤ t) (h : Heard E tag rnd s q p) : Heard E tag rnd t q p := by
  rcases h with ⟨r, hrs, sendCut, hrecv, htick, htag⟩
  exact ⟨r, le_trans hrs hst, sendCut, hrecv, htick, htag⟩

/-- `Ready` is monotone in the observation cut. -/
theorem ready_mono (E : Execution n P) (tag : RoundTagMap n) {rnd s t : ℕ} {q : Fin n}
    (hst : s ≤ t) (h : Ready E tag rnd s q) : Ready E tag rnd t q := by
  intro p hpq
  rcases h p hpq with hheard | hrep
  · exact Or.inl (heard_mono E tag hst hheard)
  · exact Or.inr (E.reported_mono hst hrep)

/-- At any `Ready` cut under `P.SafeTimeout`, the sender slot for any distinct peer `p` with a real round-`rnd` send to `q`
    has already been heard by `q`, even if `E.reported k q p = true`
    discharges `p`'s slot. -/
theorem ready_preserves_sent (E : Execution n P) (tag : RoundTagMap n)
    {rnd k s : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout)
    (hready : Ready E tag rnd k q)
    (hpq : p ≠ q)
    (hsend : E.event s = Event.tick p)
    (htag : tag s p q = some rnd) :
    Heard E tag rnd k q p := by
  rcases hready p hpq with hheard | hrep
  · exact hheard
  · rcases reported_drains E hsafe hrep hsend with ⟨r, hrk, hrecv⟩
    exact ⟨r, le_of_lt hrk, s, hrecv, hsend, htag⟩

/-- At an `Advance` cut `k` under `P.SafeTimeout`, the slot for a distinct peer `p` with a
    matching round-`rnd` send by cut `k` (`s ≤ k`) has already been `Heard` by `k`, even when a
    latched suspicion report discharges `p`'s barrier slot. -/
theorem advance_preserves_sent (E : Execution n P) (tag : RoundTagMap n)
    {rnd k s : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout)
    (hadv : Advance E tag rnd k q)
    (hpq : p ≠ q)
    (_hsk : s ≤ k)
    (hsend : E.event s = Event.tick p)
    (htag : tag s p q = some rnd) :
    Heard E tag rnd k q p :=
  ready_preserves_sent E tag hsafe hadv.2 hpq hsend htag

/-- If `q` reaches an `Advance` cut `k` under `P.SafeTimeout` without having `Heard` from a
    distinct peer `p` in round `rnd`, then `p` has already crashed at some cut `c ≤ k` and
    no matching round-`rnd` payload was sent from `p` to `q` by cut `k`. -/
theorem advance_not_heard_crashed_and_unsent (E : Execution n P) (tag : RoundTagMap n)
    {rnd k : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout)
    (hadv : Advance E tag rnd k q)
    (hpq : p ≠ q)
    (hnot_heard : ¬ Heard E tag rnd k q p) :
    (∃ c ≤ k, E.event c = Event.crash p) ∧
    (∀ s ≤ k, E.event s = Event.tick p → tag s p q ≠ some rnd) := by
  have hrep : E.reported k q p = true := by
    rcases hadv.2 p hpq with hheard | hrep
    · exact (hnot_heard hheard).elim
    · exact hrep
  have hnot_alive : ¬ E.alive k p := by
    intro halive
    have hfalse : E.reported k q p = false :=
      E.strong_accuracy_all_observers hsafe halive
    rw [hrep] at hfalse
    cases hfalse
  refine ⟨?_, ?_⟩
  · by_contra hno
    apply hnot_alive
    intro c hck hc
    exact hno ⟨c, hck, hc⟩
  · intro s hsk hsend htag
    exact hnot_heard (advance_preserves_sent E tag hsafe hadv hpq hsk hsend htag)

/-! ### Finite Real-Time Bound for Advance Opportunities -/

/-- Minimal crossing cut strictly beyond a nonnegative real threshold `T`:
    whenever some process `q` remains correct, the least cut strictly past `T` occurs
    at real time at most `T + P.b`. -/
theorem minimal_cut_after (E : Execution n P) {q : Fin n}
    (hq : ∀ k, E.alive k q) {T : ℝ} (hT : 0 ≤ T) :
    ∃ j, T < E.time j ∧ (∀ m, T < E.time m → j ≤ m) ∧ E.time j ≤ T + P.b := by
  classical
  have hex : ∃ k : ℕ, T < E.time k := E.time_divergent T
  refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm, ?_⟩
  have hj_pos : 0 < Nat.find hex := by
    by_contra h0
    have hj0 : Nat.find hex = 0 := by omega
    have hspec : T < E.time (Nat.find hex) := Nat.find_spec hex
    rw [hj0, E.time_zero] at hspec
    linarith
  have hprev_lt : Nat.find hex - 1 < Nat.find hex := by omega
  have hprev_not : ¬ (T < E.time (Nat.find hex - 1)) := Nat.find_min hex hprev_lt
  have hprev_le : E.time (Nat.find hex - 1) ≤ T := le_of_not_gt hprev_not
  have hstep : E.time (Nat.find hex - 1 + 1) ≤ E.time (Nat.find hex - 1) + P.b :=
    E.time_step_le_b (hq (Nat.find hex - 1 + 1))
  have hpred : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  rw [hpred] at hstep
  linarith

/-- Finite timing bound for a round-`rnd` advance opportunity: if `q` remains correct and
    every distinct peer `p ≠ q` has either sent a round-`rnd` payload to `q` by cut `u` or
    crashed at some cut `≤ u`, then there is a genuine `Advance` opportunity `k` strictly
    after `u` with `E.time k ≤ E.time u + P.d + ((P.m : ℝ) + 3) * P.b`. -/
theorem advance_by (E : Execution n P) (tag : RoundTagMap n)
    {rnd u : ℕ} {q : Fin n}
    (hq : ∀ k, E.alive k q)
    (hpeers : ∀ p : Fin n, p ≠ q →
      (∃ s ≤ u, E.event s = Event.tick p ∧ tag s p q = some rnd) ∨
      (∃ c ≤ u, E.event c = Event.crash p)) :
    ∃ k, u < k ∧ Advance E tag rnd k q ∧
      E.time k ≤ E.time u + P.d + ((P.m : ℝ) + 3) * P.b := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hd_nonneg : 0 ≤ P.d := P.hd_nonneg
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hmb_pos : 0 < ((P.m : ℝ) + 1) * P.b := mul_pos (by linarith) hb_pos
  have hu_nonneg : 0 ≤ E.time u := E.time_nonneg u
  let tBound : ℝ := E.time u + P.d + ((P.m : ℝ) + 1) * P.b
  have htBound : tBound = E.time u + P.d + ((P.m : ℝ) + 1) * P.b := rfl
  have htBound_nonneg : 0 ≤ tBound := by linarith
  rcases minimal_cut_after E hq htBound_nonneg with ⟨j, hj_gt, _, hj_le⟩
  have huj : u < j := E.lt_of_time_lt (by linarith)
  have hready_j : Ready E tag rnd j q := by
    intro p hpq
    rcases hpeers p hpq with ⟨s, hsu, hsend, htag⟩ | ⟨c, hcu, hcrash⟩
    · rcases E.recv_deliver hsend hpq.symm with ⟨r, hrecv⟩
      rcases E.recv_valid hrecv with ⟨_, _, _, hr_time⟩
      have hs_time : E.time s ≤ E.time u := E.time_mono hsu
      have hrj : r < j := E.lt_of_time_lt (by linarith)
      exact Or.inl ⟨r, le_of_lt hrj, s, hrecv, hsend, htag⟩
    · have hc_time : E.time c ≤ E.time u := E.time_mono hcu
      have htime : E.time c + P.d + ((P.m : ℝ) + 1) * P.b < E.time j := by linarith
      exact Or.inr (E.crash_detection_after_real_time hpq.symm hcrash hq htime)
  rcases E.next_tick_after hq j with ⟨k, hjk, hktick, hktime⟩
  have hready_k : Ready E tag rnd k q := ready_mono E tag (le_of_lt hjk) hready_j
  have halg : ((P.m : ℝ) + 1) * P.b + P.b + P.b = ((P.m : ℝ) + 3) * P.b := by ring
  exact ⟨k, by omega, ⟨hktick, hready_k⟩, by linarith⟩

end

end DistributedAlgorithms.IOA.TimedRoundBarrier

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import DistributedAlgorithms.IOA.GeneralTimed

/-! The Zeno sender from Lynch, *Distributed Algorithms*, Example 23.2.3.

The automaton has a single always-visible output action of type `Unit` and
state consisting of two real-valued variables, `now` and `deadline`, initially
both `0`. A send is enabled only when `now = deadline`, leaves `now` unchanged,
and updates `deadline` to `(now + 1) / 2`. Any positive delay that does not
overshoot `deadline` preserves `deadline` and advances `now` by its duration.

Every infinite run satisfies `(r.state k).now = elapsed r.event k < 1` at all
step indices `k`, so no infinite run is admissible. We also construct an
explicit alternating infinite run whose `k`-th send occurs at
`1 - (1 / 2) ^ k`, satisfies the recurrence `t (k + 1) = (t k + 1) / 2`, and
converges strictly from below to `1`. -/

namespace DistributedAlgorithms.IOA.GeneralTimedZeno

open DistributedAlgorithms.IOA.GeneralTimed

noncomputable section

/-- State of the time-convergent sender: current time `now` and next send
`deadline`. -/
structure State where
  now : Real
  deadline : Real

/-- Initial predicate: both `now` and `deadline` start at `0`. -/
def Initial (s : State) : Prop :=
  s.now = 0 ∧ s.deadline = 0

/-- Discrete send transition: enabled when `now = deadline`, preserves `now`,
and sets `deadline` to `(now + 1) / 2`. -/
def Discrete (s : State) (_ : Unit) (t : State) : Prop :=
  s.now = s.deadline ∧ t.now = s.now ∧ t.deadline = (s.now + 1) / 2

/-- Delay transition: a positive duration advances `now` without overshooting
`deadline`, leaving `deadline` unchanged. -/
def Delay (s : State) (d : Real) (t : State) : Prop :=
  0 < d ∧ s.now + d ≤ s.deadline ∧ t.now = s.now + d ∧ t.deadline = s.deadline

theorem Delay.add {s t u : State} {d e : Real}
    (h1 : Delay s d t) (h2 : Delay t e u) : Delay s (d + e) u := by
  rcases h1 with ⟨hd, hle1, hnow1, hdl1⟩
  rcases h2 with ⟨he, hle2, hnow2, hdl2⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Delay.split {s t : State} {d e : Real}
    (h : Delay s d t) (he : 0 < e) (hlt : e < d) :
    ∃ u, Delay s e u ∧ Delay u (d - e) t := by
  rcases h with ⟨hd, hle, hnow, hdl⟩
  refine ⟨{ now := s.now + e, deadline := s.deadline }, ?_, ?_⟩
  · exact ⟨he, by linarith, rfl, rfl⟩
  · exact ⟨by linarith, by linarith, by linarith, hdl⟩

/-- The time-convergent sender as a `GeneralTimed.Automaton`. -/
def zenoSender : GeneralTimed.Automaton State Unit where
  role := fun _ => .output
  initial := Initial
  initialized := ⟨⟨0, 0⟩, rfl, rfl⟩
  discrete := Discrete
  discrete_labeled := fun {_ _ _} _ h => by cases h
  delay := Delay
  delay_pos := fun {_ _ _} h => h.1
  delay_add := Delay.add
  delay_split := Delay.split

private theorem visible_unit : visible zenoSender.role () = true := rfl

/-- Reachable-state invariant: `0 ≤ now ≤ deadline < 1`. -/
def Invariant (s : State) : Prop :=
  0 ≤ s.now ∧ s.now ≤ s.deadline ∧ s.deadline < 1

theorem invariant_initial {s : State} (h : zenoSender.initial s) : Invariant s := by
  rcases h with ⟨hnow, hdl⟩
  exact ⟨by linarith, by linarith, by linarith⟩

theorem invariant_step {s t : State} {e : Event Unit}
    (hs : Invariant s) (hstep : Step zenoSender s e t) : Invariant t := by
  rcases hs with ⟨h0, hle, hlt⟩
  cases e with
  | act a =>
    rcases hstep with ⟨heq, hnow, hdl⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  | wait d =>
    rcases hstep with ⟨hd, hbound, hnow, hdl⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem invariant_execution {s t : State} {events : List (Event Unit)}
    (hs : Invariant s) (hrun : GeneralTimed.Execution zenoSender s events t) : Invariant t :=
  match hrun with
  | .nil _ => hs
  | .cons hstep rest => invariant_execution (invariant_step hs hstep) rest

theorem invariant_finiteRun {s t : State} {events : List (Event Unit)}
    (hrun : FiniteRun zenoSender s events t) : Invariant t :=
  invariant_execution (invariant_initial hrun.1) hrun.2

theorem invariant_infiniteRun (r : InfiniteRun zenoSender) (k : Nat) :
    Invariant (r.state k) := by
  induction k with
  | zero => exact invariant_initial r.initial
  | succ k ih => exact invariant_step ih (r.step k)

/-- In any finite execution fragment, the observed final time matches `t.now`. -/
theorem observe_time_execution {s t : State} {events : List (Event Unit)}
    (hrun : GeneralTimed.Execution zenoSender s events t) :
    (observe zenoSender.role s.now events).2 = t.now :=
  match hrun with
  | .nil _ => rfl
  | .cons (event := e) hstep rest => by
    cases e with
    | act a =>
      rcases hstep with ⟨_, hnow, _⟩
      simp only [observe]
      rw [← hnow]
      exact observe_time_execution rest
    | wait d =>
      rcases hstep with ⟨_, _, hnow, _⟩
      simp only [observe]
      rw [← hnow]
      exact observe_time_execution rest

/-- In any finite run starting from an initial state, the observed final time
equals the final `now` field. -/
theorem observe_time_finiteRun {s t : State} {events : List (Event Unit)}
    (hrun : FiniteRun zenoSender s events t) :
    (observe zenoSender.role 0 events).2 = t.now := by
  rw [← hrun.1.1]
  exact observe_time_execution hrun.2

/-- In every infinite run (with arbitrary wait subdivisions), the state clock
`now` equals the total elapsed time at every step index. -/
theorem clock_eq_elapsed (r : InfiniteRun zenoSender) (k : Nat) :
    (r.state k).now = elapsed r.event k := by
  induction k with
  | zero =>
    exact r.initial.1
  | succ k ih =>
    have hstep := r.step k
    cases hk : r.event k with
    | act a =>
      rw [hk] at hstep
      rcases hstep with ⟨_, hnow, _⟩
      simp only [elapsed, hk, Event.duration]
      linarith
    | wait d =>
      rw [hk] at hstep
      rcases hstep with ⟨_, _, hnow, _⟩
      simp only [elapsed, hk, Event.duration]
      linarith

/-- In every infinite run, elapsed time is strictly bounded by `1`. -/
theorem elapsed_lt_one (r : InfiniteRun zenoSender) (k : Nat) :
    elapsed r.event k < 1 := by
  have hinv := invariant_infiniteRun r k
  have hclk := clock_eq_elapsed r k
  linarith [hinv.2.1, hinv.2.2]

/-- Because elapsed time never reaches `1`, no infinite run of `zenoSender` is
admissible. -/
theorem no_admissible_run (r : InfiniteRun zenoSender) : ¬ r.Admissible := by
  intro hadm
  obtain ⟨k, hk⟩ := hadm 1
  linarith [elapsed_lt_one r k]

/-- Closed form for the `k`-th send timestamp: `1 - (1 / 2) ^ k`. -/
private def sendTime (k : Nat) : Real :=
  1 - (1 / 2 : Real) ^ k

private theorem sendTime_zero : sendTime 0 = 0 := by
  simp [sendTime]

private theorem sendTime_succ (k : Nat) :
    sendTime (k + 1) = (sendTime k + 1) / 2 := by
  unfold sendTime
  rw [pow_succ]
  ring

private theorem sendTime_add_wait (k : Nat) :
    sendTime k + (1 / 2 : Real) ^ (k + 1) = sendTime (k + 1) := by
  unfold sendTime
  rw [pow_succ]
  ring

private theorem half_pow_pos (k : Nat) : 0 < (1 / 2 : Real) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    linarith
  | succ k ih =>
    rw [pow_succ]
    linarith

private theorem sendTime_lt_one (k : Nat) : sendTime k < 1 := by
  unfold sendTime
  linarith [half_pow_pos k]

private theorem sendTime_strictMono : StrictMono sendTime := by
  apply strictMono_nat_of_lt_succ
  intro k
  linarith [sendTime_add_wait k, half_pow_pos (k + 1)]

private theorem one_le_two_pow (n : Nat) : (1 : Real) ≤ (2 : Real) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
  | succ n ih =>
    rw [pow_succ]
    linarith

private theorem nat_lt_two_pow (n : Nat) : (n : Real) < (2 : Real) ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, pow_zero]
    linarith
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_two_pow n]

private theorem half_pow_mul_two_pow (n : Nat) :
    (1 / 2 : Real) ^ n * (2 : Real) ^ n = 1 := by
  induction n with
  | zero =>
    ring
  | succ n ih =>
    calc
      (1 / 2 : Real) ^ (n + 1) * (2 : Real) ^ (n + 1)
          = ((1 / 2 : Real) ^ n * (2 : Real) ^ n) * ((1 / 2 : Real) * 2) := by
              rw [pow_succ, pow_succ]
              ring
      _ = 1 * ((1 / 2 : Real) * 2) := by rw [ih]
      _ = 1 := by ring

/-- The send timestamps `sendTime k = 1 - (1 / 2) ^ k` converge to `1` strictly
from below. -/
private theorem sendTime_converges :
    ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ k, N ≤ k → 1 - ε < sendTime k ∧ sendTime k < 1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := Archimedean.arch (1 : Real) hε
  rw [nsmul_eq_mul] at hN
  refine ⟨N, fun k hk => ?_⟩
  have hNle : (N : Real) ≤ (k : Real) := Nat.cast_le.mpr hk
  have hklt : (k : Real) < (2 : Real) ^ k := nat_lt_two_pow k
  have hNlt : (N : Real) < (2 : Real) ^ k := lt_of_le_of_lt hNle hklt
  have hmul : (N : Real) * ε < (2 : Real) ^ k * ε :=
    mul_lt_mul_of_pos_right hNlt hε
  have h1lt : (1 : Real) < (2 : Real) ^ k * ε := lt_of_le_of_lt hN hmul
  have hhalf := mul_lt_mul_of_pos_left h1lt (half_pow_pos k)
  rw [mul_one, ← mul_assoc, half_pow_mul_two_pow k, one_mul] at hhalf
  refine ⟨?_, sendTime_lt_one k⟩
  unfold sendTime
  linarith

/-- State sequence for the canonical alternating Zeno execution:
at `2 * k`, `now = deadline = sendTime k`; at `2 * k + 1`, `now = sendTime k`
and `deadline = sendTime (k + 1)`. -/
private def zenoState (n : Nat) : State :=
  if n % 2 = 0 then
    { now := sendTime (n / 2), deadline := sendTime (n / 2) }
  else
    { now := sendTime (n / 2), deadline := sendTime (n / 2 + 1) }

/-- Event sequence for the canonical alternating Zeno execution:
send `()` at even step indices `2 * k`, and wait `(1 / 2) ^ (k + 1)` at odd
step indices `2 * k + 1`. -/
private def zenoEvent (n : Nat) : Event Unit :=
  if n % 2 = 0 then
    .act ()
  else
    .wait ((1 / 2 : Real) ^ (n / 2 + 1))

private theorem zenoState_even (k : Nat) :
    zenoState (2 * k) = { now := sendTime k, deadline := sendTime k } := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  unfold zenoState
  rw [ite_eq_left hmod, hdiv]

private theorem zenoState_odd (k : Nat) :
    zenoState (2 * k + 1) = { now := sendTime k, deadline := sendTime (k + 1) } := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  unfold zenoState
  rw [ite_eq_right hmod, hdiv]

private theorem zenoEvent_even (k : Nat) :
    zenoEvent (2 * k) = .act () := by
  have hmod : (2 * k) % 2 = 0 := by omega
  unfold zenoEvent
  rw [ite_eq_left hmod]

private theorem zenoEvent_odd (k : Nat) :
    zenoEvent (2 * k + 1) = .wait ((1 / 2 : Real) ^ (k + 1)) := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  unfold zenoEvent
  rw [ite_eq_right hmod, hdiv]

private theorem zenoRun_initial : zenoSender.initial (zenoState 0) := by
  have h : zenoState 0 = { now := sendTime 0, deadline := sendTime 0 } := rfl
  rw [h]
  exact ⟨sendTime_zero, sendTime_zero⟩

private theorem zenoRun_step (n : Nat) :
    Step zenoSender (zenoState n) (zenoEvent n) (zenoState (n + 1)) := by
  generalize hk : n / 2 = k
  by_cases h : n % 2 = 0
  · have hn : n = 2 * k := by omega
    rw [hn, zenoState_even, zenoEvent_even, zenoState_odd]
    exact ⟨rfl, rfl, sendTime_succ k⟩
  · have hn : n = 2 * k + 1 := by omega
    have hn1 : n + 1 = 2 * (k + 1) := by omega
    rw [hn1, hn, zenoState_odd, zenoEvent_odd, zenoState_even]
    exact ⟨half_pow_pos (k + 1), le_of_eq (sendTime_add_wait k),
      (sendTime_add_wait k).symm, rfl⟩

/-- Explicit infinite run of `zenoSender` alternating sends and deadline waits,
starting with a send at time `0`. -/
def zenoRun : InfiniteRun zenoSender where
  state := zenoState
  event := zenoEvent
  initial := zenoRun_initial
  step := zenoRun_step

/-- The `k`-th send in `zenoRun` (at step `2 * k`) occurs at time
`1 - (1 / 2) ^ k`. -/
theorem send_time (k : Nat) :
    elapsed zenoRun.event (2 * k) = 1 - (1 / 2 : Real) ^ k := by
  rw [← clock_eq_elapsed zenoRun (2 * k)]
  change (zenoState (2 * k)).now = 1 - (1 / 2 : Real) ^ k
  rw [zenoState_even]
  rfl

theorem send_time_zero : elapsed zenoRun.event 0 = 0 := rfl

theorem send_time_recurrence (k : Nat) :
    elapsed zenoRun.event (2 * (k + 1)) = (elapsed zenoRun.event (2 * k) + 1) / 2 := by
  rw [send_time (k + 1), send_time k]
  exact sendTime_succ k

theorem send_time_strictMono : StrictMono (fun k => elapsed zenoRun.event (2 * k)) := by
  intro j k hjk
  dsimp only
  rw [send_time j, send_time k]
  exact sendTime_strictMono hjk

theorem send_time_converges :
    ∀ ε : Real, 0 < ε →
      ∃ N : Nat, ∀ k, N ≤ k →
        1 - ε < elapsed zenoRun.event (2 * k) ∧ elapsed zenoRun.event (2 * k) < 1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := sendTime_converges ε hε
  refine ⟨N, fun k hk => ?_⟩
  rw [send_time k]
  exact hN k hk

/-- Even indices of `zenoRun` produce the ordered visible sends at
`1 - (1 / 2) ^ k`. -/
theorem zenoRun_observation_even (k : Nat) :
    zenoRun.observation (2 * k) = some ((), 1 - (1 / 2 : Real) ^ k) := by
  have hev : zenoRun.event (2 * k) = .act () := zenoEvent_even k
  unfold InfiniteRun.observation
  rw [hev]
  dsimp only
  rw [ite_eq_left visible_unit, send_time k]

/-- Odd indices of `zenoRun` are delay steps and produce no observation. -/
theorem zenoRun_observation_odd (k : Nat) :
    zenoRun.observation (2 * k + 1) = none := by
  have hev : zenoRun.event (2 * k + 1) = .wait ((1 / 2 : Real) ^ (k + 1)) :=
    zenoEvent_odd k
  unfold InfiniteRun.observation
  rw [hev]

theorem zenoRun_not_admissible : ¬ zenoRun.Admissible :=
  no_admissible_run zenoRun

end

end DistributedAlgorithms.IOA.GeneralTimedZeno

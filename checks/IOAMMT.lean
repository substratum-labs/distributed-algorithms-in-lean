import Mathlib.Algebra.Order.Archimedean.Real.Basic
import DistributedAlgorithms.IOA.MMTGeneralTimed
import DistributedAlgorithms.IOA.MMTComposition
import DistributedAlgorithms.IOA.MMTHiding

namespace MMTChecks

open DistributedAlgorithms
open DistributedAlgorithms.IOA

private def t0 : Real := 0
private def t1 : Real := 1
private def t2 : Real := 1 + 1
private def t3 : Real := 1 + 1 + 1
private def t4 : Real := 1 + 1 + 1 + 1
private def t5 : Real := 1 + 1 + 1 + 1 + 1

private theorem lt_add_one (x : Real) : x < x + 1 := by
  have h : x + 0 < x + 1 := add_lt_add_of_le_of_lt (le_refl x) zero_lt_one
  rw [add_zero] at h
  exact h

private theorem t0_lt_t1 : t0 < t1 := zero_lt_one
private theorem t1_lt_t2 : t1 < t2 := lt_add_one 1
private theorem t2_lt_t3 : t2 < t3 := lt_add_one (1 + 1)
private theorem t3_lt_t4 : t3 < t4 := lt_add_one (1 + 1 + 1)
private theorem t4_lt_t5 : t4 < t5 := lt_add_one (1 + 1 + 1 + 1)

private theorem t0_le_t1 : t0 ≤ t1 := le_of_lt t0_lt_t1
private theorem t0_le_t2 : t0 ≤ t2 := le_of_lt (lt_trans t0_lt_t1 t1_lt_t2)
private theorem t0_le_t3 : t0 ≤ t3 := le_of_lt (lt_trans (lt_trans t0_lt_t1 t1_lt_t2) t2_lt_t3)
private theorem t0_lt_t3 : t0 < t3 := lt_trans (lt_trans t0_lt_t1 t1_lt_t2) t2_lt_t3
private theorem t2_le_t3 : t2 ≤ t3 := le_of_lt t2_lt_t3
private theorem t2_le_t4 : t2 ≤ t4 := le_of_lt (lt_trans t2_lt_t3 t3_lt_t4)
private theorem t4_le_t5 : t4 ≤ t5 := le_of_lt t4_lt_t5

private theorem t2_add_t2_eq_t4 : t2 + t2 = t4 := by
  unfold t2 t4
  rw [← add_assoc]

private theorem t2_add_t3_eq_t5 : t2 + t3 = t5 := by
  unfold t2 t3 t5
  rw [← add_assoc, ← add_assoc]

/-- Demo states:
- `active`: finite-upper task 0 `[2, 3]` and unbounded task 1 `[1, ∞)` are both enabled.
- `canceled`: task 0 is disabled, while unbounded task 1 remains enabled.
- `idle`: no local task is enabled. -/
inductive DemoState where
  | active
  | canceled
  | idle
  deriving DecidableEq, Repr

inductive DemoAction where
  | cancel
  | tick
  | stop
  | drift
  deriving DecidableEq, Repr

def demoRole : DemoAction → IOA.Role
  | .cancel => .input
  | .tick => .output
  | .stop => .internal
  | .drift => .output

def demoStep : DemoState → DemoAction → DemoState → Prop
  | .active, .cancel, .canceled => True
  | .canceled, .cancel, .canceled => True
  | .idle, .cancel, .idle => True
  | .active, .tick, .active => True
  | .active, .stop, .idle => True
  | .active, .drift, .active => True
  | .canceled, .drift, .canceled => True
  | _, _, _ => False

def demoIOA : IOA.Automaton DemoState DemoAction where
  role := demoRole
  initial := fun s => s = .active
  step := demoStep
  initialized := ⟨.active, rfl⟩
  step_labeled := fun {_ a _} _ => by
    cases a with
    | cancel => exact fun h => IOA.Role.noConfusion h
    | tick => exact fun h => IOA.Role.noConfusion h
    | stop => exact fun h => IOA.Role.noConfusion h
    | drift => exact fun h => IOA.Role.noConfusion h
  input_enabled := by
    intro s a ha
    cases a with
    | cancel =>
      cases s with
      | active => exact ⟨.canceled, trivial⟩
      | canceled => exact ⟨.canceled, trivial⟩
      | idle => exact ⟨.idle, trivial⟩
    | tick => exact False.elim (IOA.Role.noConfusion ha)
    | stop => exact False.elim (IOA.Role.noConfusion ha)
    | drift => exact False.elim (IOA.Role.noConfusion ha)

def task0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def task1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

def demoTask : DemoAction → Option (Fin 2)
  | .cancel => none
  | .tick => some task0
  | .stop => some task0
  | .drift => some task1

def demoLower (c : Fin 2) : Real :=
  match c.val with
  | 0 => t2
  | _ + 1 => t1

def demoUpper (c : Fin 2) : Option Real :=
  match c.val with
  | 0 => some t3
  | _ + 1 => none

def demoMMT : MMT.Automaton DemoState DemoAction 2 where
  base := demoIOA
  task := demoTask
  task_local := by
    intro a
    cases a with
    | cancel =>
      constructor
      · intro h
        cases h with
        | intro c hc => cases hc
      · intro h
        cases h with
        | inl h1 => exact False.elim (IOA.Role.noConfusion h1)
        | inr h2 => exact False.elim (IOA.Role.noConfusion h2)
    | tick => exact ⟨fun _ => Or.inl rfl, fun _ => ⟨task0, rfl⟩⟩
    | stop => exact ⟨fun _ => Or.inr rfl, fun _ => ⟨task0, rfl⟩⟩
    | drift => exact ⟨fun _ => Or.inl rfl, fun _ => ⟨task1, rfl⟩⟩
  lower := demoLower
  upper := demoUpper
  lower_nonneg := by
    intro c
    cases c with
    | mk v _ =>
      cases v with
      | zero => exact t0_le_t2
      | succ _ => exact t0_le_t1
  upper_pos := by
    intro c u hu
    cases c with
    | mk v _ =>
      cases v with
      | zero =>
        cases hu
        exact t0_lt_t3
      | succ _ => cases hu
  lower_le_upper := by
    intro c u hu
    cases c with
    | mk v _ =>
      cases v with
      | zero =>
        cases hu
        exact t2_le_t3
      | succ _ => cases hu

private theorem fin2_cases (c : Fin 2) : c = task0 ∨ c = task1 := by
  cases c with
  | mk v hv =>
    cases v with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ m =>
        exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

private theorem enabled_active_0 : MMT.taskEnabled demoMMT .active task0 :=
  ⟨.tick, .active, rfl, trivial⟩

private theorem enabled_active_1 : MMT.taskEnabled demoMMT .active task1 :=
  ⟨.drift, .active, rfl, trivial⟩

private theorem enabled_canceled_1 : MMT.taskEnabled demoMMT .canceled task1 :=
  ⟨.drift, .canceled, rfl, trivial⟩

private theorem not_enabled_canceled_0 : ¬ MMT.taskEnabled demoMMT .canceled task0 := by
  intro h
  cases h with
  | intro a ha =>
    cases ha with
    | intro s' hstep =>
      cases a with
      | cancel => cases hstep.1
      | tick => cases s' <;> exact hstep.2
      | stop => cases s' <;> exact hstep.2
      | drift =>
        exact Nat.noConfusion (congrArg Fin.val (Option.some.inj hstep.1))

private theorem not_enabled_idle (c : Fin 2) : ¬ MMT.taskEnabled demoMMT .idle c := by
  intro h
  cases h with
  | intro a ha =>
    cases ha with
    | intro s' hstep =>
      cases a with
      | cancel => cases hstep.1
      | tick => cases s' <;> exact hstep.2
      | stop => cases s' <;> exact hstep.2
      | drift => cases s' <;> exact hstep.2

private def cfg0 : MMT.Config DemoState 2 := MMT.Config.mkInitial .active 2

private theorem cfg0_initial : MMT.Initial demoMMT cfg0 :=
  MMT.initial_mkInitial demoMMT rfl

/-- Counterexample 1: too-early local action (`t1 < lower task0 = t2`) is ruled out. -/
theorem reject_too_early :
    ¬ ∃ cfg', MMT.Step demoMMT cfg0 ⟨.tick, t1⟩ cfg' := by
  intro h
  cases h with
  | intro cfg' hstep =>
    have hlb : t0 + t2 ≤ t1 := hstep.lower_bound task0 rfl
    rw [show t0 + t2 = t2 from zero_add t2] at hlb
    exact lt_irrefl _ (lt_of_lt_of_le t1_lt_t2 hlb)

/-- Counterexample 2a: local action delayed past upper bound (`t4 > upper task0 = t3`) is ruled out. -/
theorem reject_past_upper_local :
    ¬ ∃ cfg', MMT.Step demoMMT cfg0 ⟨.tick, t4⟩ cfg' := by
  intro h
  cases h with
  | intro cfg' hstep =>
    have hub : t4 ≤ t0 + t3 := hstep.upper_bound task0 t3 enabled_active_0 rfl
    rw [show t0 + t3 = t3 from zero_add t3] at hub
    exact lt_irrefl _ (lt_of_lt_of_le t3_lt_t4 hub)

/-- Counterexample 2b: input cancellation delayed past an enabled finite upper bound
is still ruled out, even though `cancel` is an input that disables `task0`. -/
theorem reject_past_upper_input_cancel :
    ¬ ∃ cfg', MMT.Step demoMMT cfg0 ⟨.cancel, t4⟩ cfg' := by
  intro h
  cases h with
  | intro cfg' hstep =>
    have hub : t4 ≤ t0 + t3 := hstep.upper_bound task0 t3 enabled_active_0 rfl
    rw [show t0 + t3 = t3 from zero_add t3] at hub
    exact lt_irrefl _ (lt_of_lt_of_le t3_lt_t4 hub)

/-- Counterexample 3: after a legal first `tick` at `t2` while `task0` remains enabled,
episode start resets to `t2`, ruling out a second `tick` at `t3 < t2 + t2 = t4`. -/
theorem reject_early_second_action :
    ¬ ∃ cfg1 cfg2,
      MMT.Step demoMMT cfg0 ⟨.tick, t2⟩ cfg1 ∧
      MMT.Step demoMMT cfg1 ⟨.tick, t3⟩ cfg2 := by
  intro h
  cases h with
  | intro cfg1 h1 =>
    cases h1 with
    | intro cfg2 h12 =>
      have hlb : t2 + t2 ≤ t3 := h12.1.next_lower_after_self h12.2 rfl rfl
      rw [t2_add_t2_eq_t4] at hlb
      exact lt_irrefl _ (lt_of_lt_of_le t3_lt_t4 hlb)

theorem reject_early_second_action_exec :
    ¬ ∃ cfg', MMT.TimedExecution demoMMT cfg0 [⟨.tick, t2⟩, ⟨.tick, t3⟩] cfg' := by
  intro h
  cases h with
  | intro cfg' hex =>
    cases hex with
    | cons h1 hex1 =>
      cases hex1 with
      | cons h2 _ => exact reject_early_second_action ⟨_, _, h1, h2⟩

private def cfgAfterTick (t : Real) : MMT.Config DemoState 2 where
  state := .active
  time := t
  start := fun c => match c.val with | 0 => t | _ + 1 => t0

private theorem step_tick_from_init (t : Real) (hlb : t2 ≤ t) (hub : t ≤ t3) :
    MMT.Step demoMMT cfg0 ⟨.tick, t⟩ (cfgAfterTick t) where
  base_step := trivial
  time_ge := le_trans t0_le_t2 hlb
  time_eq := rfl
  lower_bound := by
    intro c hc
    have hc0 : c = task0 := (Option.some.inj hc).symm
    rw [hc0]
    change t0 + t2 ≤ t
    rw [show t0 + t2 = t2 from zero_add t2]
    exact hlb
  upper_bound := by
    intro c u _ hu
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hu ⊢
      cases hu
      change t ≤ t0 + t3
      rw [show t0 + t3 = t3 from zero_add t3]
      exact hub
    | inr hc1 =>
      rw [hc1] at hu
      cases hu
  start_reset := by
    intro c _ hcond
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0]
      rfl
    | inr hc1 =>
      rw [hc1] at hcond
      cases hcond with
      | inl hnot => exact False.elim (hnot enabled_active_1)
      | inr hact =>
        exact False.elim (Nat.noConfusion (congrArg Fin.val (Option.some.inj hact)))
  start_preserve := by
    intro c _ _ hne
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hne
      exact False.elim (hne rfl)
    | inr hc1 =>
      rw [hc1]
      rfl

/-- Positive control: exact lower boundary `t2` is admitted. -/
theorem admit_lower_boundary :
    MMT.Step demoMMT cfg0 ⟨.tick, t2⟩ (cfgAfterTick t2) :=
  step_tick_from_init t2 (le_refl t2) t2_le_t3

/-- Positive control: exact upper boundary `t3` is admitted. -/
theorem admit_upper_boundary :
    MMT.Step demoMMT cfg0 ⟨.tick, t3⟩ (cfgAfterTick t3) :=
  step_tick_from_init t3 t2_le_t3 (le_refl t3)

/-- Positive control: a second `tick` at `t4 = t2 + t2` after the first at `t2` is admitted,
and projects to an untimed `IOA.Execution`. -/
theorem admit_legal_second_action :
    MMT.FiniteRun demoMMT cfg0 [⟨.tick, t2⟩, ⟨.tick, t4⟩] (cfgAfterTick t4) := by
  refine ⟨cfg0_initial, MMT.TimedExecution.cons admit_lower_boundary (MMT.TimedExecution.single ?_)⟩
  refine {
    base_step := trivial
    time_ge := t2_le_t4
    time_eq := rfl
    lower_bound := ?_
    upper_bound := ?_
    start_reset := ?_
    start_preserve := ?_
  }
  · intro c hc
    have hc0 : c = task0 := (Option.some.inj hc).symm
    rw [hc0]
    change t2 + t2 ≤ t4
    rw [t2_add_t2_eq_t4]
  · intro c u _ hu
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hu ⊢
      cases hu
      change t4 ≤ t2 + t3
      rw [t2_add_t3_eq_t5]
      exact t4_le_t5
    | inr hc1 =>
      rw [hc1] at hu
      cases hu
  · intro c _ hcond
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0]
      rfl
    | inr hc1 =>
      rw [hc1] at hcond
      cases hcond with
      | inl hnot => exact False.elim (hnot enabled_active_1)
      | inr hact =>
        exact False.elim (Nat.noConfusion (congrArg Fin.val (Option.some.inj hact)))
  · intro c _ _ hne
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hne
      exact False.elim (hne rfl)
    | inr hc1 =>
      rw [hc1]
      rfl

theorem legal_second_action_untimed :
    IOA.Execution demoIOA .active [.tick, .tick] .active :=
  admit_legal_second_action.2.untimed

/-- Terminal distinction (part 1): stopping while finite-upper `task0` is enabled
is a valid finite prefix but is NOT finitely admissible. -/
theorem finite_enabled_not_admissible :
    MMT.FiniteRun demoMMT cfg0 [] cfg0 ∧ ¬ MMT.FiniteAdmissible demoMMT cfg0 [] cfg0 := by
  refine ⟨⟨cfg0_initial, MMT.TimedExecution.nil cfg0⟩, ?_⟩
  intro hadm
  exact hadm.2 ⟨task0, t3, enabled_active_0, rfl⟩

private def cfgCanceled : MMT.Config DemoState 2 where
  state := .canceled
  time := t1
  start := fun _ => t0

private theorem step_cancel_t1 :
    MMT.Step demoMMT cfg0 ⟨.cancel, t1⟩ cfgCanceled where
  base_step := trivial
  time_ge := t0_le_t1
  time_eq := rfl
  lower_bound := by intro _ hc; cases hc
  upper_bound := by
    intro c u _ hu
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hu ⊢
      cases hu
      change t1 ≤ t0 + t3
      rw [show t0 + t3 = t3 from zero_add t3]
      exact le_of_lt (lt_trans t1_lt_t2 t2_lt_t3)
    | inr hc1 =>
      rw [hc1] at hu
      cases hu
  start_reset := by
    intro c hen' hcond
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hen'
      exact False.elim (not_enabled_canceled_0 hen')
    | inr hc1 =>
      rw [hc1] at hcond
      cases hcond with
      | inl hnot => exact False.elim (hnot enabled_active_1)
      | inr hact => cases hact
  start_preserve := fun _ _ _ _ => rfl

/-- Terminal distinction (part 2): after legal cancellation at `t1`, unbounded `task1`
is STILL enabled, yet stopping IS finitely admissible because no finite-upper task is enabled. -/
theorem unbounded_enabled_admissible :
    MMT.taskEnabled demoMMT cfgCanceled.state task1 ∧
    MMT.FiniteAdmissible demoMMT cfg0 [⟨.cancel, t1⟩] cfgCanceled := by
  refine ⟨enabled_canceled_1, ?_⟩
  have hrun : MMT.FiniteRun demoMMT cfg0 [⟨.cancel, t1⟩] cfgCanceled :=
    ⟨cfg0_initial, MMT.TimedExecution.single step_cancel_t1⟩
  rw [MMT.finiteAdmissible_iff_all_enabled_unbounded hrun]
  intro c hen
  cases fin2_cases c with
  | inl hc0 =>
    rw [hc0] at hen
    exact False.elim (not_enabled_canceled_0 hen)
  | inr hc1 =>
    rw [hc1]
    rfl

private def cfgIdle : MMT.Config DemoState 2 where
  state := .idle
  time := t3
  start := fun _ => t0

private theorem step_stop_t3 :
    MMT.Step demoMMT cfg0 ⟨.stop, t3⟩ cfgIdle where
  base_step := trivial
  time_ge := t0_le_t3
  time_eq := rfl
  lower_bound := by
    intro c hc
    have hc0 : c = task0 := (Option.some.inj hc).symm
    rw [hc0]
    change t0 + t2 ≤ t3
    rw [show t0 + t2 = t2 from zero_add t2]
    exact t2_le_t3
  upper_bound := by
    intro c u _ hu
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hu ⊢
      cases hu
      change t3 ≤ t0 + t3
      rw [show t0 + t3 = t3 from zero_add t3]
    | inr hc1 =>
      rw [hc1] at hu
      cases hu
  start_reset := fun c hen' _ => False.elim (not_enabled_idle c hen')
  start_preserve := fun c _ hen' _ => False.elim (not_enabled_idle c hen')

/-- Internal action `stop` at exact upper bound `t3` yields a finitely admissible run
and is filtered out of `timedTrace` while external `tick` retains its timestamp. -/
theorem stop_admissible_and_internal_filtered :
    MMT.FiniteAdmissible demoMMT cfg0 [⟨.stop, t3⟩] cfgIdle ∧
    MMT.timedTrace demoMMT [⟨.tick, t2⟩, ⟨.stop, t3⟩] = [⟨.tick, t2⟩] := by
  constructor
  · have hrun : MMT.FiniteRun demoMMT cfg0 [⟨.stop, t3⟩] cfgIdle :=
      ⟨cfg0_initial, MMT.TimedExecution.single step_stop_t3⟩
    rw [MMT.finiteAdmissible_iff_all_enabled_unbounded hrun]
    intro c hen
    exact False.elim (not_enabled_idle c hen)
  · rw [MMT.timedTrace_cons_external demoMMT ⟨.tick, t2⟩ [⟨.stop, t3⟩] (Or.inr rfl)]
    rw [MMT.timedTrace_cons_internal demoMMT ⟨.stop, t3⟩ [] rfl]
    rfl

private def cfgCanceled0 : MMT.Config DemoState 2 where
  state := .canceled
  time := t0
  start := fun _ => t0

private theorem step_cancel_active_0 :
    MMT.Step demoMMT cfg0 ⟨.cancel, t0⟩ cfgCanceled0 where
  base_step := trivial
  time_ge := le_refl t0
  time_eq := rfl
  lower_bound := by intro _ hc; cases hc
  upper_bound := by
    intro c u _ hu
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hu ⊢
      cases hu
      change t0 ≤ t0 + t3
      rw [show t0 + t3 = t3 from zero_add t3]
      exact t0_le_t3
    | inr hc1 =>
      rw [hc1] at hu
      cases hu
  start_reset := by
    intro c hen' hcond
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hen'
      exact False.elim (not_enabled_canceled_0 hen')
    | inr hc1 =>
      rw [hc1] at hcond
      cases hcond with
      | inl hnot => exact False.elim (hnot enabled_active_1)
      | inr hact => cases hact
  start_preserve := fun _ _ _ _ => rfl

private theorem step_cancel_canceled_0 :
    MMT.Step demoMMT cfgCanceled0 ⟨.cancel, t0⟩ cfgCanceled0 where
  base_step := trivial
  time_ge := le_refl t0
  time_eq := rfl
  lower_bound := by intro _ hc; cases hc
  upper_bound := by
    intro c u hen hu
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hen
      exact False.elim (not_enabled_canceled_0 hen)
    | inr hc1 =>
      rw [hc1] at hu
      cases hu
  start_reset := by
    intro c hen' hcond
    cases fin2_cases c with
    | inl hc0 =>
      rw [hc0] at hen'
      exact False.elim (not_enabled_canceled_0 hen')
    | inr hc1 =>
      rw [hc1] at hcond
      cases hcond with
      | inl hnot => exact False.elim (hnot enabled_canceled_1)
      | inr hact => cases hact
  start_preserve := fun _ _ _ _ => rfl

/-- An infinite Zeno run with infinitely many `cancel` events all at time `0`. -/
def zenoRun : MMT.InfiniteRun demoMMT where
  cfg := fun k => match k with | 0 => cfg0 | _ + 1 => cfgCanceled0
  event := fun _ => ⟨.cancel, t0⟩
  initial_ok := cfg0_initial
  step_ok := by
    intro k
    cases k with
    | zero => exact step_cancel_active_0
    | succ _ => exact step_cancel_canceled_0

/-- Infinitely many events do not suffice for infinite admissibility when time is bounded. -/
theorem zenoRun_not_admissible : ¬ zenoRun.Admissible := by
  rw [MMT.InfiniteRun.admissible_iff_not_bounded]
  intro hunbdd
  apply hunbdd
  refine ⟨t0, fun k => ?_⟩
  cases k with
  | zero => exact le_refl t0
  | succ _ => exact le_refl t0

private def selectTick (a : DemoAction) : Prop := a = .tick
private instance : DecidablePred selectTick := fun a => inferInstanceAs (Decidable (a = .tick))
private theorem selectedTickIsOutput (a : DemoAction) (h : selectTick a) :
    demoMMT.base.role a = .output := by
  change a = .tick at h
  subst a
  rfl

private def hiddenTick := MMT.hideOutputs demoMMT selectTick selectedTickIsOutput

theorem hidden_tick_still_has_deadline :
    ¬ ∃ t, MMT.Step hiddenTick cfg0 ⟨.tick, t4⟩ t := by
  rintro ⟨t, h⟩
  exact reject_past_upper_local ⟨t, (MMT.step_hideOutputs_iff _ _ _ _ _ _).mp h⟩

theorem hidden_tick_erases_only_tick :
    MMT.timedTrace hiddenTick [⟨.tick, t2⟩, ⟨.drift, t3⟩] = [⟨.drift, t3⟩] := rfl

#print axioms DistributedAlgorithms.IOA.MMT.finiteAdmissible_hideOutputs_iff
#print axioms DistributedAlgorithms.IOA.MMT.infiniteRun_hideOutputs_iff
#print axioms DistributedAlgorithms.IOA.MMT.timedTrace_hideOutputs

#print axioms DistributedAlgorithms.IOA.MMT.TimedExecution.untimed
#print axioms DistributedAlgorithms.IOA.MMT.untime_timedTrace
#print axioms DistributedAlgorithms.IOA.MMT.Step.next_lower_after_self
#print axioms DistributedAlgorithms.IOA.MMT.finiteAdmissible_iff_all_enabled_unbounded
#print axioms DistributedAlgorithms.IOA.MMT.finiteAdmissible_iff_unbounded_idling
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.admissible_iff_not_bounded
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.admissible_iff_events_divergent
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.admissible_iff_eventually_gt
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.start_persist
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.eventually_fires_of_continuously_enabled
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.eventually_fires_or_disabled

private def notifierRole : DemoAction → IOA.Role
  | .cancel => .output
  | _ => .absent

private def notifierBase : IOA.Automaton Unit DemoAction where
  role := notifierRole
  initial := fun _ => True
  step := fun _ a _ => a = .cancel
  initialized := ⟨(), trivial⟩
  step_labeled := by
    intro s a t ha
    subst a
    decide
  input_enabled := by
    intro s a ha
    cases a <;> cases ha

private def notifyTask : Fin 1 := 0

private def notifier : MMT.Automaton Unit DemoAction 1 where
  base := notifierBase
  task := fun a => if a = .cancel then some notifyTask else none
  task_local := by
    intro a
    cases a <;> simp [notifierBase, notifierRole]
  lower := fun _ => t0
  upper := fun _ => some t1
  lower_nonneg := fun _ => le_refl t0
  upper_pos := by
    intro _ u hu
    cases hu
    exact t0_lt_t1
  lower_le_upper := by
    intro _ u hu
    cases hu
    exact t0_le_t1

private theorem notifyCompatible : IOA.Compatible demoMMT.base notifier.base := by
  intro a
  cases a <;> simp [demoMMT, demoIOA, demoRole, notifier, notifierBase, notifierRole]

private def notifierInitial := MMT.Config.mkInitial () 1
private def notifierAtOne : MMT.Config Unit 1 := ⟨(), t1, fun _ => t1⟩

private theorem notifyAtOne : MMT.Step notifier notifierInitial ⟨.cancel, t1⟩ notifierAtOne where
  base_step := rfl
  time_ge := t0_le_t1
  time_eq := rfl
  lower_bound := by
    intro c h
    change (0 : Real) + 0 ≤ t1
    simpa only [zero_add, t0] using t0_le_t1
  upper_bound := by
    intro c u hen hu
    cases hu
    change t1 ≤ 0 + t1
    rw [zero_add]
  start_reset := fun _ _ _ => rfl
  start_preserve := by
    intro c hen _ h
    have hc : c = notifyTask := Subsingleton.elim _ _
    subst c
    exact False.elim (h rfl)

private theorem notifier_enabled : MMT.taskEnabled notifier () notifyTask :=
  ⟨.cancel, (), rfl, rfl⟩

private def network := MMT.product demoMMT notifier notifyCompatible
private def networkInitial := MMT.Config.pair cfg0 notifierInitial

theorem synchronized_cancel_at_deadline :
    MMT.Step network networkInitial ⟨.cancel, t1⟩ (MMT.Config.pair cfgCanceled notifierAtOne) :=
  MMT.Step.pair notifyCompatible rfl (by decide)
    (MMT.ParticipatesTimed.of_step step_cancel_t1)
    (MMT.ParticipatesTimed.of_step notifyAtOne)

theorem reject_tick_after_nonparticipant_deadline :
    ¬ ∃ t, MMT.Step network networkInitial ⟨.tick, t2⟩ t := by
  rintro ⟨t, h⟩
  have hwait := (MMT.Step.projRight h).idle_of_absent (show notifier.base.role .tick = .absent from rfl)
  have htime := hwait.upper_bound notifyTask t1 notifier_enabled rfl
  change t2 ≤ (0 : Real) + t1 at htime
  rw [zero_add] at htime
  exact (not_le_of_gt t1_lt_t2) htime

theorem product_cannot_stop_with_notifier_pending :
    ¬ MMT.FiniteAdmissible network networkInitial [] networkInitial := by
  intro h
  apply h.2
  exact (MMT.hasEnabledFiniteTask_iff demoMMT notifier notifyCompatible _).mpr
    (Or.inr ⟨notifyTask, t1, notifier_enabled, rfl⟩)

theorem right_trace_retains_shared_time :
    (MMT.timedTrace network [⟨.cancel, t1⟩, ⟨.tick, t2⟩]).filter
      (fun e => IOA.external notifier.base e.action) = [⟨.cancel, t1⟩] := rfl

#print axioms DistributedAlgorithms.IOA.MMT.product_task_unique_owner
#print axioms DistributedAlgorithms.IOA.MMT.taskEnabled_left_iff
#print axioms DistributedAlgorithms.IOA.MMT.taskEnabled_right_iff
#print axioms DistributedAlgorithms.IOA.MMT.step_iff
#print axioms DistributedAlgorithms.IOA.MMT.timedExecution_iff
#print axioms DistributedAlgorithms.IOA.MMT.finiteAdmissible_iff
#print axioms DistributedAlgorithms.IOA.MMT.timedTrace_project_left
#print axioms DistributedAlgorithms.IOA.MMT.timedTrace_project_right
#print axioms DistributedAlgorithms.IOA.MMT.FiniteAdmissible.project_local_left
#print axioms DistributedAlgorithms.IOA.MMT.FiniteAdmissible.project_local_right
#print axioms DistributedAlgorithms.IOA.MMT.admissible_infiniteRun_schedule_iff
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.project_local_left
#print axioms DistributedAlgorithms.IOA.MMT.InfiniteRun.project_local_right

private noncomputable def clockAt (t : Real) := MMTGeneralTimed.idleState demoMMT cfg0 t

private theorem initialLast : (clockAt t0).last task0 = some (t0 + t3) :=
  MMTGeneralTimed.encodeConfig_last_enabled demoMMT cfg0 enabled_active_0

theorem translated_reject_delay_past_deadline :
    ¬ ∃ endpoint, MMTGeneralTimed.DelayStep demoMMT (clockAt t0) t4 endpoint := by
  rintro ⟨endpoint, wait⟩
  have bound := wait.last_guard task0 (t0 + t3) initialLast
  change t0 + t4 ≤ t0 + t3 at bound
  linarith only [bound, t3_lt_t4]

theorem translated_reject_first_early :
    ¬ ∃ endpoint, MMTGeneralTimed.DiscreteStep demoMMT (clockAt t1) .tick endpoint := by
  rintro ⟨endpoint, fire⟩
  have guard := fire.first_guard task0 rfl
  change (MMTGeneralTimed.encodeConfig demoMMT cfg0).first task0 ≤ t1 at guard
  rw [MMTGeneralTimed.encodeConfig_first_enabled demoMMT cfg0 enabled_active_0] at guard
  change t0 + t2 ≤ t1 at guard
  rw [show t0 = 0 from rfl, zero_add] at guard
  exact (not_le.mpr t1_lt_t2) guard

theorem translated_accept_deadline :
    GeneralTimed.FiniteRun (MMTGeneralTimed.toGeneralTimed demoMMT) (clockAt t0)
      (MMTGeneralTimed.liftEvents 0 [⟨.tick, t3⟩])
      (MMTGeneralTimed.encodeConfig demoMMT (cfgAfterTick t3)) :=
  MMTGeneralTimed.mmt_to_gta_finiteRun ⟨cfg0_initial, .single admit_upper_boundary⟩

theorem translated_reject_early_second_action
    {start finish : MMTGeneralTimed.ClockState DemoState 2}
    {events : List (GeneralTimed.Event DemoAction)}
    (run : GeneralTimed.FiniteRun (MMTGeneralTimed.toGeneralTimed demoMMT) start events finish)
    (initial : start = clockAt t0) :
    MMTGeneralTimed.extractTimedActions 0 events ≠ [⟨.tick, t2⟩, ⟨.tick, t3⟩] := by
  intro extracted
  have wellTimed := MMTGeneralTimed.InitialState.wellTimed run.1
  have recovered := MMTGeneralTimed.gta_to_mmt_execution wellTimed run.2
  rw [initial] at recovered
  obtain ⟨_, execution, _⟩ := recovered
  change MMT.TimedExecution demoMMT (MMTGeneralTimed.decodeConfig demoMMT (clockAt t0))
    (MMTGeneralTimed.extractTimedActions 0 events) _ at execution
  rw [extracted] at execution
  have startMatch : MMTGeneralTimed.decodeConfig demoMMT (clockAt t0) = cfg0 := by
    apply congrArg (fun start => MMT.Config.mk DemoState.active t0 start)
    funext c
    cases fin2_cases c with
    | inl hc =>
      subst c
      change (MMTGeneralTimed.encodeConfig demoMMT cfg0).first task0 - demoMMT.lower task0 = t0
      rw [MMTGeneralTimed.encodeConfig_first_enabled demoMMT cfg0 enabled_active_0, add_sub_cancel_right]
      rfl
    | inr hc =>
      subst c
      change (MMTGeneralTimed.encodeConfig demoMMT cfg0).first task1 - demoMMT.lower task1 = t0
      rw [MMTGeneralTimed.encodeConfig_first_enabled demoMMT cfg0 enabled_active_1, add_sub_cancel_right]
      rfl
  rw [startMatch] at execution
  cases execution with
  | cons first rest =>
    cases rest with
    | cons second _ => exact reject_early_second_action ⟨_, _, first, second⟩

theorem translated_cancel_allows_unbounded_idle :
    ∀ t : Real, t1 ≤ t → ∃ finish,
      MMTGeneralTimed.SameEpisodeIdle demoMMT cfgCanceled finish ∧ finish.now = t :=
  (MMTGeneralTimed.finiteAdmissible_iff_unbounded_sameEpisodeIdle
    unbounded_enabled_admissible.2.1).mp unbounded_enabled_admissible.2

theorem translated_enabled_prevents_unbounded_idle :
    ¬ ∀ t : Real, t0 ≤ t → ∃ finish,
      MMTGeneralTimed.SameEpisodeIdle demoMMT cfg0 finish ∧ finish.now = t := by
  intro idle
  exact finite_enabled_not_admissible.2
    ((MMTGeneralTimed.finiteAdmissible_iff_unbounded_sameEpisodeIdle
      finite_enabled_not_admissible.1).mpr idle)

theorem translated_extract_splits_and_keeps_equal_time_order :
    MMTGeneralTimed.extractTimedActions 0
      [.wait t1, .wait t1, .act DemoAction.cancel, .act .drift, .wait t3] =
      [⟨.cancel, t2⟩, ⟨.drift, t2⟩] := by
  simp [MMTGeneralTimed.extractTimedActions, t1, t2]

theorem translated_cancel_has_divergent_wait_only_tail :
    ∃ r : GeneralTimed.InfiniteRun (MMTGeneralTimed.toGeneralTimed demoMMT),
      r.Admissible ∧
      ∀ k, r.event ((MMTGeneralTimed.liftEvents 0 [⟨DemoAction.cancel, t1⟩]).length + k) = .wait 1 := by
  have sumOnes (k : Nat) : MMTGeneralTimed.partialSum (fun _ => 1) k = (k : Real) := by
    induction k with
    | zero => simp [MMTGeneralTimed.partialSum]
    | succ k ih => simp [MMTGeneralTimed.partialSum, ih, Nat.cast_succ]
  have diverges (bound : Real) : ∃ k, bound < MMTGeneralTimed.partialSum (fun _ => 1) k := by
    obtain ⟨k, hk⟩ := exists_nat_gt bound
    exact ⟨k, by rwa [sumOnes]⟩
  obtain ⟨r, admissible, _, _, tail, _⟩ :=
    MMTGeneralTimed.finiteAdmissible_to_admissible_waitOnly_infiniteRun
      unbounded_enabled_admissible.2 (fun _ => 1) (fun _ => zero_lt_one) diverges
  exact ⟨r, admissible, tail⟩

#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.toGeneralTimed
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.step_iff_stepEvents
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.mmt_to_gta_finiteRun
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.gta_to_mmt_finiteRun
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.finite_correspondence
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.observe_eq_timedTrace
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.finiteAdmissible_iff_unbounded_sameEpisodeIdle
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.finiteAdmissible_to_admissible_waitOnly_infiniteRun
#print axioms DistributedAlgorithms.IOA.MMTGeneralTimed.admissible_waitOnly_tail_to_finiteAdmissible

end MMTChecks

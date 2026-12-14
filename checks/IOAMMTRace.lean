import DistributedAlgorithms.IOA.MMTRace
import Mathlib.Tactic.NormNum

/-! Concrete controls for the two-task race and its shared main clock. -/

namespace MMTRaceChecks

open DistributedAlgorithms.IOA
open MMT MMTRace

private def params : Params :=
  ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩

private abbrev race := raceAutomaton params

private def before : Config State 2 := Config.mkInitial initState 2
private def afterSet : Config State 2 := ⟨⟨0, true, false⟩, 0, fun _ => 0⟩
private def finished : Config State 2 := ⟨⟨0, true, true⟩, 1, fun _ => 0⟩

private theorem taskCases (c : Fin 2) : c = mainTask ∨ c = setTask := by
  have h : c.val = 0 ∨ c.val = 1 := by omega
  exact h.imp (fun hc => Fin.ext hc) (fun hc => Fin.ext hc)

private theorem setNow : Step race before ⟨.set, 0⟩ afterSet := by
  refine ⟨RaceStep.set initState rfl, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro c h
    have hc : setTask = c := Option.some.inj h
    subst c
    simp [before, Config.mkInitial, raceAutomaton, taskLower, setTask]
  · intro c u _ hu
    rcases taskCases c with rfl | rfl
    · have h : (2 : Real) = u := Option.some.inj hu
      subst u
      norm_num [before, Config.mkInitial]
    · have h : (1 : Real) = u := Option.some.inj hu
      subst u
      norm_num [before, Config.mkInitial]
  · intros
    rfl
  · intros
    rfl

private theorem setDisabled (cfg : Config State 2) (hf : cfg.state.flag = true) :
    ¬ taskEnabled race cfg.state setTask := by
  rintro ⟨act, _, htask, hstep⟩
  cases act with
  | increment => exact some_mainTask_ne_setTask htask
  | decrement => exact some_mainTask_ne_setTask htask
  | report => exact some_mainTask_ne_setTask htask
  | set => have hg := (RaceStep.inv_set hstep).1
           simp [hf] at hg

private theorem reportNow : Step race afterSet ⟨.report, 1⟩ finished := by
  refine ⟨RaceStep.report afterSet.state rfl rfl rfl, by norm_num [afterSet], rfl, ?_, ?_, ?_, ?_⟩
  · intro c h
    have hc : mainTask = c := Option.some.inj h
    subst c
    norm_num [afterSet, raceAutomaton, taskLower, mainTask, params]
  · intro c u hen hu
    rcases taskCases c with rfl | rfl
    · have h : (2 : Real) = u := Option.some.inj hu
      subst u
      norm_num [afterSet]
    · exact (setDisabled afterSet rfl hen).elim
  · rintro c ⟨_, _, _, hstep⟩ _
    exact (no_step_of_reported hstep rfl rfl rfl).elim
  · rintro c _ ⟨_, _, _, hstep⟩ _
    exact (no_step_of_reported hstep rfl rfl rfl).elim

-- A zero-time interrupt and a report at the earliest main-task time are admissible.
example : FiniteAdmissible race before [⟨.set, 0⟩, ⟨.report, 1⟩] finished := by
  refine ⟨⟨initial_mkInitial race rfl, .cons setNow (TimedExecution.single reportNow)⟩, ?_⟩
  rintro ⟨_, _, ⟨_, _, _, hstep⟩, _⟩
  exact no_step_of_reported hstep rfl rfl rfl

-- A fast increment violates the main lower bound.
example (cfg : Config State 2) : ¬ Step race before ⟨.increment, 0⟩ cfg := by
  intro h
  have lower := h.lower_bound mainTask rfl
  norm_num [before, Config.mkInitial, raceAutomaton, taskLower, mainTask, params] at lower

-- A time allowed by the main task can already be too late for the interrupt.
example (cfg : Config State 2) : ¬ Step race before ⟨.set, 2⟩ cfg := by
  intro h
  have upper := h.upper_bound_self (c := setTask) (u := 1) rfl rfl
  norm_num [before, Config.mkInitial] at upper

-- Moving the main start ahead during set changes its timing episode illegally.
example (cfg : Config State 2) (h : Step race before ⟨.set, 1⟩ cfg) :
    cfg.start mainTask ≠ 1 := by
  rw [step_set_preserves_main_start params h rfl rfl]
  norm_num [before, Config.mkInitial]

-- The still-enabled report task rules out stopping after the interrupt.
example : ¬ FiniteAdmissible race before [⟨.set, 0⟩] afterSet := by
  intro h
  exact h.2 ⟨mainTask, 2, taskEnabled_main_of_flag_true_not_reported params rfl rfl, rfl⟩

#print axioms reportEvents_eq_timedTrace
#print axioms step_set_preserves_main_start
#print axioms finiteRun_report_at_most_once
#print axioms finiteRun_report_time_le_deadline
#print axioms finiteAdmissible_report_exact_once_bounded
#print axioms no_admissible_infinite_run

end MMTRaceChecks

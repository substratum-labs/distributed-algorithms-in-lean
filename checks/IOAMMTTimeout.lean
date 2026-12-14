import DistributedAlgorithms.IOA.MMTTimeout
import Mathlib.Tactic.NormNum

/-! Timing and cancellation controls for the one-shot MMT timeout receiver. -/
namespace MMTTimeoutChecks

open DistributedAlgorithms.IOA
open MMT MMT.Timeout

private def params : Params :=
  ⟨2, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩

private abbrev timer := automaton Unit params

private def cfg (count : Nat) (status : Status) (t : Real) : Config State 2 :=
  ⟨⟨count, status⟩, t, fun _ => t⟩

private def event (act : Action Unit) (t : Real) : TimedAction (Action Unit) :=
  ⟨act, t⟩

private theorem task_cases (c : Fin 2) : c = decTask ∨ c = timeoutTask := by
  have h : c.val = 0 ∨ c.val = 1 := by omega
  exact h.imp (fun hc => Fin.ext hc) (fun hc => Fin.ext hc)

private theorem pending_dec {c : Fin 2} (n : Nat)
    (hen : taskEnabled timer ⟨n + 1, .active⟩ c) : c = decTask := by
  rcases task_cases c with rfl | rfl
  · rfl
  · have h := ((taskEnabled_timeout_iff Unit params ⟨n + 1, .active⟩).mp hen).2
    change n + 1 = 0 at h
    omega

private theorem pending_timeout {c : Fin 2}
    (hen : taskEnabled timer ⟨0, .active⟩ c) : c = timeoutTask := by
  rcases task_cases c with rfl | rfl
  · exact (Nat.lt_irrefl 0 ((taskEnabled_dec_iff Unit params ⟨0, .active⟩).mp hen).2).elim
  · rfl

private theorem dec_step (n : Nat) {s t : Real} (early : s + 1 ≤ t)
    (late : t ≤ s + 2) :
    Step timer (cfg (n + 1) .active s) (event .decrement t) (cfg n .active t) := by
  refine ⟨Trans.decrement n, le_trans (le_add_of_nonneg_right (by norm_num)) early,
    rfl, ?_, ?_, by intros; rfl, ?_⟩
  · intro c htask
    have heq : decTask = c := Option.some.inj htask
    subst c
    exact early
  · intro c u hen hu
    have hc := pending_dec n hen
    subst c
    cases hu
    exact late
  · intro c hen _ hnot
    exact (hnot (congrArg some (pending_dec n hen)).symm).elim

private theorem timeout_step {s t : Real} (early : s ≤ t) (late : t ≤ s + 3) :
    Step timer (cfg 0 .active s) (event .timeout t) (cfg 0 .done t) := by
  refine ⟨Trans.timeout, early, rfl, ?_, ?_, by intros; rfl, ?_⟩
  · intro c htask
    have heq : timeoutTask = c := Option.some.inj htask
    subst c
    simpa [timer, automaton, cfg, event, lowerBound, timeoutTask] using early
  · intro c u hen hu
    have hc := pending_timeout hen
    subst c
    cases hu
    exact late
  · intro c hen _ hnot
    exact (hnot (congrArg some (pending_timeout hen)).symm).elim

private theorem initial : Initial timer (cfg 2 .active 0) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem complete {s t u : Real}
    (first : Step timer (cfg 2 .active 0) (event .decrement s) (cfg 1 .active s))
    (second : Step timer (cfg 1 .active s) (event .decrement t) (cfg 0 .active t))
    (last : Step timer (cfg 0 .active t) (event .timeout u) (cfg 0 .done u)) :
    FiniteAdmissible timer (cfg 2 .active 0)
      [event .decrement s, event .decrement t, event .timeout u] (cfg 0 .done u) := by
  refine ⟨⟨initial, .cons first (.cons second (TimedExecution.single last))⟩, ?_⟩
  intro h
  have hactive := (hasEnabledFiniteTask_iff_active Unit params _).mp h
  cases hactive

-- Both endpoints of the closed interval [2, 7] are possible.
example : FiniteAdmissible timer (cfg 2 .active 0)
    [event .decrement 1, event .decrement 2, event .timeout 2] (cfg 0 .done 2) :=
  complete (dec_step 1 (by norm_num) (by norm_num))
    (dec_step 0 (by norm_num) (by norm_num)) (timeout_step (by norm_num) (by norm_num))

example : FiniteAdmissible timer (cfg 2 .active 0)
    [event .decrement 2, event .decrement 4, event .timeout 7] (cfg 0 .done 7) :=
  complete (dec_step 1 (by norm_num) (by norm_num))
    (dec_step 0 (by norm_num) (by norm_num)) (timeout_step (by norm_num) (by norm_num))

-- The second decrement cannot reuse the first decrement's episode.
example : ¬ Step timer (cfg 1 .active 1) (event .decrement 1) (cfg 0 .active 1) := by
  intro h
  have tooSoon : (1 : Real) + 1 ≤ 1 := h.lower_bound decTask rfl
  norm_num at tooSoon

example : ¬ Step timer (cfg 0 .active 4) (event .timeout 8) (cfg 0 .done 8) := by
  intro h
  have tooLate : (8 : Real) ≤ 4 + 3 := h.upper_bound_self rfl rfl
  norm_num at tooLate

-- Receipt cancels even when the counter is already zero.
example : Step timer (cfg 0 .active 2) (event (.receive ()) 2) (cfg 0 .disabled 2) := by
  refine ⟨Trans.receive_active () 0, le_rfl, rfl, ?_, ?_, by intros; rfl, by intros; rfl⟩
  · intro c h
    change (none : Option (Fin 2)) = some c at h
    cases h
  · intro c u hen hu
    have hc := pending_timeout hen
    subst c
    cases hu
    change (2 : Real) ≤ 2 + 3
    norm_num

example : ¬ Step timer (cfg 0 .disabled 2) (event .timeout 2) (cfg 0 .done 2) := by
  intro h
  have invalid : Trans (Msg := Unit) ⟨0, .disabled⟩ .timeout ⟨0, .done⟩ := h.base_step
  cases invalid

example : ¬ FiniteAdmissible timer (cfg 2 .active 0) [] (cfg 2 .active 0) := by
  intro h
  exact h.2 ((hasEnabledFiniteTask_iff_active Unit params _).mpr rfl)

end MMTTimeoutChecks

open DistributedAlgorithms.IOA.MMT.Timeout
#print axioms activeInv_step
#print axioms timeout_bounds_and_prefix
#print axioms receive_before_timeout_disables
#print axioms finiteAdmissible_progress_no_receive
#print axioms infiniteRun_timeout_bounds_and_prefix
#print axioms infiniteRun_timeout_of_no_receive_before_deadline

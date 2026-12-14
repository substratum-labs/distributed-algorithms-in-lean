import DistributedAlgorithms.SharedMemory.FischerCountedLift

open DistributedAlgorithms.SharedMemory
open Fischer (Params State CoreState PC Event pureStep)

private def fixedSchedule : Params := ⟨1, 1, 2, by norm_num, by norm_num, by decide⟩

private def controlEvent : ℕ → Event 1
  | 0 => .proc 0
  | 1 => .tick 1
  | 2 => .proc 0
  | 3 => .tick 2
  | 4 => .proc 0
  | 5 => .tick 4
  | 6 => .proc 0
  | 7 => .tick 5
  | 8 => .proc 0
  | m + 9 => .tick (6 + (m : ℝ))

private def controlState : ℕ → State 1
  | 0 => State.init 1
  | m + 1 =>
    let s := controlState m
    match controlEvent m with
    | .tick t => { s with now := t }
    | .proc i =>
      { core := pureStep 1 s.core i, now := s.now, last := Function.update s.last i s.now }

private lemma control_now_tail (m : ℕ) :
    (controlState (m + 10)).now = 6 + (m : ℝ) := rfl

private lemma control_crit_tail (m : ℕ) :
    (controlState (m + 9)).core.pc 0 = .crit := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private def controlExec : FischerTimedCheck.Exec fixedSchedule 1 where
  state := controlState
  event := controlEvent
  init_eq := rfl
  step_valid m := by
    by_cases h : m < 9
    · interval_cases m <;>
        first
        | apply FischerTimedCheck.Step.proc
          intro controlled
          first
          | exact False.elim controlled
          | norm_num [controlState, controlEvent, fixedSchedule, Fischer.State.init,
              Fischer.CoreState.init, pureStep]
        | apply FischerTimedCheck.Step.tick
          · norm_num [controlState, controlEvent, Fischer.State.init]
          · intro j _
            fin_cases j
            norm_num [controlState, controlEvent, fixedSchedule, Fischer.State.init,
              Fischer.CoreState.init, pureStep]
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
      apply FischerTimedCheck.Step.tick
      · cases m with
        | zero => norm_num [controlState, controlEvent, Fischer.State.init]
        | succ m =>
          change (controlState (m + 10)).now ≤ 6 + ((m + 1 : ℕ) : ℝ)
          rw [control_now_tail]
          push_cast
          linarith
      · intro j hj
        fin_cases j
        change ((controlState (m + 9)).core.pc 0).isControlled at hj
        rw [control_crit_tail] at hj
        exact False.elim hj
  time_diverges T := by
    obtain ⟨m, hm⟩ := exists_nat_gt T
    exact ⟨m + 10, by rw [control_now_tail]; linarith⟩

/-- This run has a single relative gap of length two between the write and check. -/
private theorem control_middle : (controlExec.state 5).now = 2 ∧
    (controlExec.state 6).now = 4 ∧ (controlExec.state 5).core.pc 0 = .delay 0 :=
  ⟨rfl, rfl, rfl⟩

private def countedAfterWrite : State 1 :=
  { controlExec.state 5 with core := ⟨some 0, fun _ => .delay 1⟩ }

/-- Jumping directly to the timed-check instant misses a counted deadline. -/
theorem no_single_tick_over_counted_gap :
    ¬ ∃ s, Fischer.Step fixedSchedule countedAfterWrite (.tick 4) s := by
  rintro ⟨s, hs⟩
  cases hs with
  | tick _ _ upper =>
    have h := upper (0 : Fin 1) (by trivial)
    norm_num [countedAfterWrite, controlExec, controlState, controlEvent,
      fixedSchedule, Fischer.State.init, Fischer.CoreState.init] at h

#print axioms no_single_tick_over_counted_gap

open FischerTimedCheck in
/-- The full run admits an expansion with the timed check still at time four. -/
theorem counted_gap_has_admissible_lift :
    ∃ (run : Fischer.Exec fixedSchedule 1) (embed : ℕ → ℕ),
      StrictMono embed ∧
      (run.state (embed 5)).now = 2 ∧
      (run.state (embed 6)).now = 4 ∧
      actionPrefix run.state run.event (embed 9) =
        actionPrefix controlExec.state controlExec.event 9 ∧
      visiblePrefix run.state run.event (embed 9) =
        visiblePrefix controlExec.state controlExec.event 9 := by
  obtain ⟨run, embed, _, increasing, _, times, _, actions, visible⟩ :=
    exec_lift controlExec
  exact ⟨run, embed, increasing, (times 5).trans control_middle.1,
    (times 6).trans control_middle.2.1, actions 9, visible 9⟩

#print axioms FischerTimedCheck.exec_lift
#print axioms counted_gap_has_admissible_lift

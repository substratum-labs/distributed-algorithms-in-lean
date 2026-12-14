import DistributedAlgorithms.IOA.TimedSimulation

open DistributedAlgorithms.IOA.GeneralTimed

namespace TimedSimulationChecks

/-- All positive delays are available in one model. The other allows none.
Both automata have the same visible alphabet. -/
private def clock (canWait : Bool) : Automaton Unit Unit where
  role _ := .absent
  initial _ := True
  initialized := ⟨(), trivial⟩
  discrete _ _ _ := False
  discrete_labeled h := h.elim
  delay _ d _ := canWait = true ∧ 0 < d
  delay_pos h := h.2
  delay_add h₁ h₂ := ⟨h₁.1, add_pos h₁.2 h₂.2⟩
  delay_split h hd hlt := ⟨(), ⟨h.1, hd⟩, ⟨h.1, sub_pos.mpr hlt⟩⟩

private theorem clockStep :
    Step (clock true) () (Event.wait 1) () :=
  ⟨rfl, zero_lt_one⟩

private theorem stoppedExecution {s t : Unit} {events : List (Event Unit)}
    (h : Execution (clock false) s events t) : events = [] := by
  cases h with
  | nil => rfl
  | @cons _ _ _ e _ step _ =>
      cases e with
      | act => exact False.elim step
      | wait =>
        have impossible : false = true ∧ _ := step
        exact Bool.noConfusion impossible.1

/-- Ignoring visible actions would allow matching the clock wait by an empty
fragment. The elapsed-time component rules out that match. -/
theorem clock_cannot_simulate_to_stopped :
    ¬ Nonempty (DistributedAlgorithms.IOA.TimedSimulation (clock true) (clock false)) := by
  intro ⟨sim⟩
  have run : FiniteRun (clock true) () [Event.wait 1] () :=
    ⟨trivial, .cons clockStep (.nil ())⟩
  obtain ⟨_, _, _, target, observes⟩ := sim.finiteTrace run
  rw [stoppedExecution target.2] at observes
  have time := congrArg Prod.snd observes
  norm_num [observe] at time

/-- This simulation matches each delay by two smaller delays. -/
private def splitClock :
    DistributedAlgorithms.IOA.TimedSimulation (clock true) (clock true) where
  rel _ _ := True
  input_iff _ := Iff.rfl
  output_iff _ := Iff.rfl
  init _ _ := ⟨(), trivial, trivial⟩
  step := by
    intro s t u event _ _ _ step
    cases event with
    | act => exact False.elim step
    | wait d =>
      have pos : 0 < d := step.2
      have halfPos : 0 < d / 2 := half_pos pos
      refine ⟨[Event.wait (d / 2), Event.wait (d / 2)], t,
        Execution.cons (t := ()) ⟨rfl, halfPos⟩ (.cons ⟨rfl, halfPos⟩ (.nil t)), trivial, ?_⟩
      simp only [observe, zero_add]
      rw [add_halves]

private def units : DistributedAlgorithms.IOA.GeneralTimedAdmissible.LinkedUnitExecution
    (clock true) where
  state _ := ()
  events _ := [Event.wait 1]
  initial := trivial
  exec _ := .cons clockStep (.nil ())
  endTime n := by simp [observe, Nat.cast_add]
  strict _ _ h := by simp [observe] at h

theorem split_clock_admits_same_trace :
    DistributedAlgorithms.IOA.GeneralTimedAdmissible.HasAdmissibleTrace
      (clock true) units.trace := by
  apply splitClock.admissibleTrace
  open DistributedAlgorithms.IOA.GeneralTimedAdmissible in
  exact (hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace units.trace).mpr ⟨units, rfl⟩

end TimedSimulationChecks

#print axioms DistributedAlgorithms.IOA.TimedSimulation.simulateExecution
#print axioms DistributedAlgorithms.IOA.TimedSimulation.finiteTrace
#print axioms DistributedAlgorithms.IOA.TimedSimulation.admissibleTrace
#print axioms TimedSimulationChecks.clock_cannot_simulate_to_stopped
#print axioms TimedSimulationChecks.split_clock_admits_same_trace

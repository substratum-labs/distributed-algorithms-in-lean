import DistributedAlgorithms.IOA.GeneralTimedZeno
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA.GeneralTimed (FiniteRun)
open DistributedAlgorithms.IOA.GeneralTimedZeno

private def state (now deadline : Real) : State := ⟨now, deadline⟩

-- The initial send is due immediately, so positive waiting cannot come first.
example (duration : Real) (target : State) : ¬ Delay (state 0 0) duration target := by
  rintro ⟨positive, bound, _, _⟩
  have nonpositive : duration ≤ 0 := by simpa [state] using bound
  exact (not_lt_of_ge nonpositive) positive

-- A send before the next deadline is disabled, irrespective of its target.
example (target : State) : ¬ Discrete (state (1 / 4) (1 / 2)) () target := by
  intro step
  have guard := step.1
  norm_num [state] at guard

-- A delay cannot overshoot the deadline even if its target is unconstrained.
example (target : State) : ¬ Delay (state 0 (1 / 2)) (3 / 4) target := by
  intro step
  have bound := step.2.1
  norm_num [state] at bound

-- Two positive delays can reach the deadline exactly, allowing the next send.
example : FiniteRun zenoSender (state 0 0)
    [.act (), .wait (1 / 4), .wait (1 / 4), .act ()] (state (1 / 2) (3 / 4)) := by
  have first : Discrete (state 0 0) () (state 0 (1 / 2)) := by
    norm_num [Discrete, state]
  have firstWait : Delay (state 0 (1 / 2)) (1 / 4) (state (1 / 4) (1 / 2)) := by
    norm_num [Delay, state]
  have secondWait : Delay (state (1 / 4) (1 / 2)) (1 / 4) (state (1 / 2) (1 / 2)) := by
    norm_num [Delay, state]
  have second : Discrete (state (1 / 2) (1 / 2)) () (state (1 / 2) (3 / 4)) := by
    norm_num [Discrete, state]
  exact ⟨⟨rfl, rfl⟩, .cons first (.cons firstWait (.cons secondWait (.cons second (.nil _))))⟩

#print axioms Delay.add
#print axioms Delay.split
#print axioms invariant_finiteRun
#print axioms invariant_infiniteRun
#print axioms observe_time_finiteRun
#print axioms clock_eq_elapsed
#print axioms no_admissible_run
#print axioms zenoRun
#print axioms elapsed_lt_one
#print axioms send_time
#print axioms send_time_converges
#print axioms zenoRun_observation_even
#print axioms zenoRun_observation_odd

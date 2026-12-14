import DistributedAlgorithms.IOA.GeneralTimedTrace
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.GeneralTimed

namespace GeneralTimedExecutionChecks

inductive Label where
  | shared | privateLeft | privateRight
  deriving DecidableEq

def leftRole : Label → Role
  | .shared => .output
  | .privateLeft => .internal
  | .privateRight => .absent

def rightRole : Label → Role
  | .shared => .input
  | .privateLeft => .absent
  | .privateRight => .internal

def localClock (role : Label → Role) : GeneralTimed.Automaton (ℝ × ℕ) Label where
  role := role
  initial s := s = (0, 0)
  initialized := ⟨(0, 0), rfl⟩
  discrete s a t := role a ≠ .absent ∧ t = (s.1, s.2 + 1)
  discrete_labeled h := h.1
  delay s d t := 0 < d ∧ t = (s.1 + d, s.2)
  delay_pos h := h.1
  delay_add h₁ h₂ := by
    rcases h₁ with ⟨h₁, rfl⟩
    rcases h₂ with ⟨h₂, rfl⟩
    exact ⟨add_pos h₁ h₂, Prod.ext (add_assoc _ _ _) rfl⟩
  delay_split h pos lt := by
    rcases h with ⟨_, rfl⟩
    exact ⟨_, ⟨pos, rfl⟩, ⟨sub_pos.mpr lt, Prod.ext (by dsimp; linarith) rfl⟩⟩

theorem compatible : GeneralTimed.Compatible (localClock leftRole) (localClock rightRole) := by
  intro a
  cases a <;> simp [localClock, leftRole, rightRole]

def leftSteps : List (Event Label × (ℝ × ℕ)) :=
  [(.wait 2, (2, 0)), (.act .privateLeft, (2, 1)), (.act .shared, (2, 2)),
    (.act .shared, (2, 3)), (.wait 1, (3, 3))]

def rightSteps : List (Event Label × (ℝ × ℕ)) :=
  [(.wait 1, (1, 0)), (.act .privateRight, (1, 1)), (.wait 1, (2, 1)),
    (.act .shared, (2, 2)), (.act .shared, (2, 3)), (.wait 1, (3, 3))]

def visibleSteps : List (Label × ℝ) := [(.shared, 2), (.shared, 2)]

open GeneralTimedTrace

private theorem leftPath :
    ExecutionPath (localClock leftRole) (0, 0) leftSteps (3, 3) := by
  unfold leftSteps
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.nil _)))))
  all_goals norm_num [GeneralTimed.Step, localClock, leftRole]

private theorem rightPath :
    ExecutionPath (localClock rightRole) (0, 0) rightSteps (3, 3) := by
  unfold rightSteps
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.nil _))))))
  all_goals norm_num [GeneralTimed.Step, localClock, rightRole]

example : ∃ steps : List (Event Label × ((ℝ × ℕ) × (ℝ × ℕ))),
    ExecutionPath (GeneralTimed.product _ _ compatible) ((0, 0), (0, 0)) steps ((3, 3), (3, 3)) ∧
    observe (GeneralTimed.product _ _ compatible).role 0 (pathEvents steps) = (visibleSteps, 3) ∧
    PathRefines (localClock leftRole) (0, 0) (projectPathLeft steps) leftSteps ∧
    PathRefines (localClock rightRole) (0, 0) (projectPathRight steps) rightSteps := by
  have ordered : TimedOrdered visibleSteps := by
    unfold TimedOrdered visibleSteps
    simp
  have leftObs : observe leftRole 0 (pathEvents leftSteps) = (visibleSteps, 3) := by
    norm_num [observe, visible, leftSteps, pathEvents, leftRole, visibleSteps]
  have rightObs : observe rightRole 0 (pathEvents rightSteps) = (visibleSteps, 3) := by
    norm_num [observe, visible, rightSteps, pathEvents, rightRole, visibleSteps]
  have leftProj : projectTimedTrace leftRole visibleSteps = visibleSteps := rfl
  have rightProj : projectTimedTrace rightRole visibleSteps = visibleSteps := rfl
  have present : ∀ entry ∈ visibleSteps,
      visible (GeneralTimed.product _ _ compatible).role entry.1 = true := by
    intro entry hm
    have h : entry = (.shared, 2) := by simpa [visibleSteps] using hm
    rw [h]
    rfl
  have h := paste_timed_execution_path compatible leftPath rightPath 0 visibleSteps ordered present
    (show projectTimedTrace leftRole visibleSteps = (observe leftRole 0 (pathEvents leftSteps)).1 by
      rw [leftProj, leftObs])
    (show projectTimedTrace rightRole visibleSteps = (observe rightRole 0 (pathEvents rightSteps)).1 by
      rw [rightProj, rightObs])
    (show (observe leftRole 0 (pathEvents leftSteps)).2 = (observe rightRole 0 (pathEvents rightSteps)).2 by
      rw [leftObs, rightObs])
  simpa only [localClock, leftObs] using h

-- An absent action cannot change the component state.
example : ¬ PathRefines (localClock leftRole) (0, 0) [(.act .privateRight, (0, 1))] [] := by
  intro h
  cases h

-- The private action is invisible but cannot be erased.
example : ¬ PathRefines (localClock leftRole) (0, 0) [] [(.act .privateLeft, (0, 1))] := by
  intro h
  cases h

-- Two distinct waits must retain their shared boundary, even with the same total delay.
example (d e f : ℝ) (s u t : ℝ × ℕ) :
    ¬ PathRefines (localClock leftRole) s [(.wait d, t)] [(.wait e, u), (.wait f, t)] := by
  intro h
  cases h with
  | waitExact _ rest => cases rest
  | waitSplit _ _ rest => cases rest

end GeneralTimedExecutionChecks

#print axioms DistributedAlgorithms.IOA.GeneralTimedTrace.paste_timed_execution_path
#print axioms DistributedAlgorithms.IOA.GeneralTimedTrace.paste_finite_run_path
#print axioms DistributedAlgorithms.IOA.GeneralTimedTrace.paste_timed_observation
#print axioms DistributedAlgorithms.IOA.GeneralTimed.ExecutionPath.ofExecution
#print axioms DistributedAlgorithms.IOA.GeneralTimed.ExecutionPath.toExecution
#print axioms DistributedAlgorithms.IOA.GeneralTimed.PathRefines.observe_eq
#print axioms DistributedAlgorithms.IOA.GeneralTimed.PathRefines.pathEnd_eq

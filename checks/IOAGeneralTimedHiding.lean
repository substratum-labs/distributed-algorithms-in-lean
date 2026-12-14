import DistributedAlgorithms.IOA.GeneralTimedHiding
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.GeneralTimed

namespace GeneralTimedHidingChecks

inductive Action where
  | privateOutput | publicOutput | input | local
  deriving DecidableEq

def role : Action → Role
  | .privateOutput | .publicOutput => .output
  | .input => .input
  | .local => .internal

def clock : GeneralTimed.Automaton Unit Action where
  role := role
  initial _ := True
  initialized := ⟨(), trivial⟩
  discrete _ _ _ := True
  discrete_labeled := by
    intro _ a _ _
    cases a <;> decide
  delay _ d _ := 0 < d
  delay_pos h := h
  delay_add := add_pos
  delay_split _ h lt := ⟨(), h, sub_pos.mpr lt⟩

def hidden := hideOutputs clock (· = Action.privateOutput) (by
  intro a h
  subst a
  rfl)

example :
    ¬ (∀ a, a = Action.input → clock.role a = .output) := by
  intro h
  have bad := h .input rfl
  change Role.input = Role.output at bad
  cases bad

example : hidden.role .privateOutput = .internal ∧
    hidden.role .publicOutput = .output ∧ hidden.role .input = .input := by
  decide

example : Step hidden () (.act .privateOutput) () := trivial

example : ¬ Step hidden () (.wait 0) () := by
  change ¬ 0 < (0 : ℝ)
  exact lt_irrefl 0

def schedule : List (Event Action) :=
  [.wait 1, .act .publicOutput, .act .privateOutput, .act .input, .act .publicOutput,
    .act .local, .wait 2]

example : observe hidden.role 0 schedule =
    ([(.publicOutput, (1 : ℝ)), (.input, 1), (.publicOutput, 1)], 3) := by
  norm_num [observe, visible, schedule, hidden, hideOutputs, clock, role]

example : observe hidden.role 0 schedule ≠
    ([(.publicOutput, (1 : ℝ)), (.privateOutput, 1), (.input, 1), (.publicOutput, 1)], 3) := by
  norm_num [observe, visible, schedule, hidden, hideOutputs, clock, role]

open GeneralTimedAdmissible

def repeated : LinkedUnitExecution clock where
  state _ := ()
  events _ := [.act .privateOutput, .act .publicOutput, .wait 1]
  initial := trivial
  exec _ := .cons (t := ()) trivial (.cons (t := ()) trivial (.cons (by change 0 < (1 : ℝ); norm_num) (.nil _)))
  endTime n := by
    simp [observe, visible, clock, role, Nat.cast_succ]
  strict n entry h := by
    simp [observe, visible, clock, role] at h
    rcases h with h | h <;>
      rw [h, Nat.cast_succ] <;> change (n : ℝ) < (n : ℝ) + 1 <;> linarith

def publicTrace : UnitTimedTrace Action := fun n => [(.publicOutput, (n : ℝ))]

theorem repeated_admissible : HasAdmissibleTrace clock repeated.trace :=
  (hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace _).mpr ⟨repeated, rfl⟩

private theorem selectedOutput (a : Action) (h : a = .privateOutput) :
    clock.role a = .output := by
  subst a
  rfl

example : HasAdmissibleTrace hidden publicTrace := by
  apply (hasAdmissibleTrace_hideOutputs_iff clock _ selectedOutput _).mpr
  refine ⟨repeated.trace, repeated_admissible, ?_⟩
  funext n
  simp [publicTrace, LinkedUnitExecution.trace, repeated, observe, visible, clock, role]

example : ¬ HasAdmissibleTrace hidden repeated.trace := by
  intro run
  obtain ⟨α, _, h⟩ := (hasAdmissibleTrace_hideOutputs_iff clock _ selectedOutput _).mp run
  have mem : (Action.privateOutput, (0 : ℝ)) ∈ repeated.trace 0 := by
    simp [LinkedUnitExecution.trace, repeated, observe, visible, clock, role]
  rw [congrFun h 0] at mem
  have retained := (List.mem_filter.mp mem).2
  simp at retained

#print axioms hideOutputs
#print axioms execution_hideOutputs_iff
#print axioms finiteRun_hideOutputs_iff
#print axioms observe_hideOutputs
#print axioms hasAdmissibleTrace_hideOutputs_iff

end GeneralTimedHidingChecks

import DistributedAlgorithms.IOA.GeneralTimedTrace
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.GeneralTimed

namespace GeneralTimedChecks

def clock (limit : ℝ) (role : Bool → Role) : GeneralTimed.Automaton ℝ Bool where
  role := role
  initial s := s = 0
  initialized := ⟨0, rfl⟩
  discrete s a t := role a ≠ .absent ∧ t = s
  discrete_labeled h := h.1
  delay s d t := 0 < d ∧ t = s + d ∧ t ≤ limit
  delay_pos h := h.1
  delay_add h₁ h₂ := ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2.1, h₂.2.1], h₂.2.2⟩
  delay_split h pos lt :=
    ⟨_, ⟨pos, rfl, by linarith [h.2.1, h.2.2]⟩,
        ⟨by linarith, by linarith [h.2.1], h.2.2⟩⟩

def role (a : Bool) : Role := if a then .output else .internal

example : GeneralTimed.FiniteRun (clock 2 role) 0 [.wait 2, .act true] 2 := by
  refine ⟨rfl, .cons (t := 2) ?_ (.cons ?_ (.nil _))⟩
  · change 0 < (2 : ℝ) ∧ 2 = 0 + 2 ∧ (2 : ℝ) ≤ 2
    norm_num
  · exact ⟨by decide, rfl⟩

example : ¬ GeneralTimed.Step (clock 2 role) 0 (.wait 0) 0 := by
  intro h
  exact (lt_irrefl (0 : ℝ)) h.1

example : ¬ GeneralTimed.Step (clock 2 role) 0 (.wait 3) 3 := by
  intro h
  have hlim : (3 : ℝ) ≤ 2 := h.2.2
  norm_num at hlim

example : observe role 0 [.act false, .wait 1, .act true, .wait 1] =
    ([(true, (1 : ℝ))], 2) := by
  norm_num [observe, visible, role]

example : observe role 0 [.wait 2] = ([], 2) := by
  norm_num [observe]

example : observe role 0 [.act true, .wait 2] ≠ observe role 0 [.wait 2, .act true] := by
  norm_num [observe, visible, role]

def silent : Bool → Role := fun _ => .absent

theorem compatible : GeneralTimed.Compatible (clock 2 role) (clock 1 silent) := by
  intro a
  cases a <;> simp [clock, role, silent]

example : ¬ GeneralTimed.Step (GeneralTimed.product (clock 2 role) (clock 1 silent) compatible)
    (0, 0) (.wait 2) (2, 2) := by
  intro h
  have hlim : (2 : ℝ) ≤ 1 := h.2.2.2
  norm_num at hlim

example : GeneralTimed.Step (GeneralTimed.product (clock 2 role) (clock 1 silent) compatible)
    (0, 0) (.act true) (0, 0) := by
  exact ⟨by decide, ⟨by decide, rfl⟩, rfl⟩

example : GeneralTimed.project (clock 1 silent) [.act true, .wait 1] = [.wait 1] := rfl

example : GeneralTimed.Execution
    (GeneralTimed.product (clock 2 role) (clock 1 silent) compatible)
    (0, 0) [.wait 1, .act true] (1, 1) := by
  apply paste compatible
  · intro a h
    simp at h
    subst a
    decide
  · refine .cons (t := 1) ?_ (.cons ?_ (.nil _))
    · change 0 < (1 : ℝ) ∧ 1 = 0 + 1 ∧ (1 : ℝ) ≤ 2
      norm_num
    · exact ⟨by decide, rfl⟩
  · refine .cons ?_ (.nil _)
    change 0 < (1 : ℝ) ∧ 1 = 0 + 1 ∧ (1 : ℝ) ≤ 1
    norm_num

example : ¬ GeneralTimed.Step (GeneralTimed.product (clock 2 silent) (clock 1 silent)
    (by intro a; simp [clock, silent])) (0, 0) (.act true) (0, 0) := by
  intro h
  exact h.1 rfl

def zeno : GeneralTimed.InfiniteRun (clock 2 role) where
  state _ := 0
  event _ := .act false
  initial := rfl
  step _ := ⟨by decide, rfl⟩

example : ¬ zeno.Admissible := by
  have zero (k : Nat) : elapsed zeno.event k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [elapsed, ih]
        simp [zeno, Event.duration]
  intro h
  obtain ⟨k, hk⟩ := h 0
  rw [zero k] at hk
  exact (lt_irrefl (0 : ℝ)) hk

#print axioms Execution.combine_waits
#print axioms Execution.split_wait
#print axioms observe_combine_waits
#print axioms observe_split_wait
#print axioms InfiniteRun.elapsed_mono
#print axioms product_step_iff
#print axioms GeneralTimed.project_left
#print axioms GeneralTimed.project_right
#print axioms observe_project
#print axioms paste


def listening : Bool → Role := fun a => if a then .input else .absent

theorem shared_compatible : GeneralTimed.Compatible (clock 3 role) (clock 3 listening) := by
  intro a
  cases a <;> simp [clock, role, listening]

private theorem wait_clock {r : Bool → Role} {d s t : ℝ}
    (positive : 0 < d) (advance : t = s + d) (bounded : t ≤ 3) :
    Step (clock 3 r) s (.wait d) t :=
  ⟨positive, advance, bounded⟩

private theorem left_shared :
    Execution (clock 3 role) 0 [.act false, .wait 2, .act true, .wait 1] 3 := by
  refine .cons (t := 0) ⟨by decide, rfl⟩ (.cons (t := 2) ?_ (.cons (t := 2)
    ⟨by decide, rfl⟩ (.cons ?_ (.nil _))))
  · apply wait_clock <;> norm_num
  · apply wait_clock <;> norm_num

private theorem right_shared :
    Execution (clock 3 listening) 0 [.wait 1, .wait 1, .act true, .wait 1] 3 := by
  refine .cons (t := 1) ?_ (.cons (t := 2) ?_ (.cons (t := 2)
    ⟨by decide, rfl⟩ (.cons ?_ (.nil _))))
  all_goals apply wait_clock <;> norm_num

open DistributedAlgorithms.IOA.GeneralTimedTrace

/-- The partners take different subdivisions of a two-unit delay, with a hidden
step on the sending side and one shared visible step before the final delay. -/
example : HasFiniteTrace (GeneralTimed.product (clock 3 role) (clock 3 listening)
    shared_compatible) ([(true, 2)], 3) := by
  apply (hasFiniteTrace_product_iff shared_compatible _).2
  refine ⟨by simp [TimedOrdered], ?_, ?_, ?_⟩
  · intro entry member
    simp only [List.mem_singleton] at member
    subst entry
    decide
  · refine ⟨0, _, 3, ⟨rfl, left_shared⟩, ?_⟩
    norm_num [projectObservation, projectTimedTrace, observe, visible, clock, role]
  · refine ⟨0, _, 3, ⟨rfl, right_shared⟩, ?_⟩
    norm_num [projectObservation, projectTimedTrace, observe, visible, clock, listening]

private def sender (a : Bool) : Role := if a then .output else .input

private def receiver (a : Bool) : Role := if a then .input else .output

private theorem tie_compatible : GeneralTimed.Compatible (clock 3 sender) (clock 3 receiver) := by
  intro a
  cases a <;> simp [clock, sender, receiver]

/-- Both orders of distinct shared actions are allowed at the same time. -/
example (first : Bool) :
    HasFiniteTrace (GeneralTimed.product (clock 3 sender) (clock 3 receiver)
      tie_compatible) ([(first, 1), (!first, 1)], 1) := by
  apply (hasFiniteTrace_product_iff tie_compatible _).2
  refine ⟨by simp [TimedOrdered], ?_, ?_, ?_⟩
  · intro entry member
    have h (a : Bool) : visible (GeneralTimed.product (clock 3 sender) (clock 3 receiver)
        tie_compatible).role a = true := by
      cases a <;> decide
    exact h entry.1
  · refine ⟨0, [.wait 1, .act first, .act (!first)], 1, ⟨rfl, ?_⟩, ?_⟩
    · refine .cons (t := 1) ?_ (.cons (t := 1) ⟨?_, rfl⟩ (.cons ⟨?_, rfl⟩ (.nil _)))
      · apply wait_clock <;> norm_num
      · cases first <;> decide
      · cases first <;> decide
    · cases first <;> norm_num [projectObservation, projectTimedTrace, observe, visible, clock, sender]
  · refine ⟨0, [.wait 1, .act first, .act (!first)], 1, ⟨rfl, ?_⟩, ?_⟩
    · refine .cons (t := 1) ?_ (.cons (t := 1) ⟨?_, rfl⟩ (.cons ⟨?_, rfl⟩ (.nil _)))
      · apply wait_clock <;> norm_num
      · cases first <;> decide
      · cases first <;> decide
    · cases first <;> norm_num [projectObservation, projectTimedTrace, observe, visible, clock, receiver]

example : ¬ HasFiniteTrace (GeneralTimed.product (clock 3 role) (clock 3 listening)
    shared_compatible) ([(true, 2), (true, 1)], 3) := by
  intro trace
  have ordered := ((hasFiniteTrace_product_iff shared_compatible _).1 trace).1
  norm_num [TimedOrdered] at ordered

example : ¬ HasFiniteTrace (GeneralTimed.product (clock 3 role) (clock 3 listening)
    shared_compatible) ([(false, 1)], 3) := by
  intro trace
  have visibleLabel := ((hasFiniteTrace_product_iff shared_compatible _).1 trace).2.1
    (false, 1) List.mem_cons_self
  cases visibleLabel

private theorem clock_final_bound {r : Bool → Role} {s t now : ℝ} {events : List (Event Bool)}
    (run : Execution (clock 3 r) s events t) (atClock : now = s) (bound : s ≤ 3) :
    (observe r now events).2 ≤ 3 := by
  induction run generalizing now with
  | nil => simpa [observe, atClock] using bound
  | @cons s mid t event tail step _ ih =>
    cases event with
    | act a =>
      change r a ≠ .absent ∧ mid = s at step
      simpa only [observe] using ih (atClock.trans step.2.symm) (step.2 ▸ bound)
    | wait d =>
      change 0 < d ∧ mid = s + d ∧ mid ≤ 3 at step
      exact ih (by rw [atClock, step.2.1]) step.2.2

example : ¬ HasFiniteTrace (GeneralTimed.product (clock 3 role) (clock 3 listening)
    shared_compatible) ([], 4) := by
  intro trace
  obtain ⟨_, events, _, ⟨initial, run⟩, observation⟩ :=
    ((hasFiniteTrace_product_iff shared_compatible _).1 trace).2.2.1
  have bound := clock_final_bound run initial.symm (by rw [initial]; norm_num)
  have finalTime := congrArg Prod.snd observation
  change (observe role 0 events).2 = (4 : ℝ) at finalTime
  rw [finalTime] at bound
  norm_num at bound

#print axioms project_product_observation
#print axioms paste_timed_observation
#print axioms paste_finite_run
#print axioms hasFiniteTrace_product_iff

end GeneralTimedChecks

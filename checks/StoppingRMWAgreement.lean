import DistributedAlgorithms.SharedMemory.StoppingRMWAgreement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open DistributedAlgorithms DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.StoppingRMWAgreement

#print axioms lemma_12_1
#print axioms zeroFailure_iff_failureFree
#print axioms nFailure_iff_waitFree
#print axioms step_access_iff
#print axioms stopped_flag_iff_before
#print axioms trace_strong_validity
#print axioms trace_per_port_progress
#print axioms theorem_12_9

namespace StoppingRMWCheck

private def s0 : State 2 Bool := start
private def s1 : State 2 Bool := stopProc s0 0
private def s2 : State 2 Bool := receive s1 0 false
private def s3 : State 2 Bool := stopProc s2 0
private def s4 : State 2 Bool := receive s3 1 true
private def s5 : State 2 Bool := { s4 with base := SharedMemory.AtomicFirstAgreement.access s4.base 1 }
private def s6 : State 2 Bool := { s5 with base := SharedMemory.AtomicFirstAgreement.finish s5.base 1 }

private def events : List (Action 2 Bool × State 2 Bool) :=
  [(.stop 0, s1), (.init 0 false, s2), (.stop 0, s3), (.init 1 true, s4),
    (.access 1, s5), (.decide 1 true, s6)]

private def run : Run 2 Bool := ⟨s0, Word.ofList events⟩

private theorem run_legal : run.IsExecution system := by
  refine ⟨rfl, ?_⟩
  intro k a t hit
  have bound : k < 6 := by
    change events[k]? = some (a, t) at hit
    by_contra h
    rw [List.getElem?_eq_none (by change 6 ≤ k; omega)] at hit
    cases hit
  interval_cases k <;>
    simp only [run, events, Word.ofList, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hit <;>
    obtain ⟨rfl, rfl⟩ := hit
  · rfl
  · rfl
  · rfl
  · rfl
  · exact step_access_iff.mpr ⟨by decide, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl, rfl⟩

private theorem final_quiet (i : Fin 2) : ¬ tasks.Enabled i s6 := by
  rintro ⟨a, t, member, step⟩
  fin_cases i <;> cases a <;> simp [tasks, owner] at member
  all_goals subst_vars
  all_goals first
    | exact Bool.false_ne_true ((step_access_iff.mp step).1.symm.trans (by decide))
    | exact Bool.false_ne_true (step.1.symm.trans (by decide))
    | have phase := (step_access_iff.mp step).2.1
      have done : (s6.base.proc 1).phase = .done := rfl
      rw [done] at phase
      cases phase
    | have phase := step.2.1
      have done : (s6.base.proc 1).phase = .done := rfl
      rw [done] at phase
      cases phase

private theorem run_fair : run.IsFairExecution tasks := by
  refine ⟨run_legal, (Path.fair_iff_of_finite run tasks (xs := events) rfl).2 ?_⟩
  exact final_quiet

private theorem observable_run :
    run.observable system =
      Word.ofList [.stop 0, .init 0 false, .stop 0, .init 1 true, .decide 1 true] := by
  simp [run, events, Path.observable, Path.actions, external, system, algorithmRole]

/-- There are two stop events but only one stopped port. Its later init is
accepted without changing its state, and the other port decides its own value. -/
theorem repeated_stop_then_input :
    s2 = s1 ∧
    (∃ w : Word (Action 2 Bool), IsFairTrace tasks w ∧
      stoppedCount w = 1 ∧ AllInit w ∧
      (¬ ∃ k, DecideAt w 0 k) ∧ w.get? 4 = some (.decide 1 true)) := by
  refine ⟨rfl, run.observable system, ⟨run, run_fair, rfl⟩, ?_⟩
  rw [observable_run]
  let w := Word.ofList ([.stop 0, .init 0 false, .stop 0, .init 1 true, .decide 1 true] :
    List (Action 2 Bool))
  have bound {k a} (hit : w.get? k = some a) : k < 5 := by
    by_contra h
    change _[k]? = some a at hit
    rw [List.getElem?_eq_none (by change 5 ≤ k; omega)] at hit
    cases hit
  have only : stoppedPorts w = {0} := by
    ext i
    rw [mem_stoppedPorts, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hit⟩
      have h := bound hit
      interval_cases k <;> simp_all [w, Word.ofList]
    · rintro rfl
      exact ⟨0, rfl⟩
  change stoppedCount w = 1 ∧ AllInit w ∧ (¬ ∃ k, DecideAt w 0 k) ∧ _
  refine ⟨by simp [stoppedCount, only], ?_, ?_, rfl⟩
  · intro i
    fin_cases i
    · exact ⟨1, false, rfl⟩
    · exact ⟨3, true, rfl⟩
  · rintro ⟨k, v, hit⟩
    have h := bound hit
    interval_cases k <;> simp_all [w, Word.ofList]

#print axioms repeated_stop_then_input

end StoppingRMWCheck

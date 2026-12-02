import DistributedAlgorithms.SharedMemory.CompareAndSwapAgreement
import Mathlib.Tactic.IntervalCases

open DistributedAlgorithms DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory
open StoppingRMWAgreement (Action State)

#print axioms CompareAndSwapAgreement.step_iff_rmw
#print axioms CompareAndSwapAgreement.theorem_12_10

namespace CompareAndSwapAgreementCheck

private def initial : State 2 Bool := CompareAndSwapAgreement.start
private def firstReady : State 2 Bool :=
  StoppingRMWAgreement.receive initial 0 false
private def firstAccess : State 2 Bool :=
  { firstReady with base := AtomicFirstAgreement.access firstReady.base 0 }
private def firstStopped : State 2 Bool :=
  StoppingRMWAgreement.stopProc firstAccess 0
private def secondReady : State 2 Bool :=
  StoppingRMWAgreement.receive firstStopped 1 true
private def secondAccess : State 2 Bool :=
  { secondReady with base := AtomicFirstAgreement.access secondReady.base 1 }
private def secondDone : State 2 Bool :=
  { secondAccess with base := AtomicFirstAgreement.finish secondAccess.base 1 }

private def events : List (Action 2 Bool × State 2 Bool) :=
  [(.init 0 false, firstReady), (.access 0, firstAccess),
    (.stop 0, firstStopped), (.init 1 true, secondReady),
    (.access 1, secondAccess), (.decide 1 false, secondDone)]

private def run : StoppingRMWAgreement.Run 2 Bool := ⟨initial, Word.ofList events⟩

/-- The second port offers true after the first port publishes false and
stops. It cannot replace the cell contents and decides false. -/
private theorem run_legal : run.IsExecution CompareAndSwapAgreement.system := by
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
  · exact CompareAndSwapAgreement.step_access_iff.mpr ⟨by decide, rfl, rfl⟩
  · rfl
  · rfl
  · exact CompareAndSwapAgreement.step_access_iff.mpr ⟨by decide, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl, rfl⟩

example : firstAccess.base.x = some false := rfl
example : (firstAccess.base.proc 0).output = some false := rfl

example (t : State 2 Bool) (h : CompareAndSwapAgreement.Step secondReady (.access 1) t) :
    t.base.x ≠ some true := by
  obtain ⟨_, _, rfl⟩ := CompareAndSwapAgreement.step_access_iff.mp h
  decide

example : secondAccess.base.x = some false := rfl
example : (secondAccess.base.proc 1).output = some false := rfl

#print axioms run_legal

end CompareAndSwapAgreementCheck

import DistributedAlgorithms.IOA.MMTGeneralTimedComposition
import DistributedAlgorithms.IOA.MMTHeartbeat
import Mathlib.Tactic.NormNum

namespace MMTClockCompositionChecks

open DistributedAlgorithms.IOA
open MMTHeartbeat MMTGeneralTimed

private def params : Params :=
  ⟨1, 2, 3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private abbrev senderClock := toGeneralTimed (sender Unit params)
private abbrev fifoClock := toGeneralTimed (fifo Unit params)

private abbrev parallel := GeneralTimed.product senderClock fifoClock
  (compatible_sender_fifo Unit params)

private def leftAt (t : ℝ) : ClockState Bool 1 :=
  ⟨true, t, fun _ => 0, fun _ => some 1⟩

private def rightAt (t : ℝ) : ClockState (List Unit) 1 :=
  ⟨[], t, fun _ => 0, fun _ => none⟩

private theorem commonWait : GeneralTimed.Step parallel
    (leftAt 0, rightAt 0) (.wait 1) (leftAt 1, rightAt 1) := by
  refine ⟨⟨by norm_num, rfl, by norm_num [leftAt], rfl, rfl, ?_⟩,
    ⟨by norm_num, rfl, by norm_num [rightAt], rfl, rfl, ?_⟩⟩
  · intro c u hu
    have eq : 1 = u := Option.some.inj hu
    rw [← eq]
    norm_num [leftAt]
  · intro c u hu
    cases hu

-- Transport the concrete shared wait to the translated MMT product.
example : DelayStep
    (MMT.product (sender Unit params) (fifo Unit params) (compatible_sender_fifo Unit params))
    (pairClockState (leftAt 0, rightAt 0)) 1 (pairClockState (leftAt 1, rightAt 1)) := by
  apply (delayStep_split_iff _ _ (compatible_sender_fifo Unit params) _ _ 1).mpr
  have h₀ : (leftAt 0, rightAt 0).1.now = (leftAt 0, rightAt 0).2.now := rfl
  have h₁ : (leftAt 1, rightAt 1).1.now = (leftAt 1, rightAt 1).2.now := rfl
  rw [splitClockState_pairClockState h₀, splitClockState_pairClockState h₁]
  exact commonWait

-- A slow delay fails even though the empty FIFO has no finite deadline.
example : ¬ GeneralTimed.Step parallel
    (leftAt 0, rightAt 0) (.wait 2) (leftAt 2, rightAt 2) := by
  intro step
  have bad := step.1.last_guard (0 : Fin 1) 1 rfl
  norm_num [leftAt] at bad

-- The target clocks cannot drift during a shared delay.
example : ¬ GeneralTimed.Step parallel
    (leftAt 0, rightAt 0) (.wait 1) (leftAt 1, rightAt 2) := by
  intro step
  have bad := step.2.now_eq
  norm_num [rightAt] at bad

-- An absent action must leave the entire component clock state fixed.
example : ¬ GeneralTimed.Participates senderClock (leftAt 0)
    (.receive ()) (leftAt 1) := by
  intro step
  have h : leftAt 1 = leftAt 0 := by
    simpa [GeneralTimed.Participates, toGeneralTimed, sender, senderBase, senderRole] using step
  have bad := congrArg ClockState.now h
  norm_num [leftAt] at bad

#print axioms product_role_eq
#print axioms pairClockState_splitClockState
#print axioms splitClockState_pairClockState
#print axioms initialState_split_iff
#print axioms step_split_iff
#print axioms finiteRun_split_iff
#print axioms finiteRun_pair_iff

end MMTClockCompositionChecks

import DistributedAlgorithms.ComparisonRingLowerBound

open DistributedAlgorithms.ComparisonRingLowerBound
open DistributedAlgorithms.Ring

namespace ComparisonRingLowerBoundChecks

def sendAtOne (_n t id : Nat) (_state : LocalState Bool) : Option (Message Unit) :=
  if t = 1 then some ⟨(), [id]⟩ else none

theorem sendAtOne_equiv (n t id : Nat) (state : LocalState Bool) (rename : Nat → Nat) :
    sendAtOne n t (rename id) (state.mapIds rename) =
      mapOptMsg rename (sendAtOne n t id state) := by
  by_cases ht : t = 1 <;>
    simp [sendAtOne, ht, mapOptMsg, TaggedData.mapIds]

def chooseSmaller (_n _t id : Nat) (state : LocalState Bool)
    (fromLeft _fromRight : Option (Message Unit)) : LocalState Bool :=
  match fromLeft with
  | some ⟨_, other :: _⟩ => ⟨decide (id < other), []⟩
  | _ => state

def delayedTwoPort : Protocol Bool Unit where
  init := fun _ _ => ⟨false, []⟩
  sendRight := sendAtOne
  sendLeft := sendAtOne
  step := chooseSmaller
  elected := fun _ _ _ state => state.ctrl
  init_equiv := fun _ _ _ _ => rfl
  sendRight_equiv := fun n t id state rename _ => sendAtOne_equiv n t id state rename
  sendLeft_equiv := fun n t id state rename _ => sendAtOne_equiv n t id state rename
  step_equiv := by
    intro n t id state fromLeft fromRight rename h
    cases fromLeft with
    | none => rfl
    | some msg =>
      obtain ⟨⟨⟩, ids⟩ := msg
      cases ids with
      | nil => rfl
      | cons other rest =>
        have hor := h id (by simp) other (by simp [optMsgIds])
        simp [chooseSmaller, mapOptMsg, TaggedData.mapIds, ← hor]
  elected_equiv := fun _ _ _ _ _ _ => rfl

example : (List.ofFn (revId 3)) = [0, 4, 2, 6, 1, 5, 3, 7] := by decide

example : roundSends delayedTwoPort (revId 1) 0 = 0 ∧
    activityCount delayedTwoPort (revId 1) 1 = 0 ∧
    activityCount delayedTwoPort (revId 1) 2 = 2 := by decide

example : countRight delayedTwoPort (revId 1) 1 = 2 ∧
    countLeft delayedTwoPort (revId 1) 1 = 2 ∧
    totalSends delayedTwoPort (revId 1) 2 = 4 := by decide

theorem delayed_elects : UniqueElected delayedTwoPort (revId 1) 2 := by
  refine ⟨0, by decide, ?_⟩
  intro j hj
  have h : ∀ j : Fin 2, electedAt delayedTwoPort (revId 1) 2 j = true → j = 0 := by decide
  exact h j hj

example : 2^0 * (0+2) ≤ totalSends delayedTwoPort (revId 1) 2 :=
  powerOfTwo_message_lower_bound delayedTwoPort 0 2 delayed_elects

example : sumNat (2^3) (bandWeight 3) = 40 := by
  exact sumNat_bandWeight_full 3

#print axioms revId_injective
#print axioms stateAt_ids_in_window
#print axioms stateAt_window_equiv
#print axioms electedAt_window_equiv
#print axioms sentRight_isSome_window_equiv
#print axioms sentLeft_isSome_window_equiv
#print axioms revId_window_order_equiv_shift
#print axioms shiftPeer_injective
#print axioms countRight_ge_of_active
#print axioms countLeft_ge_of_active
#print axioms activity_ge_half_of_uniqueElected
#print axioms round_charge_le_roundSends
#print axioms sumNat_bandWeight_full
#print axioms potential_le_totalSends
#print axioms powerOfTwo_message_lower_bound

end ComparisonRingLowerBoundChecks

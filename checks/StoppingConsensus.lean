import DistributedAlgorithms.StoppingAgreement

open DistributedAlgorithms.StoppingConsensus

def stopFirst (v : Fin 3) : Option Nat := if v = 0 then some 0 else none
def fragment (_t : Nat) (u v : Fin 3) : Bool := u == 0 && v == 1
def inputs (v : Fin 3) : Nat := v.val

example : run inputs stopFirst fragment 1 1 = [1, 0, 2] := by decide
example : run inputs stopFirst fragment 1 2 = [2, 1] := by decide
example : packet stopFirst fragment 1 (run inputs stopFirst fragment 1) 0 1 = none := by decide
example : decideValue 99 [1, 1] = 1 := by decide
example : decideValue 99 [1, 2] = 99 := by decide

-- Recovery is extensional: the stored lists can differ in order.
example : ∀ x : Nat, x ∈ run inputs stopFirst fragment 2 1 ↔
    x ∈ run inputs stopFirst fragment 2 2 := by
  have h₁ : run inputs stopFirst fragment 2 1 = [1, 0, 2] := by decide
  have h₂ : run inputs stopFirst fragment 2 2 = [2, 1, 0] := by decide
  rw [h₁, h₂]
  intro x
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega
example : decision inputs stopFirst fragment 99 1 1 = some 99 := by decide
example : decision inputs stopFirst fragment 99 1 2 = some 99 := by decide
example : decision inputs stopFirst fragment 99 1 0 = none := by decide

def never {n : Nat} : Schedule n := fun _ => none
def noFragments {n : Nat} : PartialSends n := fun _ _ _ => false
example : decision (fun _ : Fin 1 => 7) never noFragments 99 0 0 = some 7 := by decide
example : decision (fun _ : Fin 2 => 3) never noFragments 99 0 0 = some 3 := by decide
example : decision (fun _ : Fin 2 => 3) never noFragments 99 0 1 = some 3 := by decide

#print axioms silent_after_crash
#print axioms stopped_state_frozen

#print axioms retains
#print axioms retains_input
#print axioms learned_origin
#print axioms no_self_send
#print axioms never_crashing_sends
#print axioms no_decision_after_crash
example : roundMessages stopFirst fragment 0 = 5 := by decide
example : roundMessages stopFirst fragment 1 = 4 := by decide
example : messages stopFirst fragment 2 = 9 := by decide

-- Sending to an already stopped recipient still occupies a sender slot.
example : emitted stopFirst fragment 1 1 0 = true ∧ live stopFirst 1 0 = false := by decide
-- The round-0 failure made the two surviving sets unequal: this is an actual missing value.
example : 0 ∈ run inputs stopFirst fragment 1 1 ∧ 0 ∉ run inputs stopFirst fragment 1 2 := by decide
example : (events stopFirst).length = 1 := by decide
example : (∀ u : Fin 3, inputs u ≠ 99) ∧
    decision inputs stopFirst fragment 99 1 2 = some 99 := by decide
-- A node can decide at the boundary, then crash during the next round.
def stopsNext (v : Fin 3) := if v = 1 then some 2 else none
example : observe (fun _ : Fin 3 => 7) stopsNext noFragments 99 1 0 1 = none ∧
    observe (fun _ : Fin 3 => 7) stopsNext noFragments 99 1 5 1 = some 7 := by decide

section
variable {n : Nat} {V : Type} [DecidableEq V] (x : Fin n → V) (s : Schedule n) (g : PartialSends n)

example (f r r' : Nat) (later : r ≤ r') (within_deadline : r' ≤ f + 1)
    (agree : EqualLiveSets x s g r) : EqualLiveSets x s g r' :=
  exercise_6_3 x s g f r r' later within_deadline agree

example (r : Nat) (agree : EqualLiveSets x s g r) : EqualLiveSets x s g r :=
  equalLiveSets_of_le x s g r r (Nat.le_refl r) agree
end

-- Round 0 establishes agreement. In round 1, process 0 sends only to process 1.
private def stopInRoundOne (v : Fin 3) : Option Nat := if v = 0 then some 1 else none

example : emitted stopInRoundOne fragment 1 0 1 = true ∧
    emitted stopInRoundOne fragment 1 0 2 = false := by decide

example : EqualLiveSets inputs stopInRoundOne fragment 2 ∧
    run inputs stopInRoundOne fragment 2 1 ≠ run inputs stopInRoundOne fragment 2 2 := by
  have agree := clean_agreement inputs stopInRoundOne fragment 0 (by decide)
  exact ⟨equalLiveSets_of_le inputs stopInRoundOne fragment 1 2 (by decide) agree, by decide⟩

-- Moving the same partial send to round 0 leaves survivors 1 and 2 in disagreement.
example : ¬ EqualLiveSets inputs stopFirst fragment 0 ∧ ¬ EqualLiveSets inputs stopFirst fragment 1 := by
  constructor
  · intro agree
    exact absurd (agree 1 2 (by decide) (by decide) 1) (by decide)
  · intro agree
    exact absurd (agree 1 2 (by decide) (by decide) 0) (by decide)

-- All processes have stopped by boundary 1.
example : EqualLiveSets inputs (fun _ => some 0) fragment 2 := by
  apply equalLiveSets_of_le _ _ _ 1 2 (by decide)
  intro u v hu
  simp [live] at hu

#print axioms exists_clean_round
#print axioms exists_nonfaulty
#print axioms clean_round_union
#print axioms equal_stable
#print axioms equalLiveSets_of_le
#print axioms exercise_6_3
#print axioms sets_at_deadline
#print axioms agreement
#print axioms unanimous_validity
#print axioms termination
#print axioms messages_bound
#print axioms stopping_consensus

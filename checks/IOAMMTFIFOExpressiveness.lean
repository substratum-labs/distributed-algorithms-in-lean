import DistributedAlgorithms.IOA.MMTFIFOExpressiveness
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA
open GeneralTimedFIFO.SaturatedBurst
open MMTFIFOExpressiveness

/-- Repeated payloads retain distinct occurrence deadlines. -/
example : GeneralTimedTrace.HasFiniteTrace (GeneralTimedFIFO.automaton Unit 2)
    (sends () [0, 1] ++ receives () [2, 3], 3) := by
  have legal := saturated_burst () (w := 1) (d := 2) (xs := [0, 1])
    (by norm_num) (by norm_num) (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num)
  norm_num at legal
  exact legal

/-- The same receive schedule becomes impossible when only the second send moves earlier. -/
example : ¬ GeneralTimedTrace.HasFiniteTrace (GeneralTimedFIFO.automaton Unit 2)
    (sends () [0, 1/2] ++ receives () [2, 3], 3) := by
  intro h
  have bound := receive_deadlines () (by norm_num : 0 ≤ (2 : Real)) h (by rfl)
  cases bound with
  | cons _ next =>
    cases next with
    | cons late _ => norm_num at late

/-- Even with an arbitrary hidden action type, matching external roles are insufficient. -/
example (A : MMT.Automaton S (GeneralTimedFIFO.Action Unit ⊕ Hidden) n)
    (sig : MatchingExternalSignature Unit A) :
    ¬ SameFiniteTraces 2 A sig :=
  fifo_mmt_finiteTrace_separation (by norm_num) () A sig

#print axioms saturated_burst
#print axioms receive_deadlines
#print axioms fifo_mmt_finiteTrace_separation

import DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound
import DistributedAlgorithms.IOA.AsyncDecisionComputability

open DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound
open DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound
open DistributedAlgorithms.IOA.AsyncDecisionComputability (BroadcastProtocol)

#print axioms solo_execution
#print axioms extend_all
#print axioms sameSide_runConfig_of_disjoint
#print axioms replay_solo_decision
#print axioms no_approximate_agreement_at_half

/-- The boundary includes two singleton groups and one allowed crash. -/
example {M S : Type} (N : AsyncNetProtocol 2 M ℝ S) :
    ¬ Solves N 1 1 :=
  no_approximate_agreement_at_half N (by decide) (by decide) (by norm_num)

/-- Atomic fan-out is subject to the same bound via its existing FIFO semantics. -/
example {M S : Type} (P : BroadcastProtocol 3 M ℝ S) :
    ¬ Solves P.toFIFO 2 1 :=
  no_approximate_agreement_at_half P.toFIFO (by decide) (by decide) (by norm_num)

/-- A boundary delivery cannot appear in the projected prefix of either side. -/
example : ¬ Internal ({0} : Finset (Fin 2)) (.deliver 0 1) ∧
    ¬ Internal ({1} : Finset (Fin 2)) (.deliver 0 1) := by
  unfold Internal
  decide

/-- A finite crash-free prefix does not provide a fairness loophole. -/
example {M S : Type} (N : AsyncNetProtocol 2 M ℝ S) (u : Fin 2 → ℝ)
    (steps : List (NetStep 2)) (h : N.AllEnabled (N.initConfig u) steps)
    (noCrash : ∀ p : Fin 2, .crash p ∉ steps) :
    ∃ exec, N.LegalExec u exec ∧ ProcessFair exec ∧ N.DeliveryFair u exec ∧
      (∀ p, ¬ CrashedIn exec p) :=
  let ⟨exec, legal, process, delivery, safe, _⟩ := extend_all N 0 steps u h noCrash
  ⟨exec, legal, process, delivery, safe⟩

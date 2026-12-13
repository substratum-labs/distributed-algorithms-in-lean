import DistributedAlgorithms.IOA.AsyncSetAgreement
import DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound

open DistributedAlgorithms.IOA.AsyncSetAgreement
open DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound

#print axioms heard_mono
#print axioms decision_valid
#print axioms decision_integrity
#print axioms decision_cardinality
#print axioms eventually_ready
#print axioms decision_termination
#print axioms min_announcement_solves
#print axioms channelDeliveryFair_imp_deliveryFair
#print axioms compileNetToRW_scheduledSolution
#print axioms async_crash_k_set_agreement_impossibility
#print axioms async_k_set_agreement_impossible_of_le

private def lateAnnouncements : Execution 2 where
  actor t := ⟨t % 2, Nat.mod_lt _ (by decide)⟩
  arrival _ q := some (q.val + 2)
  afterSend := by
    intro p q t h
    have ht := Option.some.inj h
    subst t
    constructor
    · apply Fin.ext
      change (q.val + 2) % 2 = q.val
      have := q.isLt
      omega
    · exact ⟨p.val, by have := p.isLt; omega,
        Fin.ext (Nat.mod_eq_of_lt p.isLt)⟩
  reliable _ q _ _ := ⟨q.val + 2, rfl⟩

private theorem decideZero : Decides lateAnnouncements 1 Fin.val 0 0 (0 : Nat) := by
  refine ⟨?_, by omega, ?_, ?_⟩
  · unfold Ready
    decide
  · exact ⟨0, by simp [heard], rfl⟩
  · intro p _
    exact Nat.zero_le p.val

private theorem decideOne : Decides lateAnnouncements 1 Fin.val 1 1 (1 : Nat) := by
  refine ⟨?_, ?_, ⟨1, by simp [heard], rfl⟩, ?_⟩
  · unfold Ready
    decide
  · intro s hs
    have : s = 0 := by omega
    subst s
    unfold Ready
    decide
  · intro p hp
    have eq : p = 1 := by
      simpa [heard, lateAnnouncements] using hp
    simp [eq]

-- With one allowed stop, message delay alone can defeat a one-value bound.
example : ¬ ∀ values : Finset Nat,
    (∀ v ∈ values, ∃ q t, Decides lateAnnouncements 1 Fin.val q t v) →
    values.card ≤ 1 := by
  intro bound
  have large := bound {0, 1} (by
    intro v hv
    rcases (by simpa using hv : v = 0 ∨ v = 1) with rfl | rfl
    · exact ⟨0, 0, decideZero⟩
    · exact ⟨1, 1, decideOne⟩)
  simp at large

private def onlyOneValue : AsyncNetProtocol 2 Unit Unit Unit where
  initState _ _ := ()
  onRecv _ _ _ _ := ()
  stepOp _ _ := .decide () ()

/-- With a one-value input domain the two-process impossibility does not apply. -/
example : NetKSetAgreement onlyOneValue 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    exact Subsingleton.elim _ _
  · intro inputs _ _ _ i v _
    exact ⟨i, Subsingleton.elim _ _⟩
  · refine fun _ _ _ => ⟨{()}, by simp, ?_⟩
    intro _ _ v _
    cases v
    simp
  · intro inputs exec legal _ fair _ i live
    obtain ⟨t, _, ht⟩ := fair i live 0
    have enabled := legal t
    rw [ht] at enabled
    have running : (onlyOneValue.execConfig inputs exec t).crashed i = false := enabled
    refine ⟨t, (), ?_⟩
    simp only [AsyncNetProtocol.execDecisionAt, ht, AsyncNetProtocol.stepDecision,
      running, Bool.false_eq_true, ite_false]
    rfl

private def duplicates : AsyncNetProtocol 1 Nat Unit Unit where
  initState _ _ := ()
  onRecv _ _ _ _ := ()
  stepOp _ _ := .send [(0, 7), (0, 7)] ()

/-- Delivering one copy leaves the second occurrence queued. -/
example :
    (duplicates.runConfig (duplicates.initConfig (fun _ => ()))
      [.proc 0, .deliver 0 0]).queues (0, 0) = [7] := by
  decide

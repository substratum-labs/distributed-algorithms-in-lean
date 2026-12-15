import DistributedAlgorithms.IOA.TimedConsensusUncertainty

open DistributedAlgorithms.IOA.TimedConsensusLowerBound (LocalProgram)
open DistributedAlgorithms.IOA.TimedConsensusUncertainty

noncomputable section

private def timing : UncertaintyParams :=
  ⟨2, 5, 3, by norm_num, by norm_num, by norm_num⟩

private def program : LocalProgram 2 Unit Unit where
  init _ _ := ()
  deliver _ _ _ := ()
  step _ _ := ⟨(), [⟨0, ()⟩, ⟨1, ()⟩], none⟩

private def startWithInterruptedSend : Trace 2 :=
  .first (fun _ => false) ⟨0, fun _ _ => 0, fun i => if i = 0 then .crash 1 else .step⟩

example : LegalTrace program timing startWithInterruptedSend := by
  refine ⟨rfl, ?_⟩
  constructor
  · intro _ _
    exact Nat.zero_le _
  · intro _ _ m hm
    simp [List.take_zero] at hm
  · intro _ _ m hm
    simp [initConfig] at hm
  · intro i k _ action
    fin_cases i <;> simp [initConfig, program, procTickOutput] at action ⊢
    exact action.symm ▸ (by decide : 1 ≤ 2)

example : ((startWithInterruptedSend.config program).queues 0 0).length = 1 := rfl
example : ((startWithInterruptedSend.config program).queues 0 1).length = 0 := rfl
example : (startWithInterruptedSend.config program).alive 0 = false := rfl
example : (startWithInterruptedSend.config program).alive 1 = true := rfl

-- A message sent at zero cannot be withheld at time d, even though no
-- delivery was required at the preceding tick.
example : ¬ LegalTickBody program timing (startWithInterruptedSend.config program)
    ⟨3, fun _ _ => 0, fun _ => .step⟩ := by
  intro illegal
  have present : (⟨0, ()⟩ : QueuedMsg Unit) ∈ (startWithInterruptedSend.config program).queues 0 0 :=
    List.Mem.head _
  have due := illegal.delay_bound 0 0 ⟨0, ()⟩ present
  norm_num [timing] at due

-- A newly emitted packet cannot be consumed at the computation that emits it.
example : ¬ LegalTickBody program timing (startWithInterruptedSend.config program)
    ⟨0, fun u q => if u = 0 ∧ q = 0 then 1 else 0, fun _ => .step⟩ := by
  intro illegal
  have present : (⟨0, ()⟩ : QueuedMsg Unit) ∈
      ((startWithInterruptedSend.config program).queues 0 0).take 1 := List.Mem.head _
  have ordered := illegal.recv_strict 0 0 ⟨0, ()⟩ (by simpa using present)
  exact (lt_irrefl (0 : ℝ)) ordered

-- Two fast ticks span one deadline when d = 3 and a = 2.
example : ((2 - 1 : ℕ) : ℝ) * timing.a < timing.d ∧ timing.d ≤ (2 : ℝ) * timing.a := by
  norm_num [timing]

-- f = n - 1 remains covered, and dividing b by a retains the fractional threshold.
example : strictDeadline timing 1 = (15 / 2 : ℝ) := by
  norm_num [strictDeadline, timing]

example : ¬ Solves program timing 1 :=
  no_strict_deadline program timing (by decide) (by decide)

#print axioms queuedDeliveryWindow
#print axioms selectedDeliveryAfterPreviousTick
#print axioms replayOneTick
#print axioms synchronized_cut_replay
#print axioms block_chain
#print axioms exists_maximal_bivalent
#print axioms no_strict_deadline
#print axioms no_strict_deadline_of_bound

end

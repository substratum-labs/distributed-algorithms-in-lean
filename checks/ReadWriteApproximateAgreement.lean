import DistributedAlgorithms.SharedMemory.ApproximateAgreementTrace

open DistributedAlgorithms.SharedMemory
open ApproximateAgreement ReadWriteWaitFree

#check @ApproximateAgreement.theorem_12_14
#check @ApproximateAgreement.trace_per_port_progress
#check @ApproximateAgreement.trace_interval_validity
#check @ApproximateAgreement.history_valid
#check @ApproximateAgreement.Kernel.History.phaseDiam_initDiam_pow
#check @ApproximateAgreement.Kernel.History.pub_in_decision_interval

/-- A port initially at zero adopts the already published next-phase estimate.
The check in phase zero cannot decide, regardless of the previous gather. -/
example :
    let s : Local := ⟨checkPc 2 0, 0, fun k =>
      if k = nextStart 2 0 then some (100 : ℝ) else none, false⟩
    stepOp 1 (0 : Fin 2) s = .noop {s with pc := s.pc + 1, estimate := 100} := by
  intro s
  have seen : collectValues 2 s.reads (nextStart 2 0) = {100} := by
    ext v
    rw [mem_collectValues, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hit⟩
      dsimp only [s, Local.reads] at hit
      split at hit <;> simp_all
    · rintro rfl
      exact ⟨0, by simp [s]⟩
  have chosen : chooseEstimate 2 s 0 = 100 := by simp [chooseEstimate, seen, midpoint]
  have first : ¬ stopGuard 2 1 s 0 := by simp [stopGuard]
  rw [checkAt_phase (r := 0) rfl rfl, ite_eq_right first, chosen]

/-- With one surviving port, the executable program still terminates on a fair
schedule even when the two input values are far apart. -/
example :
    let M := machine 2 1
    let input : Fin 2 → ℝ := fun i => if i = 0 then 17 else -1000000
    let cuts := StoppingSchedule.Machine.finiteCuts (Schedule.const (0 : Fin 2))
    ∃ k, StoppingRMWAgreement.DecideAt (M.trace input cuts) 0 k := by
  intro M input cuts
  have waitFree := (theorem_12_14 2 1 (by norm_num)).2
    (M.trace input cuts) (M.trace_isFairTrace input cuts) (M.trace_wellFormed input cuts)
  apply waitFree
  · intro i
    obtain ⟨k, event⟩ := M.trace_has_input input cuts i
    exact ⟨k, input i, event⟩
  · exact M.cofinal_survives input cuts (cofinal_const 0)


#print axioms ApproximateAgreement.theorem_12_14
#print axioms ApproximateAgreement.trace_per_port_progress
#print axioms ApproximateAgreement.Kernel.History.phaseDiam_initDiam_pow
#print axioms ApproximateAgreement.Kernel.History.pub_in_decision_interval

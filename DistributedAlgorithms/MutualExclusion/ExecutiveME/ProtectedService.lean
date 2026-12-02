import DistributedAlgorithms.MutualExclusion.ExecutiveME.SweepExit
import DistributedAlgorithms.MutualExclusion.ExecutiveME.SleepService

/-! Entry for an executive after the sweep, and service for the users it wakes. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

def BufferAdvance (r : ClosedRun U) : Prop :=
  ∀ k i, pcAt (r.stateAt k) i = .buf →
    (∀ l ≥ k, ∀ j, ¬ (pcAt (r.stateAt l) j).isSweeping) →
    ∃ l ≥ k, pcAt (r.stateAt l) i = .main ∨ pcAt (r.stateAt l) i = .asleep

private theorem pastSweep_not_asleep (run : r.IsExecution (closed (machine n) U))
    {l : Nat} {e : Fin n} (past : PastSweep (procAt (r.stateAt l) e))
    (asleep : pcAt (r.stateAt l) e = .asleep) : False := by
  have shape := globalShape_localSteps (snapshot_path run l) e
  change ProcShape (procAt (r.stateAt l) e) at shape
  simp [ProcShape, asleep] at shape
  exact (Nat.ne_of_gt past.2.2.2.2) shape.2.2.2.1

theorem pastSweepService (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    (advance : BufferAdvance r) {k : Nat} {e : Fin n}
    (initial : PastSweep (procAt (r.stateAt k) e)) :
    ∃ l ≥ k, ReplyAt r l e .grant := by
  by_contra denied
  have processFair := processFair_of_partition classes fair.2
  have past := pastSweep_persists fair.1 initial (fun l le he => denied ⟨l,le,he⟩)
  have fromBuf : ∀ m ≥ k, pcAt (r.stateAt m) e = .buf → False := by
    intro m km buffered
    obtain ⟨l, ml, promoted | asleep⟩ := advance m e buffered (fun l ml j sweeping => by
      have hd := no_sweep_while_pastSweep hn (fair.1.reachable_at l) (past l (km.trans ml)) j
      exact sweeping.elim hd.1 (fun h => h.elim hd.2.1 hd.2.2))
    · obtain ⟨q, lq, output⟩ := mainService hn classes fair returns promoted
      exact denied ⟨q, km.trans (ml.trans lq), output⟩
    · exact pastSweep_not_asleep fair.1 (past l (km.trans ml)) asleep
  have fromRestore : ∀ m ≥ k, ∀ msg, pcAt (r.stateAt m) e = .restore msg → False := by
    intro m km msg restore
    obtain ⟨l,ml, buffered | asleep⟩ := restoreEventually hn fair.1 processFair restore
    · exact fromBuf l (km.trans ml) buffered
    · exact pastSweep_not_asleep fair.1 (past l (km.trans ml)) asleep
  cases stage : pcAt (r.stateAt k) e with
  | enter =>
    obtain ⟨l,kl,result⟩ := enterEventually hn fair.1 processFair stage
    rcases result with ready | buffered | asleep | work | ⟨msg,restore⟩
    · obtain ⟨q,lq,output⟩ := eventually_reply_from_ready fair.1 processFair (b := .grant) ready
      exact denied ⟨q,kl.trans lq,output⟩
    · exact fromBuf l kl buffered
    · exact pastSweep_not_asleep fair.1 (past l kl) asleep
    · exact (past l kl).2.1 work
    · exact fromRestore l kl msg restore
  | buf => exact fromBuf k (Nat.le_refl k) stage
  | restore msg => exact fromRestore k (Nat.le_refl k) msg stage
  | main => exact denied (mainService hn classes fair returns stage)
  | recvState => exact denied (receiverService hn fair.1 processFair stage)
  | emitCrit => exact denied (eventually_reply_from_ready fair.1 processFair (b := .grant) stage)
  | asleep => exact pastSweep_not_asleep fair.1 initial stage
  | execWork => exact initial.2.1 stage
  | execWaitStop => exact initial.2.2.1 stage
  | execOwnFree => exact initial.2.2.2.1 stage
  | _ =>
    have region := initial.1
    change (pcAt (r.stateAt k) e).region = .trying at region
    rw [stage] at region
    cases region

theorem executiveTryingService (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    (advance : BufferAdvance r) {k : Nat} {e : Fin n}
    (trying : At r k e = .trying) (active : isActiveExec (procAt (r.stateAt k) e)) :
    ∃ l ≥ k, ReplyAt r l e .grant := by
  by_cases sweep : (pcAt (r.stateAt k) e).isSweeping
  · obtain ⟨m,km,past,_⟩ := finishedSweep hn fair.1 (processFair_of_partition classes fair.2) sweep
    obtain ⟨l,ml,output⟩ := pastSweepService hn classes fair returns advance past
    exact ⟨l, km.trans ml, output⟩
  · have localTrying : (pcAt (r.stateAt k) e).region = .trying :=
      (regionAligned_reachable (fair.1.reachable_at k) e).symm.trans trying
    have noWork : pcAt (r.stateAt k) e ≠ .execWork := fun h => sweep (.inl h)
    have noWait : pcAt (r.stateAt k) e ≠ .execWaitStop := fun h => sweep (.inr (.inl h))
    have noOwn : pcAt (r.stateAt k) e ≠ .execOwnFree := fun h => sweep (.inr (.inr h))
    have sleep : 0 < (procAt (r.stateAt k) e).sleepers := by
      rcases active with work | wait | own | waking | positive
      · exact (noWork work).elim
      · exact (noWait wait).elim
      · exact (noOwn own).elim
      · change pcAt (r.stateAt k) e = .supWaitAckWake at waking
        rw [waking] at localTrying
        cases localTrying
      · exact positive
    exact pastSweepService hn classes fair returns advance ⟨localTrying,noWork,noWait,noOwn,sleep⟩

theorem asleepService (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    (advance : BufferAdvance r) {k : Nat} {i : Fin n}
    (asleep : pcAt (r.stateAt k) i = .asleep) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  obtain ⟨e, active⟩ := asleep_has_active_exec hn (snapshot_path fair.1 k) asleep
  have processFair := processFair_of_partition classes fair.2
  obtain ⟨l,kl,retired⟩ := executiveEventuallyInactive_of_tryService fair.1 processFair returns
    (fun _ _ trying act => executiveTryingService hn classes fair returns advance trying act) active
  obtain ⟨m,km,awoke⟩ := asleepEventuallyMain_of_retirement hn fair.1 kl asleep active retired
  obtain ⟨q,mq,output⟩ := mainService hn classes fair returns awoke
  exact ⟨q,km.trans mq,output⟩

end DistributedAlgorithms.MutualExclusion.ExecutiveME

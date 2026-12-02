import DistributedAlgorithms.MutualExclusion.ExecutiveME.AfterSweep
import DistributedAlgorithms.MutualExclusion.ExecutiveME.Sweep

/-! At its sweep's end the executive either re-registers or has resolved
every buffered request before reserving a direct grant. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

theorem proc_buf_zero_of_not_owner_not_recv {p : ProcState}
    (shape : ProcShape p) (owner : p.pc.isOwner = false) (recv : p.pc.isReceiver = false) :
    p.buf = 0 := by
  rcases p with ⟨pc,buf,main,debt,sleepers,held⟩
  cases pc <;> simp_all [ProcShape, PC.isOwner, PC.isReceiver]

theorem proc_debt_zero_of_no_sweep {p : ProcState}
    (shape : ProcShape p) (noSweep : ¬ p.pc.isSweeping) : p.debt = 0 := by
  rcases p with ⟨pc,buf,main,debt,sleepers,held⟩
  cases pc <;> simp_all [ProcShape, PC.isSweeping]

theorem procBufMsgCredit_zero_of_carrierTag_none {p : ProcState}
    (shape : ProcShape p) (none : p.carrierTag = Option.none) :
    procBufMsgCredit p = 0 := by
  rcases p with ⟨pc,buf,main,debt,sleepers,held⟩
  cases pc <;>
    simp_all [ProcShape, ProcState.carrierTag, procBufMsgCredit, optBufCredit, PC.restoredMsg]

/-- If an owner holds the zero count without any ordinary exchange or sweeping
process, its local buffer count accounts for the entire buffer. -/
theorem bufCount_eq_owner_buf {s : LocalConfig n} {owner : Fin n}
    (shape : GlobalShape s.proc) (balanced : globalBal s.proc s.cell = 0)
    (own : UniqueOwner s owner) (recv : NoReceiver s) (quiet : ActiveTag s none)
    (cell : s.cell = .count (finZero n))
    (noSweep : ∀ i, ¬ (s.proc i).pc.isSweeping) :
    bufProcCount s.proc = (s.proc owner).buf := by
  have counts := buf_card_eq_of_globalBal_zero (f := s.proc) (cell := s.cell)
    (congrArg Balance.buf balanced)
  have debts : (∑ i : Fin n, (s.proc i).debt) = 0 :=
    Finset.sum_eq_zero (fun i _ => proc_debt_zero_of_no_sweep (shape i) (noSweep i))
  have carriers : (∑ i : Fin n, procBufMsgCredit (s.proc i)) = 0 :=
    Finset.sum_eq_zero (fun i _ => procBufMsgCredit_zero_of_carrierTag_none (shape i) (quiet.2 i))
  have physical : cellBufCredit s.cell = 0 := by rw [cell]; rfl
  have sole : (∑ i : Fin n, (s.proc i).buf) = (s.proc owner).buf := by
    have separate := Finset.add_sum_erase Finset.univ (fun i => (s.proc i).buf) (Finset.mem_univ owner)
    have others : (∑ i ∈ (Finset.univ : Finset (Fin n)).erase owner, (s.proc i).buf) = 0 :=
      Finset.sum_eq_zero (fun i member => proc_buf_zero_of_not_owner_not_recv
        (shape i) (own.2 i (Finset.ne_of_mem_erase member)) (recv i))
    rw [others, Nat.add_zero] at separate
    exact separate.symm
  omega

theorem finishedSweep (hn : 2 ≤ n) (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {e : Fin n}
    (start : (pcAt (r.stateAt k) e).isSweeping) :
    ∃ l ≥ k, PastSweep (procAt (r.stateAt l) e) ∧
      (pcAt (r.stateAt l) e = .enter ∨
        (pcAt (r.stateAt l) e = .emitCrit ∧ ∀ i, pcAt (r.stateAt l) i ≠ .buf)) := by
  have steps : ClosedRunSteps r := by
    constructor
    · intro l a t event
      exact ⟨run.2 l a t event, by simp [Path.stateAt, event]⟩
    · intro l quiet
      simp [Path.stateAt, quiet]
  obtain ⟨m, km, _, _, exit, _, sleepers, buf, _, _, _⟩ :=
    sweep_terminates_of_localSteps hn (fun _ => phase_localSteps) steps
      (snapshot_path run) fair start
  have past : PastSweep (procAt (r.stateAt (m+1)) e) := by
    rcases exit with pc | ⟨pc,_⟩
    · simp [PastSweep, pc, PC.region, sleepers]
    · simp [PastSweep, pc, PC.region, sleepers]
  refine ⟨m+1, km.trans (Nat.le_succ m), past, ?_⟩
  rcases exit with enter | ⟨ready,cell⟩
  · exact .inl enter
  · refine .inr ⟨ready, ?_⟩
    intro i buffered
    have reached := snapshot_path run (m+1)
    have phase := phase_localSteps reached
    have ⟨owner, quiet, recv⟩ := phase.of_emitCrit (o := e) ready
    have noSweep : ∀ j, ¬ ((snapshot (r.stateAt (m+1))).proc j).pc.isSweeping := by
      intro j
      have absent := no_sweep_while_pastSweep hn (run.reachable_at (m+1)) past j
      exact fun sweeping => sweeping.elim absent.1 (fun h => h.elim absent.2.1 absent.2.2)
    have tally := bufCount_eq_owner_buf (globalShape_localSteps reached)
      (globalBal_localSteps hn reached) owner recv quiet cell noSweep
    change ((snapshot (r.stateAt (m+1))).proc i).pc = .buf at buffered
    have positive : 0 < bufProcCount (snapshot (r.stateAt (m+1))).proc :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [PC.inBuffer, buffered]⟩⟩
    change ((snapshot (r.stateAt (m+1))).proc e).buf = 0 at buf
    omega

end DistributedAlgorithms.MutualExclusion.ExecutiveME

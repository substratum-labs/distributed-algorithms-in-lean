import DistributedAlgorithms.MutualExclusion.ExecutiveME.ProtectedService
import DistributedAlgorithms.MutualExclusion.ExecutiveME.Reentry

/-! Individual entry service by following each Executive request through
registration, buffering, sleeping, the main cohort, and the grant. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

def Draining (pc : PC) : Prop :=
  pc = .supWaitAckMain ∨ pc = .supDrain

def BufferedNoIdle (r : ClosedRun U) : Prop :=
  ∀ l i, pcAt (r.stateAt l) i = .buf →
    (∀ j, ¬ (pcAt (r.stateAt l) j).isSweeping) →
    (snapshot (r.stateAt l)).cell ≠ .idle

def DrainPersistence (r : ClosedRun U) : Prop :=
  ∀ a b, a ≤ b → ∀ i j, Draining (pcAt (r.stateAt a) j) →
    (∀ l, a ≤ l → l < b → pcAt (r.stateAt l) i = .buf ∧
      ∀ w, ¬ (pcAt (r.stateAt l) w).isSweeping) →
    Draining (pcAt (r.stateAt b) j)

/-- Without a grant of its own, a buffer waiter can leave the buffer only by
joining main or accepting STOP. -/
theorem bufferEventually_of_transition (run : r.IsExecution (closed (machine n) U))
    {k l : Nat} {i : Fin n} (kl : k ≤ l) (buffered : pcAt (r.stateAt k) i = .buf)
    (left : pcAt (r.stateAt l) i ≠ .buf) :
    ∃ m ≥ k, pcAt (r.stateAt m) i = .main ∨ pcAt (r.stateAt m) i = .asleep := by
  obtain ⟨m,km,_,still,a,t,_,step,after,departed⟩ :=
    exists_stage_change (P := fun s => pcAt s i = .buf) run kl buffered left
  refine ⟨m+1,km.trans (Nat.le_succ m),?_⟩
  rw [after]
  rcases pending_try_step (congrArg PC.region still) (by rw [still]; decide) step with keep | rmw
  · exact (departed ((congrArg ProcState.pc keep).trans still)).elim
  · have eq := congrArg (fun x : ProcState × CellVal n => x.1.pc) rmw
    change pcAt t i = _ at eq
    rw [eq]
    have out := fun h => departed (eq.trans h)
    change (procAt (r.stateAt m) i).pc = .buf at still
    generalize procAt (r.stateAt m) i = p at still out ⊢
    generalize (snapshot (r.stateAt m)).cell = cell at out ⊢
    rcases p with ⟨pc,buf,main,debt,sleepers,held⟩
    change pc = .buf at still
    subst pc
    cases cell with
    | idle => exact (out rfl).elim
    | count _ => exact (out rfl).elim
    | msg msg =>
      cases msg with
      | enterMain => exact .inl rfl
      | sleep =>
        by_cases zero : sleepers = 0
        · exact .inr (by simp [rmwStep, zero])
        · exact (out (by simp [rmwStep, zero])).elim
      | _ => exact (out rfl).elim

private theorem no_buffer_suffix_after_sweep (hn : 2 ≤ n)
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    (advance : BufferAdvance r) (noIdle : BufferedNoIdle r) (drain : DrainPersistence r)
    {k : Nat} {i e : Fin n} (waits : ∀ l ≥ k, pcAt (r.stateAt l) i = .buf)
    (past : PastSweep (procAt (r.stateAt k) e)) (reentry : pcAt (r.stateAt k) e = .enter) :
    False := by
  classical
  have eventually := pastSweepService hn classes fair returns advance past
  let g := Nat.find eventually
  obtain ⟨kg,t,event⟩ : k ≤ g ∧ ReplyAt r g e .grant := Nat.find_spec eventually
  have unserved : ∀ l ≥ k, l < g → ¬ ReplyAt r l e .grant :=
    fun l kl lg output => Nat.find_min eventually lg ⟨kl,output⟩
  have stages := pastSweep_until fair.1 past unserved
  have noSweep : ∀ l ≥ k, l ≤ g → ∀ j, ¬ (pcAt (r.stateAt l) j).isSweeping := by
    intro l kl lg j sweep
    have no := no_sweep_while_pastSweep hn (fair.1.reachable_at l) (stages l kl lg) j
    exact sweep.elim no.1 (fun h => h.elim no.2.1 no.2.2)
  have claim := fair.1.2 g ⟨e,.port .output .grant⟩ t event
  have ready : pcAt (r.stateAt g) e = .emitCrit := claim.1.1.1.1
  have noDrain : ∀ l ≥ k, l ≤ g → ∀ j, ¬ Draining (pcAt (r.stateAt l) j) := by
    intro l kl lg j draining
    have dg := drain l g lg i j draining
      (fun m lm mg => ⟨waits m (kl.trans lm), noSweep m (kl.trans lm) (Nat.le_of_lt mg)⟩)
    have eOwn : (pcAt (r.stateAt g) e).isOwner = true := by rw [ready]; rfl
    have jOwn : (pcAt (r.stateAt g) j).isOwner = true := by
      rcases dg with hpc | hpc <;> rw [hpc] <;> rfl
    have eq := owner_unique_localSteps (snapshot_path fair.1 g) jOwn eOwn
    rw [eq, ready] at dg
    rcases dg with impossible | impossible <;> cases impossible
  have noPromote : ∀ l ≥ k, l < g → (snapshot (r.stateAt l)).cell ≠ .msg .enterMain := by
    intro l kl lg cell
    have phase := phase_localSteps (snapshot_path fair.1 l)
    obtain ⟨j, _, waiting, _, _⟩ := phase.of_cell_enterMain cell
    exact noDrain l kl (Nat.le_of_lt lg) j (.inl waiting)
  have stays := beforeMain_until fair.1 (stop := g) (e := e) (.inl reentry) stages
    (fun l kl lg => noIdle l i (waits l kl) (noSweep l kl (Nat.le_of_lt lg)))
    noPromote g kg (Nat.le_refl g)
  exact stays.ne_emitCrit ready

theorem bufferService (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    (advance : BufferAdvance r) (noIdle : BufferedNoIdle r) (drain : DrainPersistence r)
    {k : Nat} {i : Fin n} (buffered : pcAt (r.stateAt k) i = .buf) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  obtain ⟨m,km,main | asleep⟩ :
      ∃ m ≥ k, pcAt (r.stateAt m) i = .main ∨ pcAt (r.stateAt m) i = .asleep := by
    by_cases sweepOccurs : ∃ l ≥ k, ∃ j, (pcAt (r.stateAt l) j).isSweeping
    · obtain ⟨a,ka,e,sweeping⟩ := sweepOccurs
      by_contra denied
      have waits : ∀ l ≥ k, pcAt (r.stateAt l) i = .buf := by
        intro l le
        by_contra left
        exact denied (bufferEventually_of_transition fair.1 le buffered left)
      obtain ⟨b,ab,past, reentry | ⟨_,notBuf⟩⟩ :=
        finishedSweep hn fair.1 (processFair_of_partition classes fair.2) sweeping
      · exact no_buffer_suffix_after_sweep hn classes fair returns advance noIdle drain
          (fun l bl => waits l (ka.trans (ab.trans bl))) past reentry
      · exact notBuf i (waits b (ka.trans ab))
    · apply advance k i buffered
      intro l kl j sweep
      exact sweepOccurs ⟨l,kl,j,sweep⟩
  · obtain ⟨l,ml,output⟩ := mainService hn classes fair returns main
    exact ⟨l,km.trans ml,output⟩
  · obtain ⟨l,ml,output⟩ := asleepService hn classes fair returns advance asleep
    exact ⟨l,km.trans ml,output⟩

/-- Stage composition for the lockout-free entry theorem. -/
theorem executiveEntryService_large (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    (advance : BufferAdvance r) (noIdle : BufferedNoIdle r) (drain : DrainPersistence r) :
    IndividualService r .grant := by
  intro k i trying
  have processFair := processFair_of_partition classes fair.2
  have localTrying : (pcAt (r.stateAt k) i).region = .trying :=
    (regionAligned_reachable (fair.1.reachable_at k) i).symm.trans trying
  have fromRestore : ∀ m ≥ k, ∀ msg, pcAt (r.stateAt m) i = .restore msg →
      ∃ l ≥ k, ReplyAt r l i .grant := by
    intro m km msg carrying
    obtain ⟨b,mb,buffered | asleep⟩ := restoreEventually hn fair.1 processFair carrying
    · obtain ⟨l,bl,output⟩ := bufferService hn classes fair returns advance noIdle drain buffered
      exact ⟨l,km.trans (mb.trans bl),output⟩
    · obtain ⟨l,bl,output⟩ := asleepService hn classes fair returns advance asleep
      exact ⟨l,km.trans (mb.trans bl),output⟩
  have fromSweep : ∀ m ≥ k, (pcAt (r.stateAt m) i).isSweeping →
      ∃ l ≥ k, ReplyAt r l i .grant := by
    intro m km sweep
    have tryNow : At r m i = .trying :=
      (regionAligned_reachable (fair.1.reachable_at m) i).trans sweep.region_trying
    obtain ⟨l,ml,output⟩ :=
      executiveTryingService hn classes fair returns advance tryNow sweep.isActiveExec
    exact ⟨l,km.trans ml,output⟩
  cases stage : pcAt (r.stateAt k) i with
  | enter =>
    obtain ⟨m,km,result⟩ := enterEventually hn fair.1 processFair stage
    rcases result with ready | buffered | asleep | sweep | ⟨msg,carrying⟩
    · obtain ⟨l,ml,output⟩ := eventually_reply_from_ready fair.1 processFair (b := .grant) ready
      exact ⟨l,km.trans ml,output⟩
    · obtain ⟨l,ml,output⟩ := bufferService hn classes fair returns advance noIdle drain buffered
      exact ⟨l,km.trans ml,output⟩
    · obtain ⟨l,ml,output⟩ := asleepService hn classes fair returns advance asleep
      exact ⟨l,km.trans ml,output⟩
    · exact fromSweep m km (.inl sweep)
    · exact fromRestore m km msg carrying
  | execWork => exact fromSweep k (Nat.le_refl k) (.inl stage)
  | execWaitStop => exact fromSweep k (Nat.le_refl k) (.inr (.inl stage))
  | execOwnFree => exact fromSweep k (Nat.le_refl k) (.inr (.inr stage))
  | asleep => exact asleepService hn classes fair returns advance stage
  | restore m => exact fromRestore k (Nat.le_refl k) m stage
  | buf => exact bufferService hn classes fair returns advance noIdle drain stage
  | main => exact mainService hn classes fair returns stage
  | recvState => exact receiverService hn fair.1 processFair stage
  | emitCrit => exact eventually_reply_from_ready fair.1 processFair (b := .grant) stage
  | _ => rw [stage] at localTrying; cases localTrying

end DistributedAlgorithms.MutualExclusion.ExecutiveME

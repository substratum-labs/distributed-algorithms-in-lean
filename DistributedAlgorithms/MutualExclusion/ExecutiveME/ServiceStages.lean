import DistributedAlgorithms.MutualExclusion.ExecutiveME.Progress
import DistributedAlgorithms.MutualExclusion.BufferMainME.Quiet

/-! Movement from the designated handoff receiver to its own grant. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

theorem exists_stage_change (run : r.IsExecution (closed (machine n) U))
    {P : Config U → Prop} {k l : Nat} (kl : k ≤ l)
    (initial : P (r.stateAt k)) (final : ¬ P (r.stateAt l)) :
    ∃ m, k ≤ m ∧ m < l ∧ P (r.stateAt m) ∧
      ∃ a t, r.events.get? m = some (a,t) ∧
        (closed (machine n) U).step (r.stateAt m) a t ∧
        r.stateAt (m+1) = t ∧ ¬ P t := by
  classical
  have changed : ∃ j, k ≤ j ∧ ¬ P (r.stateAt j) := ⟨l, kl, final⟩
  let j := Nat.find changed
  have notP : k ≤ j ∧ ¬ P (r.stateAt j) := Nat.find_spec changed
  have jl : j ≤ l := Nat.find_min' changed ⟨kl, final⟩
  have kj : k < j := by
    have ne : j ≠ k := fun h => notP.2 (h.symm ▸ initial)
    omega
  obtain ⟨m, jm⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have km : k ≤ m := by omega
  have ml : m < l := by omega
  have before : P (r.stateAt m) := by
    by_contra absent
    exact Nat.find_min changed (show m < j by omega) ⟨km, absent⟩
  have after : ¬ P (r.stateAt (m + 1)) := by simpa [jm] using notP.2
  cases event : r.events.get? m with
  | none =>
    rw [show r.stateAt (m+1) = r.stateAt m by simp [Path.stateAt, event]] at after
    exact (after before).elim
  | some e =>
    obtain ⟨a,t⟩ := e
    have equal : r.stateAt (m+1) = t := by simp [Path.stateAt, event]
    rw [equal] at after
    exact ⟨m, km, ml, before, a, t, event, run.2 m a t event, equal, after⟩

private theorem receiver_disallows_holder_or_grant {s : Config U}
    (reachable : Reachable (machine n) U s) {i j : Fin n}
    (receiver : pcAt s i = .recvState)
    (other : pcAt s j = .inCrit ∨ pcAt s j = .emitCrit) : False := by
  have hphase := phase_localSteps (snapshot_reachable reachable)
  have hi : ((snapshot s).proc i).pc = .recvState := receiver
  rcases other with critical | granting
  · have absent := (hphase.of_inCrit (o := j) critical).2.2 i
    simp [hi, PC.isReceiver] at absent
  · have absent := (hphase.of_emitCrit (o := j) granting).2.2 i
    simp [hi, PC.isReceiver] at absent

/-- An actor still trying and not ready to grant either keeps its local state
or takes the actual RMW selected by the prestate. -/
theorem pending_try_step {s t : Config U} {a : Label (signature n)} {i : Fin n}
    (trying : (pcAt s i).region = .trying) (notReady : pcAt s i ≠ .emitCrit)
    (st : (closed (machine n) U).step s a t) :
    procAt t i = procAt s i ∨
      (procAt t i, (snapshot t).cell) = rmwStep (procAt s i) (snapshot s).cell := by
  obtain ⟨j,op⟩ := a
  by_cases actor : j = i
  · subst j
    cases op with
    | port d b =>
      have effect := st.1.1.1
      have notRem : pcAt s i ≠ .rem := fun h => by rw [h] at trying; cases trying
      have notCrit : pcAt s i ≠ .inCrit := fun h => by rw [h] at trying; cases trying
      have notDone : pcAt s i ≠ .emitRem := fun h => by rw [h] at trying; cases trying
      cases d with
      | input =>
        change portStep (d := .input) b (procAt s i) (procAt t i) at effect
        cases b <;> simp [portStep, notRem, notCrit] at effect <;> exact .inl effect
      | output =>
        change portStep (d := .output) b (procAt s i) (procAt t i) at effect
        cases b <;> simp [portStep, notReady, notDone] at effect
    | access x a =>
      cases x
      cases a
      exact .inr st.1.1.2.1.2
    | internal a => exact nomatch a
    | user a => exact nomatch a
  · exact .inl (st.1.2 i (Ne.symm actor))

private theorem receiver_step {s t : Config U} {a : Label (signature n)} {i : Fin n}
    (receiver : pcAt s i = .recvState)
    (st : (closed (machine n) U).step s a t) :
    pcAt t i = .recvState ∨ pcAt t i = .emitCrit := by
  have effect := pending_try_step (congrArg PC.region receiver)
    (by rw [receiver]; decide) st
  rcases effect with unchanged | rmw
  · exact .inl ((congrArg ProcState.pc unchanged).trans receiver)
  · have pcEq := congrArg (fun p : ProcState × CellVal n => p.1.pc) rmw
    change pcAt t i = _ at pcEq
    rw [pcEq]
    have eval : ∀ p : ProcState, p.pc = .recvState → ∀ c : CellVal n,
        (rmwStep p c).1.pc = .recvState ∨ (rmwStep p c).1.pc = .emitCrit := by
      rintro ⟨pc,buf,main,debt,sleepers,held⟩ h c
      cases h
      cases c with
      | idle => exact .inl rfl
      | count c =>
        by_cases pos : c.val > 0 <;> simp [rmwStep, pos]
      | msg m => cases m <;> simp [rmwStep]
    exact eval _ receiver _

theorem receiverService (hn : 2 ≤ n) (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n}
    (receiver : pcAt (r.stateAt k) i = .recvState) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  have trying : At r k i = .trying :=
    (regionAligned_reachable (run.reachable_at k) i).trans (congrArg PC.region receiver)
  have noCrit : ∀ j, At r k j ≠ .critical := by
    intro j hc
    have region := (regionAligned_reachable (run.reachable_at k) j).symm.trans hc
    change (pcAt (r.stateAt k) j).region = .critical at region
    have pc : pcAt (r.stateAt k) j = .inCrit := by
      cases hp : pcAt (r.stateAt k) j <;> simp [hp, PC.region] at region ⊢
    exact receiver_disallows_holder_or_grant (run.reachable_at k) receiver (.inl pc)
  obtain ⟨l,kl,j,t,event⟩ := entryProgress_large hn run fair ⟨i,trying⟩ noCrit
  have grant := run.2 l ⟨j,.port .output .grant⟩ t event
  have ready : pcAt (r.stateAt l) j = .emitCrit := grant.1.1.1.1
  have notReceiver : pcAt (r.stateAt l) i ≠ .recvState :=
    fun h => receiver_disallows_holder_or_grant (run.reachable_at l) h (.inr ready)
  obtain ⟨m,km,_,isReceiver,a,post,_,step,after,left⟩ :=
    exists_stage_change (P := fun s => pcAt s i = .recvState) run kl receiver notReceiver
  have hReady : pcAt (r.stateAt (m+1)) i = .emitCrit := by
    rw [after]
    exact (receiver_step isReceiver step).resolve_left left
  obtain ⟨q, mq, reply⟩ := eventually_reply_from_ready run fair (b := .grant) hReady
  exact ⟨q, km.trans ((Nat.le_succ m).trans mq), reply⟩

/-- A captured message blocks any grant until its carrier restores the tag.
The carrier then joins the buffer, or goes to sleep upon receiving STOP. -/
theorem restoreEventually (hn : 2 ≤ n) (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n} {msg : Msg}
    (restore : pcAt (r.stateAt k) i = .restore msg) :
    ∃ l ≥ k, pcAt (r.stateAt l) i = .buf ∨ pcAt (r.stateAt l) i = .asleep := by
  have noCoexist {s : Config U} (hs : Reachable (machine n) U s)
      {j : Fin n} (carrying : pcAt s i = .restore msg)
      (owner : pcAt s j = .emitCrit ∨ pcAt s j = .inCrit) : False := by
    have phase := phase_localSteps (snapshot_reachable hs)
    have quiet : ActiveTag (snapshot s) none := by
      rcases owner with ready | critical
      · exact (phase.of_emitCrit (o := j) ready).2.1
      · exact (phase.of_inCrit (o := j) critical).2.1
    have absent := quiet.2 i
    change (ProcState.carrierTag (procAt s i)) = none at absent
    simp [ProcState.carrierTag, carrying] at absent
  have trying : At r k i = .trying :=
    (regionAligned_reachable (run.reachable_at k) i).trans (congrArg PC.region restore)
  have noCrit : ∀ j, At r k j ≠ .critical := by
    intro j critical
    have region : (pcAt (r.stateAt k) j).region = .critical :=
      (regionAligned_reachable (run.reachable_at k) j).symm.trans critical
    have pc : pcAt (r.stateAt k) j = .inCrit := by
      cases hp : pcAt (r.stateAt k) j <;> simp [hp, PC.region] at region ⊢
    exact noCoexist (run.reachable_at k) restore (.inr pc)
  obtain ⟨l,kl,j,t,event⟩ := entryProgress_large hn run fair ⟨i,trying⟩ noCrit
  have grant := run.2 l ⟨j,.port .output .grant⟩ t event
  have ready : pcAt (r.stateAt l) j = .emitCrit := grant.1.1.1.1
  have notRestore : pcAt (r.stateAt l) i ≠ .restore msg :=
    fun h => noCoexist (run.reachable_at l) h (.inl ready)
  obtain ⟨m,km,_,carrying,a,post,_,step,after,left⟩ :=
    exists_stage_change (P := fun s => pcAt s i = .restore msg) run kl restore notRestore
  refine ⟨m+1, km.trans (Nat.le_succ m), ?_⟩
  rw [after]
  have effect := pending_try_step (congrArg PC.region carrying) (by rw [carrying]; intro h; cases h) step
  rcases effect with unchanged | rmw
  · exact (left ((congrArg ProcState.pc unchanged).trans carrying)).elim
  · have pcEq := congrArg (fun p : ProcState × CellVal n => p.1.pc) rmw
    change pcAt post i = _ at pcEq
    have now : (rmwStep (procAt (r.stateAt m) i) (snapshot (r.stateAt m)).cell).1.pc
        ≠ .restore msg := fun h => left (pcEq.trans h)
    rw [pcEq]
    change (procAt (r.stateAt m) i).pc = .restore msg at carrying
    generalize procAt (r.stateAt m) i = p at carrying now ⊢
    generalize (snapshot (r.stateAt m)).cell = c at now ⊢
    cases p with
    | mk pc buf main debt sleepers held =>
      change pc = .restore msg at carrying
      subst pc
      cases c with
      | idle => exact (now rfl).elim
      | count c =>
        by_cases zero : c.val = 0
        · exact .inl (by simp [rmwStep, zero])
        · exact (now (by simp [rmwStep, zero])).elim
      | msg m =>
        cases m with
        | sleep =>
          by_cases hasSleepers : sleepers = 0
          · exact .inr (by simp [rmwStep, hasSleepers])
          · exact (now (by simp [rmwStep, hasSleepers])).elim
        | _ => exact (now rfl).elim

end DistributedAlgorithms.MutualExclusion.ExecutiveME

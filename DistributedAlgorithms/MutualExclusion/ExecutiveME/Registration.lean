import DistributedAlgorithms.MutualExclusion.ExecutiveME.ServiceStages

/-! Every requesting process takes its registration step in a fair execution. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

def RegistrationResult (pc : PC) : Prop :=
  pc = .emitCrit ∨ pc = .buf ∨ pc = .asleep ∨ pc = .execWork ∨ ∃ msg, pc = .restore msg

private theorem RegistrationResult.ne_enter {pc : PC} (h : RegistrationResult pc) :
    pc ≠ .enter := by
  intro eq
  subst eq
  simp [RegistrationResult] at h

private theorem enter_result (hn : 2 ≤ n) {s : LocalConfig n}
    (reached : LocalSteps (initLocalConfig n) s) {i : Fin n}
    (enter : (s.proc i).pc = .enter) :
    RegistrationResult (rmwStep (s.proc i) s.cell).1.pc := by
  have shape := globalShape_localSteps reached
  have phase := phase_localSteps reached
  have bal := globalBal_localSteps hn reached
  have exactExec := execInv_localSteps_of_phase hn (fun _ => phase_localSteps) reached
  cases hc : s.cell with
  | idle =>
    generalize hp : s.proc i = p at enter ⊢
    rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
    cases enter
    exact .inl rfl
  | count number =>
    by_cases lt : number.val < half n
    · have inc : number.val + 1 < half n + 1 := by omega
      generalize hp : s.proc i = p at enter ⊢
      rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
      cases enter
      exact .inr (.inl (by simp [rmwStep, inc]))
    · have noSleepers : (s.proc i).sleepers = 0 := by
        by_contra nonzero
        have active : isActiveExec (s.proc i) := .inr (.inr (.inr (.inr (by omega))))
        exact lt (exactExec.no_wrap_while_active shape bal phase hc enter active)
      have positive : 0 < half n := half_pos_of_two_le hn
      have noInc : ¬ number.val + 1 < half n + 1 := by omega
      generalize hp : s.proc i = p at enter noSleepers ⊢
      rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
      cases enter
      change sleepers = 0 at noSleepers
      exact .inr (.inr (.inr (.inl (by simp [rmwStep, noInc, noSleepers, positive]))))
  | msg msg =>
    by_cases sleep : msg = .sleep
    · subst msg
      obtain ⟨poster, hposter, unique⟩ := exactExec.stop_poster_unique_active hc
      have noSleepers : (s.proc i).sleepers = 0 := by
        by_contra nonzero
        have active : isActiveExec (s.proc i) := .inr (.inr (.inr (.inr (by omega))))
        have same := unique i active
        rw [← same, enter] at hposter
        rcases hposter with bad | bad <;> cases bad
      generalize hp : s.proc i = p at enter noSleepers ⊢
      rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
      cases enter
      change sleepers = 0 at noSleepers
      exact .inr (.inr (.inl (by simp [rmwStep, noSleepers])))
    · generalize hp : s.proc i = p at enter ⊢
      rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
      cases enter
      exact .inr (.inr (.inr (.inr ⟨msg, by simp [rmwStep, sleep]⟩)))

theorem enterEventually (hn : 2 ≤ n) (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n} (enter : pcAt (r.stateAt k) i = .enter) :
    ∃ l ≥ k, RegistrationResult (pcAt (r.stateAt l) i) := by
  have leaving : ∃ l ≥ k, pcAt (r.stateAt l) i ≠ .enter := by
    by_contra absent
    have stays : ∀ l ≥ k, pcAt (r.stateAt l) i = .enter := by
      intro l le
      by_contra h
      exact absent ⟨l, le, h⟩
    have enabled : ∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i := by
      intro l le
      apply enabled_iff_active.mpr
      rw [stays l le]
      exact .inl rfl
    obtain ⟨m, km, op, t, owned, event⟩ := fair i k enabled
    have step := run.2 m ⟨i,op⟩ t event
    have after : r.stateAt (m+1) = t := by simp [Path.stateAt, event]
    have effect := pending_try_step (congrArg PC.region (stays m km))
      (by rw [stays m km]; decide) step
    have actual : (procAt t i, (snapshot t).cell) =
        rmwStep (procAt (r.stateAt m) i) (snapshot (r.stateAt m)).cell := by
      cases op with
      | port d b =>
        cases d with
        | input => simp [processOp] at owned
        | output =>
          have port : portStep (d := .output) b (procAt (r.stateAt m) i) (procAt t i) := step.1.1.1
          cases b <;> have impossible := (stays m km).symm.trans port.1 <;> cases impossible
      | access x a =>
        cases x
        cases a
        exact step.1.1.2.1.2
      | internal a => exact nomatch a
      | user a => exact nomatch a
    have changed := enter_result hn (snapshot_path run m) (stays m km)
    have eq := congrArg (fun p : ProcState × CellVal n => p.1.pc) actual
    change pcAt t i = _ at eq
    have h := (stays (m+1) (km.trans (Nat.le_succ m)))
    rw [after, eq] at h
    exact changed.ne_enter h
  obtain ⟨l,kl,changed⟩ := leaving
  obtain ⟨m,km,_,still,a,t,_,step,after,left⟩ :=
    exists_stage_change (P := fun s => pcAt s i = .enter) run kl enter changed
  refine ⟨m+1, km.trans (Nat.le_succ m), ?_⟩
  rw [after]
  rcases pending_try_step (congrArg PC.region still) (by rw [still]; decide) step with keep | actual
  · exact (left ((congrArg ProcState.pc keep).trans still)).elim
  · have eq := congrArg (fun p : ProcState × CellVal n => p.1.pc) actual
    change pcAt t i = _ at eq
    rw [eq]
    exact enter_result hn (snapshot_path run m) still

end DistributedAlgorithms.MutualExclusion.ExecutiveME

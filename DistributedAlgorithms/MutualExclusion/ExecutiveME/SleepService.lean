import DistributedAlgorithms.MutualExclusion.ExecutiveME.WakeAccounting

/-! A sleeping process joins the main cohort before its executive can retire. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

theorem asleepEventuallyMain_of_retirement (hn : 2 ≤ n)
    (run : r.IsExecution (closed (machine n) U)) {k l : Nat} {i e : Fin n}
    (kl : k ≤ l) (asleep : pcAt (r.stateAt k) i = .asleep)
    (executive : isActiveExec (procAt (r.stateAt k) e))
    (retired : ¬ isActiveExec (procAt (r.stateAt l) e)) :
    ∃ m ≥ k, pcAt (r.stateAt m) i = .main := by
  obtain ⟨m, km, _, active, a, post, _, st, after, inactive⟩ :=
    exists_stage_change (P := fun s => isActiveExec (procAt s e)) run kl executive retired
  have allInactive : ∀ j, ¬ isActiveExec (procAt post j) := by
    obtain ⟨actor, op⟩ := a
    have ae : actor = e := by
      by_contra different
      have eq : procAt post e = procAt (r.stateAt m) e := st.1.2 e (Ne.symm different)
      exact inactive (eq.symm ▸ active)
    intro j hj
    by_cases je : j = e
    · subst j
      exact inactive hj
    · have frame : procAt post j = procAt (r.stateAt m) j :=
        st.1.2 j (fun eq => je (eq.trans ae))
      have before : isActiveExec (procAt (r.stateAt m) j) := frame ▸ hj
      have inv := execInv_localSteps_of_phase hn (fun _ => phase_localSteps) (snapshot_path run m)
      exact je (inv.unique j e before active)
  have notAsleep : pcAt (r.stateAt (m+1)) i ≠ .asleep := by
    intro h
    rw [after] at h
    have reach : Reachable (machine n) U post := by
      rw [← after]
      exact run.reachable_at (m+1)
    obtain ⟨j,jActive⟩ := asleep_has_active_exec hn (snapshot_reachable reach) h
    exact allInactive j jActive
  obtain ⟨p, kp, _, before, a', post', _, wakeStep, after', left⟩ :=
    exists_stage_change (P := fun s => pcAt s i = .asleep) run
      (km.trans (Nat.le_succ m)) asleep notAsleep
  refine ⟨p+1, kp.trans (Nat.le_succ p), ?_⟩
  rw [after']
  rcases pending_try_step (congrArg PC.region before) (by rw [before]; decide) wakeStep
      with unchanged | rmw
  · exact (left ((congrArg ProcState.pc unchanged).trans before)).elim
  · have eq := congrArg (fun p : ProcState × CellVal n => p.1.pc) rmw
    change pcAt post' i = _ at eq
    rw [eq]
    have departed := fun h => left (eq.trans h)
    change (procAt (r.stateAt p) i).pc = .asleep at before
    generalize procAt (r.stateAt p) i = prior at before departed ⊢
    generalize (snapshot (r.stateAt p)).cell = cell at departed ⊢
    rcases prior with ⟨pc,buf,main,debt,sleepers,held⟩
    change pc = .asleep at before
    subst pc
    cases cell with
    | idle => exact (departed rfl).elim
    | count _ => exact (departed rfl).elim
    | msg msg =>
      cases msg with
      | wake => rfl
      | _ => exact (departed rfl).elim

/-- Once service for a trying executive is established, every active executive
eventually relinquishes its role. An executive already in critical or exit
needs only the corresponding return and exit service. -/
theorem executiveEventuallyInactive_of_tryService
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    (returns : HoldersReturn r)
    (tryService : ∀ k e, At r k e = .trying → isActiveExec (procAt (r.stateAt k) e) →
      ∃ l ≥ k, ReplyAt r l e .grant)
    {k : Nat} {e : Fin n} (active : isActiveExec (procAt (r.stateAt k) e)) :
    ∃ l ≥ k, ¬ isActiveExec (procAt (r.stateAt l) e) := by
  have fromExit : ∀ m ≥ k, At r m e = .exit →
      ∃ l ≥ k, ¬ isActiveExec (procAt (r.stateAt l) e) := by
    intro m km exiting
    obtain ⟨l,ml,t,event⟩ := executive_exit_service run fair m e exiting
    refine ⟨l+1, km.trans (ml.trans (Nat.le_succ l)), ?_⟩
    rw [show r.stateAt (l+1) = t by simp [Path.stateAt,event]]
    have step := run.2 l ⟨e,.port .output .done⟩ t event
    have done : procAt t e = initProc := step.1.1.1.2
    rw [done]
    simp [initProc,isActiveExec]
  have fromCrit : ∀ m ≥ k, At r m e = .critical →
      ∃ l ≥ k, ¬ isActiveExec (procAt (r.stateAt l) e) := by
    intro m km critical
    obtain ⟨l,ml,t,event⟩ := returns m e critical
    have step := run.2 l ⟨e,.port .input .release⟩ t event
    have region : regionAt U t e = .exit := (U.sends step.2.1).2
    apply fromExit (l+1) (km.trans (ml.trans (Nat.le_succ l)))
    change regionAt U (r.stateAt (l+1)) e = .exit
    rw [show r.stateAt (l+1) = t by simp [Path.stateAt,event]]
    exact region
  cases region : At r k e with
  | trying =>
    obtain ⟨l,kl,t,event⟩ := tryService k e region active
    have step := run.2 l ⟨e,.port .output .grant⟩ t event
    have target : regionAt U t e = .critical := U.receives step.2.1
    apply fromCrit (l+1) (kl.trans (Nat.le_succ l))
    change regionAt U (r.stateAt (l+1)) e = .critical
    rw [show r.stateAt (l+1) = t by simp [Path.stateAt,event]]
    exact target
  | critical => exact fromCrit k (Nat.le_refl k) region
  | exit => exact fromExit k (Nat.le_refl k) region
  | remainder =>
    have localRegion : (pcAt (r.stateAt k) e).region = .remainder :=
      (regionAligned_reachable (run.reachable_at k) e).symm.trans region
    have rem : pcAt (r.stateAt k) e = .rem := by
      cases pc : pcAt (r.stateAt k) e <;> simp [pc, PC.region] at localRegion ⊢
    have shape := globalShape_localSteps (snapshot_path run k) e
    change ProcShape (procAt (r.stateAt k) e) at shape
    simp [ProcShape, rem] at shape
    simp [isActiveExec, rem, shape.2.2.2.1] at active

end DistributedAlgorithms.MutualExclusion.ExecutiveME

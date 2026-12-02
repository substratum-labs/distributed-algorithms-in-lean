import DistributedAlgorithms.MutualExclusion.BufferMainME.ProgressRank

/-! Entry and exit progress for BufferMainME under weak process-task fairness. -/

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

variable {n : Nat}

theorem bufferMainME_entryProgress_of_processFair {U : Collection (signature n)}
    {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) (k : Nat) (trying : ∃ i, At r k i = .trying)
    (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  by_contra failure
  have noGrant l (hl : k ≤ l) (h : Emits r l .grant) : False := failure ⟨l, hl, h⟩
  obtain ⟨i, hi⟩ := trying
  have persists := trying_on_no_grant run hi (fun l hl h => noGrant l hl (emits_of_replyAt h))
  have clear := no_critical_on_no_grant run noHolder noGrant
  have noCrit i : pcAt (r.stateAt k) i ≠ .inCrit := by
    intro hp
    apply noHolder i
    show regionAt U (r.stateAt k) i = .critical
    rw [(path_inv run k).regionSync i, hp]
    rfl
  obtain ⟨m, hm, quiet⟩ := eventually_quietSuffix_of_no_inCrit run fair noGrant noCrit
  exact no_active_quiet_grant_free_suffix run fair quiet
    (fun l hl => noGrant l (hm.trans hl))
    (fun l hl => clear l (hm.trans hl))
    (fun l hl => ⟨i, Or.inl (persists l (hm.trans hl))⟩)

/-- An exiting user receives its own done output. No holder-return premise is
needed for exit service. -/
theorem bufferMainME_individualExitService_of_processFair {U : Collection (signature n)}
    {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r) :
    IndividualService r .done := by
  intro k i exiting
  by_contra failure
  have noDone l (hl : k ≤ l) (h : ReplyAt r l i .done) : False := failure ⟨l, hl, h⟩
  have stays := exiting_on_no_done run exiting noDone
  have region l (hl : k ≤ l) : (pcAt (r.stateAt l) i).region = .exit :=
    ((path_inv run l).regionSync i).symm.trans (stays l hl)
  have supervisor l (hl : k ≤ l) :
      (pcAt (r.stateAt l) i).isSup = true ∧ (pcAt (r.stateAt l) i).canAbsorb = true := by
    apply pc_is_exit_supervisor (region l hl)
    intro ready
    obtain ⟨m, hm, done⟩ := emitRem_emits_done run fair ready
    exact noDone m (hl.trans hm) done
  have noGrant l (hl : k ≤ l) (h : Emits r l .grant) : False := by
    obtain ⟨j, t, he⟩ := h
    have hp := grant_pre_pc run (i := j) ⟨t, he⟩
    have eq := (path_inv run l).phase.supervisor_unique
      (supervisor l hl).1 (by rw [hp]; rfl)
    subst j
    have hr := region l hl
    simp [hp, PC.region] at hr
  have clear l (hl : k ≤ l) j (h : At r l j = .critical) : False := by
    have hp := pc_eq_inCrit_of_region (((path_inv run l).regionSync j).symm.trans h)
    have eq := (path_inv run l).phase.supervisor_unique
      (supervisor l hl).1 (by rw [hp]; rfl)
    subst j
    have hr := region l hl
    simp [hp, PC.region] at hr
  obtain ⟨m, hm, quiet⟩ :=
    eventually_quietSuffix_of_absorber run fair noGrant (supervisor k (Nat.le_refl _)).2
  exact no_active_quiet_grant_free_suffix run fair quiet
    (fun l hl => noGrant l (hm.trans hl))
    (fun l hl => clear l (hm.trans hl))
    (fun l hl => ⟨i, Or.inr (stays l (hm.trans hl))⟩)

theorem bufferMainME_individualExitService {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) :
    IndividualService r .done :=
  bufferMainME_individualExitService_of_processFair fair.1 (processFair_of_partition classes fair.2)

theorem bufferMainME_solves : Solves (machine n) where
  mutex _ _ reach _ _ hi hj := mutual_exclusion reach hi hj
  wellFormed _ _ reach i b _ step := by
    have sync := (inv_of_reachable reach).regionSync i
    cases b with
    | grant =>
      cases step_effect sync step with
      | grant hp _ _ _ => rw [sync, hp]; rfl
    | done =>
      cases step_effect sync step with
      | done hp _ _ _ => rw [sync, hp]; rfl
  quiescent _ _ reach i inactive enabled := by
    apply inactive
    rw [(inv_of_reachable reach).regionSync i]
    exact enabled_iff_active.mp enabled
  entryProgress _ _ classes _ fair k trying clear :=
    bufferMainME_entryProgress_of_processFair fair.1 (processFair_of_partition classes fair.2)
      k trying clear
  exitProgress _ _ classes _ fair k exiting := by
    obtain ⟨i, hi⟩ := exiting
    obtain ⟨l, hl, done⟩ := bufferMainME_individualExitService classes fair k i hi
    exact ⟨l, hl, emits_of_replyAt done⟩

end DistributedAlgorithms.MutualExclusion.BufferMainME

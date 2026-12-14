import DistributedAlgorithms.SharedMemory.TimedOneRegisterLowerBound

open DistributedAlgorithms.SharedMemory.TimedOneRegisterLowerBound

private def toy : Protocol Unit Nat where
  initLocal := fun _ => ()
  initReg := 0
  requestStep := fun _ _ _ => True
  readStep := fun _ _ _ _ _ => True
  writeStep := fun _ _ _ _ _ => True
  internalStep := fun _ _ _ _ => True
  grantStep := fun _ _ _ => True
  releaseStep := fun _ _ _ => True
  returnStep := fun _ _ _ => True

-- The fast process takes two unit steps, tying the pending write's deadline.
example :
    ∃ es σ, TimedRun toy 1 2 (initTimedState toy) es σ ∧
      σ.region 0 = .critical ∧ σ.region 1 = .critical ∧ σ.reg = 1 := by
  have slow : SoloTrace toy 0 .trying () 0 [.write () 1, .grant ()] .critical () 1 :=
    .cons (.write rfl trivial) (.cons (.grant trivial) .nil)
  have fast : SoloTrace toy 1 .trying () 0 [.write () 7, .grant ()] .critical () 7 :=
    .cons (.write rfl trivial) (.cons (.grant trivial) .nil)
  exact first_write_measured_splice (by norm_num) (by norm_num) trivial slow
    (by simp [Action.isControlled]) ⟨.write () 1, by simp, rfl⟩ trivial fast
    (by simp [Action.isControlled]) (by norm_num)

private def pending : TimedState Unit Nat where
  region := fun _ => .trying
  loc := fun _ => ()
  reg := 0
  time := 1
  lastTime := fun i => if i = 0 then 0 else 1

-- A legal lower-bound gap for the actor cannot conceal a missed nonactor deadline.
example (σ : TimedState Unit Nat) : ¬ TimedStep toy 1 2 pending 1 (.grant ()) 3 σ := by
  intro step
  have missed := step.2.1 0 rfl
  norm_num [pending] at missed

-- A strictly larger step count does not fit in that same pause.
example : ¬ ((3 : ℝ) * 1 ≤ 2) := by norm_num

#print axioms LocalStep.write_overwrite
#print axioms SoloTrace.split_first_write
#print axioms replay_solo_trace
#print axioms slow_solo_witness
#print axioms step_count_fast_bound
#print axioms solo_to_grant_has_write
#print axioms first_write_measured_splice
#print axioms no_progress_at_ratio_bound

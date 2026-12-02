import DistributedAlgorithms.MutualExclusion.ExecutiveME.Phase
import DistributedAlgorithms.IOA.Simulation

/-! The local Executive transition invariants apply to each closed cyclic execution. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)}

def snapshot (s : Config U) : LocalConfig n :=
  ⟨s.1.proc, s.1.heap .cell⟩

theorem snapshot_update {s t : Config U} {i : Fin n}
    (frame : ∀ j, j ≠ i → t.1.proc j = s.1.proc j) :
    snapshot t = ⟨updateProc (snapshot s).proc i (t.1.proc i), t.1.heap .cell⟩ := by
  change LocalConfig.mk t.1.proc _ = LocalConfig.mk (updateProc s.1.proc i (t.1.proc i)) _
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [updateProc]
  · exact (frame j h).trans (ite_eq_right h).symm

theorem snapshot_initial {s : Config U} (initial : (closed (machine n) U).initial s) :
    snapshot s = initLocalConfig n := by
  change LocalConfig.mk s.1.proc (s.1.heap .cell) = LocalConfig.mk (fun _ => initProc) .idle
  rw [show s.1.heap .cell = .idle from initial.1.2 .cell]
  congr 1
  exact funext initial.1.1

theorem snapshot_step {s t : Config U} {a : Label (signature n)}
    (step : (closed (machine n) U).step s a t) : LocalStep (snapshot s) (snapshot t) := by
  obtain ⟨i, op⟩ := a
  rw [snapshot_update step.1.2]
  cases op with
  | port d b =>
      have heap : t.1.heap .cell = s.1.heap .cell := congrFun step.1.1.2 .cell
      rw [heap]
      exact .port i d b (snapshot s) (t.1.proc i) step.1.1.1
  | access x a =>
      cases x
      cases a
      exact .rmw i (snapshot s) (t.1.proc i) (t.1.heap .cell) step.1.1.2.1
  | internal a => exact nomatch a
  | user a => exact nomatch a

private theorem LocalSteps.extend {s t : Config U} {actions}
    (execution : Execution (closed (machine n) U) s actions t)
    (initial : LocalSteps (initLocalConfig n) (snapshot s)) :
    LocalSteps (initLocalConfig n) (snapshot t) := by
  induction execution with
  | nil => exact initial
  | cons step _ ih => exact ih (.tail initial (snapshot_step step))

theorem snapshot_reachable {s : Config U} (reachable : Reachable (machine n) U s) :
    LocalSteps (initLocalConfig n) (snapshot s) := by
  obtain ⟨start, _, initial, execution⟩ := reachable
  exact LocalSteps.extend execution (snapshot_initial initial ▸ .refl _)

theorem snapshot_path {r : ClosedRun U} (execution : r.IsExecution (closed (machine n) U))
    (k : Nat) : LocalSteps (initLocalConfig n) (snapshot (r.stateAt k)) :=
  snapshot_reachable (execution.reachable_at k)

set_option maxHeartbeats 1000000 in
theorem rmw_preserves_region (proc : ProcState) (cell : CellVal n) :
    (rmwStep proc cell).1.pc.region = proc.pc.region := by
  rcases proc with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc <;> cases cell <;> simp only [rmwStep]
  all_goals repeat (first | rfl | contradiction | split)

private theorem pc_of_remainder {pc : PC} (h : pc.region = .remainder) : pc = .rem := by
  cases pc <;> simp_all [PC.region]

private theorem pc_of_critical {pc : PC} (h : pc.region = .critical) : pc = .inCrit := by
  cases pc <;> simp_all [PC.region]

def RegionAligned (s : Config U) : Prop :=
  ∀ i, regionAt U s i = (s.1.proc i).pc.region

theorem regionAligned_initial {s : Config U} (initial : (closed (machine n) U).initial s) :
    RegionAligned s := by
  intro i
  have p : s.1.proc i = initProc := initial.1.1 i
  rw [p]
  exact U.remainder (initial.2 i)

theorem regionAligned_step {s t : Config U} {a : Label (signature n)}
    (pre : RegionAligned s) (step : (closed (machine n) U).step s a t) :
    RegionAligned t := by
  obtain ⟨i, op⟩ := a
  intro j
  by_cases ne : j ≠ i
  · rw [step.1.2 j ne, ← pre j]
    exact congrArg U.region (step.2.2 j ne)
  · obtain rfl : j = i := not_ne_iff.mp ne
    cases op with
    | port d b =>
      cases d with
      | input =>
        have users := U.sends step.2.1
        have p : portStep (d := .input) b (s.1.proc j) (t.1.proc j) := step.1.1.1
        change regionAt U s j = b.source ∧ regionAt U t j = b.target at users
        rw [users.2]
        cases b with
        | tryEntry =>
          have hpc := pc_of_remainder ((pre j).symm.trans users.1)
          simp only [portStep, hpc] at p
          rw [p]; rfl
        | release =>
          have hpc := pc_of_critical ((pre j).symm.trans users.1)
          simp only [portStep, hpc] at p
          rw [p]; rfl
      | output =>
        have user : regionAt U t j = b.target := U.receives step.2.1
        have p : portStep (d := .output) b (s.1.proc j) (t.1.proc j) := step.1.1.1
        rw [user]
        cases b <;> rw [p.2] <;> rfl
    | access x a =>
      cases x
      cases a
      have user : regionAt U t j = regionAt U s j := congrArg U.region step.2.1
      have p : accessOutcome .step (s.1.proc j) (s.1.heap .cell) (t.1.proc j) (t.1.heap .cell) :=
        step.1.1.2.1
      have q := congrArg (fun out : ProcState × CellVal n => out.1.pc) p.2
      change (t.1.proc j).pc = (rmwStep (s.1.proc j) (s.1.heap .cell)).1.pc at q
      rw [user, pre j, q]
      exact (rmw_preserves_region (s.1.proc j) (s.1.heap .cell)).symm
    | internal a => exact nomatch a
    | user a => exact nomatch a

private theorem regionAligned_execution {s t : Config U} {actions}
    (initial : RegionAligned s) (execution : Execution (closed (machine n) U) s actions t) :
    RegionAligned t := by
  induction execution with
  | nil => exact initial
  | cons step _ ih => exact ih (regionAligned_step initial step)

theorem regionAligned_reachable {s : Config U} (reachable : Reachable (machine n) U s) :
    RegionAligned s := by
  obtain ⟨_, _, initial, execution⟩ := reachable
  exact regionAligned_execution (regionAligned_initial initial) execution

theorem mutual_exclusion {s : Config U} (reachable : Reachable (machine n) U s)
    {i j : Fin n} (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) :
    i = j := by
  have sync := regionAligned_reachable reachable
  exact atMostOne_inCrit_localSteps (snapshot_reachable reachable)
    (pc_of_critical ((sync i).symm.trans hi)) (pc_of_critical ((sync j).symm.trans hj))

theorem wellFormed {s t : Config U} (reachable : Reachable (machine n) U s)
    {i : Fin n} {b : Reply} (step : (closed (machine n) U).step s ⟨i, .port .output b⟩ t) :
    regionAt U s i = b.source := by
  have p : portStep (d := .output) b (s.1.proc i) (t.1.proc i) := step.1.1.1
  rw [regionAligned_reachable reachable i]
  cases b <;> rw [p.1] <;> rfl

/-- A process is enabled iff its local control mode is in an active region (`.trying` or `.exit`). -/
theorem enabled_iff_active {U : Collection (signature n)} {s : Config U} {i : Fin n} :
    Enabled (machine n) U s i ↔ Active (pcAt s i).region := by
  rw [enabled_iff_local]
  constructor
  · rintro ⟨op, hready⟩
    cases op with
    | port d b =>
      cases d with
      | input => exact hready.elim
      | output =>
        rcases hready with ⟨q, hq⟩
        cases b with
        | grant =>
          have hp : pcAt s i = .emitCrit := hq.1
          simp [hp, PC.region, Active]
        | done =>
          have hp : pcAt s i = .emitRem := hq.1
          simp [hp, PC.region, Active]
    | internal a => exact nomatch a
    | access x a =>
      cases x; cases a
      have hr : (pcAt s i).rmwReady = true := hready
      cases hp : pcAt s i <;> simp [hp, PC.rmwReady, PC.region, Active] at hr ⊢
    | user a => exact hready.elim
  · intro hact
    cases hp : pcAt s i with
    | rem => simp [hp, PC.region, Active] at hact
    | inCrit => simp [hp, PC.region, Active] at hact
    | emitCrit =>
      exact ⟨.port .output .grant, ⟨{procAt s i with pc := .inCrit}, hp, rfl⟩⟩
    | emitRem =>
      exact ⟨.port .output .done, ⟨initProc, hp, rfl⟩⟩
    | enter | execWork | execWaitStop | execOwnFree | asleep | restore _ | buf | main | recvState
    | supCheck | supDrain | supWaitAckWake | supWaitAckMain | supWaitAckCrit
    | supSend | supWaitAckXfer =>
      refine ⟨.access .cell .step, ?_⟩
      change (pcAt s i).rmwReady = true
      simp [hp, PC.rmwReady]

theorem quiescent {s : Config U} (reachable : Reachable (machine n) U s) {i : Fin n}
    (inactive : ¬ Active (regionAt U s i)) : ¬ Enabled (machine n) U s i := by
  intro enabled
  apply inactive
  rw [regionAligned_reachable reachable i]
  exact enabled_iff_active.mp enabled

/-- Weak fairness specialized to per-process tasks. -/
def ProcessFair {U : Collection (signature n)} (r : ClosedRun U) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ op t, processOp op = true ∧ r.events.get? l = some (⟨i, op⟩, t)

theorem processFair_of_partition {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.Fair P) : ProcessFair r := by
  intro i k on
  obtain ⟨task, member⟩ := classes.process i
  rcases fair task with acts | off
  · obtain ⟨l, le, ⟨j, op⟩, t, he, mem⟩ := acts k
    obtain ⟨rfl, own⟩ := (member _).mp mem
    exact ⟨l, le, op, t, own, he⟩
  · obtain ⟨l, le, disabled⟩ := off k
    obtain ⟨a, t, own, st⟩ := on l le
    exact (disabled ⟨a, t, (member a).mpr own, st⟩).elim

end DistributedAlgorithms.MutualExclusion.ExecutiveME

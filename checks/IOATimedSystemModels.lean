import DistributedAlgorithms.IOA.TimedSystemModels
import Mathlib.Tactic.NormNum

/-! Concrete endpoint and deadline controls for the timed system models. -/
namespace TimedSystemModelChecks

open DistributedAlgorithms.IOA
open TimedSystemModels
open DistributedAlgorithms.SharedMemory.AtomicFirstAgreement

private def bounds : Bounds (Fin 1) where
  lower _ := 1
  upper _ := some 2
  lower_nonneg _ := by norm_num
  upper_pos _ u eq := by cases eq; norm_num
  lower_le_upper _ u eq := by cases eq; norm_num

private abbrev beforeAccess := receive (start (n := 1) (V := Unit)) 0 ()
private def initial : MMT.Config (State 1 Unit) 1 := ⟨beforeAccess, 0, fun _ => 0⟩
private def taken : MMT.Config (State 1 Unit) 1 := ⟨access beforeAccess 0, 2, fun _ => 2⟩
private def accessAt (time : Real) : MMT.TimedAction (Action 1 Unit) := ⟨.access 0, time⟩

example : (sharedMemory bounds (V := Unit)).task (.init 0 ()) = none :=
  (task_ofPartition_none_iff tasks (Equiv.refl _) bounds _).2 (by simp [LocallyControlled, system])

example : MMT.Step (sharedMemory bounds) initial (accessAt 2) taken := by
  have access_step : Step beforeAccess (.access 0) (access beforeAccess 0) :=
    .access beforeAccess 0 (by simp [beforeAccess, receive, start, nextPhase])
  refine ⟨access_step, by norm_num [initial, accessAt],
    rfl, ?_, ?_, ?_, ?_⟩
  · intros
    change (0 : Real) + 1 ≤ 2
    norm_num
  · intro c u _ upper
    change some (2 : Real) = some u at upper
    cases upper
    change (2 : Real) ≤ 0 + 2
    norm_num
  · intros
    rfl
  · intro c _ _ no
    obtain rfl := Subsingleton.elim c 0
    exact (no ((sharedMemory_task_iff bounds (.access 0) 0).2 rfl)).elim

example (t : MMT.Config (State 1 Unit) 1) :
    ¬ MMT.Step (sharedMemory bounds) initial (accessAt 0) t := by
  intro step
  have window := (sharedMemory_step_bounds bounds step (i := 0) rfl rfl).1
  change (0 : Real) + 1 ≤ 0 at window
  norm_num at window

example (t : MMT.Config (State 1 Unit) 1) :
    ¬ MMT.Step (sharedMemory bounds) initial (accessAt 3) t := by
  intro step
  have window := (sharedMemory_step_bounds bounds step (i := 0) rfl rfl).2
  change (3 : Real) ≤ 0 + 2 at window
  norm_num at window


section NetworkControls

open PointToPoint

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable [Countable Node] [Countable Edge]
variable {State : Node → Type} {G : Topology Node Edge}
variable (P : Endpoints G State Unit Unit Unit Unit)
variable (tasksAt : ∀ i, TaskPartition (P.process i))
variable {n : Nat} (index : (tasks P tasksAt).Task ≃ Fin n)
variable (process : ∀ i, Bounds (tasksAt i).Task)

private def linkBounds : Bounds Edge where
  lower _ := 0
  upper _ := some 2
  lower_nonneg _ := le_rfl
  upper_pos _ u eq := by cases eq; norm_num
  lower_le_upper _ u eq := by cases eq; norm_num

example (e : Edge) :
    (timedNetwork P tasksAt index process linkBounds).task (.send e ()) ≠
      some (index (linkTask P tasksAt e)) := by
  intro hit
  obtain ⟨_, eq⟩ := (network_receive_task_iff P tasksAt index process linkBounds e _).1 hit
  cases eq

-- A late send cannot bypass the pending head's independent delivery deadline.
example (e : Edge) (s : NetworkState State Edge Unit) (queued : linkQueue s e ≠ [])
    (t : MMT.Config (NetworkState State Edge Unit) n) :
    ¬ MMT.Step (timedNetwork P tasksAt index process linkBounds)
      ⟨s, 0, fun _ => 0⟩ ⟨.send e (), 3⟩ t := by
  intro step
  have enabled := (network_delivery_enabled_iff P tasksAt index process linkBounds e s).2 queued
  have upper : (timedNetwork P tasksAt index process linkBounds).upper
      (index (linkTask P tasksAt e)) = some 2 := by
    change (networkBounds P tasksAt process linkBounds).upper
      (index.symm (index (linkTask P tasksAt e))) = some 2
    rw [index.symm_apply_apply]
    rfl
  have limit := step.upper_bound _ 2 enabled upper
  change (3 : Real) ≤ 0 + 2 at limit
  norm_num at limit

end NetworkControls

#print axioms TimedSystemModels.ofPartition
#print axioms TimedSystemModels.task_ofPartition_iff
#print axioms TimedSystemModels.task_ofPartition_none_iff
#print axioms TimedSystemModels.enabled_ofPartition_iff
#print axioms TimedSystemModels.sharedMemory_step_bounds
#print axioms TimedSystemModels.infinite_episode_closes
#print axioms TimedSystemModels.finite_episode_closes
#print axioms TimedSystemModels.network_process_task_iff
#print axioms TimedSystemModels.network_process_step_bounds
#print axioms TimedSystemModels.network_receive_task_iff
#print axioms TimedSystemModels.network_delivery_enabled_iff
#print axioms TimedSystemModels.network_head_deadline
#print axioms TimedSystemModels.network_finite_head_deadline

end TimedSystemModelChecks

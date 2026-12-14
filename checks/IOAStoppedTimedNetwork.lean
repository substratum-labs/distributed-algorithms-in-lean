import DistributedAlgorithms.IOA.StoppedTimedNetwork
import Mathlib.Tactic.NormNum

/-! Controls for a one-endpoint loopback network. -/
namespace StoppedTimedNetworkChecks

open DistributedAlgorithms.IOA
open PointToPoint TimedSystemModels StoppedTimedNetwork

private abbrev Label := PointToPoint.Action Unit Unit Unit Unit Unit Unit
private def topology : Topology Unit Unit := ⟨fun _ => (), fun _ => ()⟩

-- The underlying algorithm updates its state even on input.
-- Receiving while stopped must suppress that update.
private def endpoint : Automaton Nat Label where
  role := role topology (.inl ())
  initial s := s = 0
  step s a t := role topology (.inl ()) a ≠ .absent ∧ t = s + 1
  initialized := ⟨0, rfl⟩
  step_labeled h := h.1
  input_enabled s _ h := ⟨s + 1, by simp [h]⟩

private def endpoints : Endpoints topology (fun _ => Nat) Unit Unit Unit Unit where
  process _ := endpoint
  interface _ _ := rfl

private def endpointTasks : TaskPartition endpoint where
  Task := Unit
  member _ := LocallyControlled endpoint
  nonempty _ := ⟨.send () (), Or.inl rfl⟩
  covers _ := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  disjoint _ _ := Subsingleton.elim _ _

private def linkBounds : Bounds Unit where
  lower _ := 0
  upper _ := some 2
  lower_nonneg _ := le_rfl
  upper_pos _ u h := by cases h; norm_num
  lower_le_upper _ u h := by cases h; norm_num

private abbrev processTasks (_ : Unit) : TaskPartition (endpoints.process ()) := endpointTasks

private theorem indexCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h : i.val < 2 := i.isLt
  by_cases zero : i.val = 0
  · left
    exact Fin.ext zero
  · right
    exact Fin.ext (by change i.val = 1; omega)

private def index : (tasks endpoints processTasks).Task ≃ Fin 2 where
  toFun
    | ⟨.inl (), ()⟩ => 0
    | ⟨.inr (), ()⟩ => 1
  invFun i := if i = 0 then ⟨.inl (), ()⟩ else ⟨.inr (), ()⟩
  left_inv
    | ⟨.inl (), ()⟩ => rfl
    | ⟨.inr (), ()⟩ => rfl
  right_inv i := by rcases indexCases i with rfl | rfl <;> rfl

private def interval : ProcessInterval := ⟨1, 2, by norm_num, by norm_num⟩
private noncomputable abbrev system :=
  stoppedTimedNetwork endpoints processTasks index interval linkBounds

private def state (stopped : Bool) (queue : List Unit) :
    NetworkState (StoppedState (fun _ : Unit => Nat)) Unit Unit
  | .inl () => (stopped, 7)
  | .inr () => queue

private def cfg (stopped : Bool) (queue : List Unit) :
    MMT.Config (NetworkState (StoppedState (fun _ : Unit => Nat)) Unit Unit) 2 :=
  MMT.Config.mkInitial (state stopped queue) 2

private theorem upper (c : Fin 2) : system.upper c = some 2 := by
  rcases indexCases c with rfl | rfl <;> rfl

private theorem stopRole : system.base.role (.stop ()) = .input := by
  classical
  change familyRole (family (stopEndpoints endpoints)) (.stop ()) = .input
  have roles (c : Component Unit Unit) :
      (family (stopEndpoints endpoints) c).role (.stop ()) =
        (match c with | .inl _ => .input | .inr _ => .absent) := by
    rw [family_role]
    cases c <;> rfl
  have noOut : ¬ ∃ c, (family (stopEndpoints endpoints) c).role (.stop ()) = .output := by
    rintro ⟨c, h⟩
    cases c <;> simp [roles] at h
  have noInt : ¬ ∃ c, (family (stopEndpoints endpoints) c).role (.stop ()) = .internal := by
    rintro ⟨c, h⟩
    cases c <;> simp [roles] at h
  have input : ∃ c, (family (stopEndpoints endpoints) c).role (.stop ()) = .input :=
    ⟨.inl (), roles (.inl ())⟩
  simp [familyRole, noOut, noInt, input]

private theorem stopTask : system.task (.stop ()) = none :=
  MMT.task_none_of_input system stopRole

-- A pending link deadline does not prevent the stop input at the current time.
private theorem takeStop :
    MMT.Step system (cfg false [()]) ⟨.stop (), 0⟩ (cfg true [()]) := by
  refine ⟨?_, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change system.base.role (.stop ()) ≠ .absent
      simp [stopRole]
    · rintro (⟨⟩ | ⟨⟩) <;> rfl
  · intro _ h
    simp [stopTask] at h
  · intro c u _ h
    rw [upper c] at h
    cases h
    change (0 : Real) ≤ 0 + 2
    norm_num
  · intros
    rfl
  · intros
    rfl

private theorem deliveryTask :
    system.task (.receive () ()) = some (index (linkTask endpoints processTasks ())) :=
  (stoppedTimedNetwork_receive_task_iff endpoints processTasks index interval linkBounds _ _).2
    ⟨(), rfl⟩

-- A subsequent receive still removes the queued message and preserves local state.
private theorem receiveAfterStop :
    MMT.Step system (cfg true [()]) ⟨.receive () (), 0⟩ (cfg true []) := by
  refine ⟨?_, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro absent
      have task := deliveryTask
      rw [MMT.task_none_of_absent system absent] at task
      cases task
    · rintro (⟨⟩ | ⟨⟩)
      · rfl
      · exact ⟨(.receive, ()), rfl, rfl, rfl⟩
  · intro c h
    rw [deliveryTask] at h
    cases h
    change (0 : Real) + 0 ≤ 0
    norm_num
  · intro c u _ h
    rw [upper c] at h
    cases h
    change (0 : Real) ≤ 0 + 2
    norm_num
  · intros
    rfl
  · intros
    rfl

example :
    MMT.TimedExecution system (cfg false [()])
      [⟨.stop (), 0⟩, ⟨.receive () (), 0⟩] (cfg true []) :=
  .cons takeStop (.cons receiveAfterStop (.nil _))

-- The same stopped endpoint cannot send, even at a time inside its process interval.
example (t) : ¬ MMT.Step system (cfg true []) ⟨.send () (), 1⟩ t := by
  intro step
  exact stoppedTimedNetwork_no_locally_controlled_step endpoints processTasks index interval
    linkBounds step (i := ()) rfl (Or.inl rfl)

-- A live process cannot send at its episode start with a positive lower bound.
example (t) : ¬ MMT.Step system (cfg false []) ⟨.send () (), 0⟩ t := by
  intro step
  have lower := (stoppedTimedNetwork_process_step_bounds endpoints processTasks index interval
    linkBounds () () step (Or.inl rfl)).1
  change (0 : Real) + 1 ≤ 0 at lower
  norm_num at lower

-- Stopping the endpoint does not cancel an unmet channel deadline.
example (t) : ¬ MMT.Step system (cfg true [()]) ⟨.receive () (), 3⟩ t := by
  intro step
  have enabled := (stoppedTimedNetwork_delivery_enabled_iff endpoints processTasks index interval
    linkBounds () (cfg true [()]).state).2 (by change [()] ≠ []; simp)
  have due := step.upper_bound _ 2 enabled (upper _)
  change (3 : Real) ≤ 0 + 2 at due
  norm_num at due

end StoppedTimedNetworkChecks

#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.ProcessInterval.uncertainty_ge_one
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_stop_step
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_step_preserves_stopped_state
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_process_step_bounds
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_process_task_disabled
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_process_task_enabled_of_live_iff
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_no_locally_controlled_step
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_finite_head_deadline
#print axioms DistributedAlgorithms.IOA.StoppedTimedNetwork.stoppedTimedNetwork_head_deadline_after_stop

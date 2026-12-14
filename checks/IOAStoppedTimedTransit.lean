import DistributedAlgorithms.IOA.StoppedTimedTransit
import Mathlib.Tactic.NormNum

/-! Controls for per-message transit in a one-endpoint loopback network. -/
namespace StoppedTimedTransitChecks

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

private abbrev processTasks (_ : Unit) : TaskPartition (endpoints.process ()) :=
  endpointTasks

private def interval : ProcessInterval := ⟨1, 2, by norm_num, by norm_num⟩

open GeneralTimed
open StoppedTimedTransit (network stoppedEndpointMMT)

private def taskIndex (i : Unit) : (processTasks i).Task ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv | () => rfl
  right_inv _ := Subsingleton.elim _ _

private theorem finiteUnit : ∃ units : List Unit, ∀ i : Unit, i ∈ units :=
  ⟨[()], fun ⟨⟩ => by simp⟩

private noncomputable abbrev system :=
  network finiteUnit finiteUnit endpoints processTasks taskIndex interval (fun _ => 2)

private def state (now : Real) (queue : List (GeneralTimedFIFO.Packet Unit)) :
    StoppedTimedTransit.NetworkState (fun _ : Unit => Nat) (fun _ => 1) Unit Unit
  | .inl () => ⟨(true, 7), now, fun _ => 0, fun _ => none⟩
  | .inr () => ⟨now, queue⟩

private def packet (deadline : Real) : GeneralTimedFIFO.Packet Unit := ⟨(), deadline⟩

private theorem disabled (now : Real) (c : Fin 1) :
    ¬ MMT.taskEnabled (stoppedEndpointMMT endpoints processTasks taskIndex interval ())
      ((state now []) (.inl ())).state c := by
  have eq : c = taskIndex () () := Subsingleton.elim _ _
  rw [eq]
  exact StoppedTimedTransit.stoppedEndpointMMT_taskDisabled_of_stopped
    endpoints processTasks taskIndex interval () (true, 7) () rfl

-- Two sends of the same payload retain separate deadlines. The first receive
-- removes only its head occurrence and preserves the stopped destination.
example : Step system (state 3 [packet 3, packet 4]) (.act (.receive () ()))
    (state 3 [packet 4]) := by
  refine (GeneralTimedFamily.product_step_iff
    (StoppedTimedTransit.compatible finiteUnit finiteUnit endpoints processTasks taskIndex
      interval (fun _ => 2)) _).2 ⟨?_, ?_⟩
  · intro absent
    have h := (GeneralTimedFamily.familyRole_absent_iff _ _).1 absent (.inr ())
    cases h
  · rintro (⟨⟩ | ⟨⟩)
    · change (if PointToPoint.role topology (.inl ()) (.receive () () : Label) = .absent
        then state 3 [packet 4] (.inl ()) = state 3 [packet 3, packet 4] (.inl ())
        else MMTGeneralTimed.DiscreteStep
          (stoppedEndpointMMT endpoints processTasks taskIndex interval ())
          (state 3 [packet 3, packet 4] (.inl ())) (.receive () ())
          (state 3 [packet 4] (.inl ())))
      have present : PointToPoint.role topology (.inl ()) (.receive () () : Label) ≠ .absent :=
        by decide
      rw [ite_eq_right present]
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact stopProcess_receive_enabled_after_stop endpoints () () (true, 7) rfl
      · intro c h
        have none := MMT.task_none_of_input
          (stoppedEndpointMMT endpoints processTasks taskIndex interval ())
          (a := .receive () ()) rfl
        rw [none] at h
        cases h
      · intro c deadline h
        cases h
      · intro c enabled
        exact (disabled 3 c enabled).elim
      · intro c enabled
        exact (disabled 3 c enabled).elim
      · intros
        exact ⟨rfl, rfl⟩
    · change GeneralTimedFIFO.Discrete 2
        (state 3 [packet 3, packet 4] (.inr ())) (.receive ())
        (state 3 [packet 4] (.inr ()))
      exact ⟨3, [packet 4], rfl, rfl⟩

-- A dead endpoint cannot send, even with an empty queue and no link deadline.
example (t : StoppedTimedTransit.NetworkState (fun _ : Unit => Nat) (fun _ => 1) Unit Unit) :
    ¬ Step system (state 3 []) (.act (.send () ())) t := by
  intro step
  exact StoppedTimedTransit.product_step_no_send_of_stopped
    (hNode := finiteUnit) (hEdge := finiteUnit) (P := endpoints) (processTasks := processTasks)
    (taskIndex := taskIndex) (I := interval) (delay := fun _ => 2) rfl step

-- Once the head is gone the second deadline is still 4, not a fresh interval from 3.
example (t : StoppedTimedTransit.NetworkState (fun _ : Unit => Nat) (fun _ => 1) Unit Unit) :
    ¬ Step system (state 3 [packet 4]) (.wait 2) t := by
  intro step
  have link : GeneralTimedFIFO.Delay (state 3 [packet 4] (.inr ())) 2 (t (.inr ())) :=
    step.2 (.inr ())
  have bound := link.2.1 (packet 4) (by simp [state])
  norm_num [state, packet] at bound

#print axioms StoppedTimedTransit.toFIFORun_admissible
#print axioms StoppedTimedTransit.family_role
#print axioms StoppedTimedTransit.compatible
#print axioms StoppedTimedTransit.stoppedEndpointMMT_task_iff
#print axioms StoppedTimedTransit.stoppedEndpointMMT_bounds
#print axioms StoppedTimedTransit.stoppedEndpointMMT_taskEnabled_of_live_iff
#print axioms StoppedTimedTransit.stoppedEndpointMMT_taskDisabled_of_stopped
#print axioms StoppedTimedTransit.product_step_own_stop
#print axioms StoppedTimedTransit.product_step_no_send_of_stopped
#print axioms StoppedTimedTransit.product_step_receive_stopped_target_stutters
#print axioms StoppedTimedTransit.receive_enabled_after_stop
#print axioms StoppedTimedTransit.run_after_stop_persists
#print axioms StoppedTimedTransit.send_delivered_unique
#print axioms StoppedTimedTransit.send_delivered_stopped_target

end StoppedTimedTransitChecks

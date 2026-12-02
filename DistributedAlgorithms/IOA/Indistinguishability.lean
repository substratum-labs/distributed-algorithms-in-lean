import DistributedAlgorithms.IOA.Projection

/-!
# Local execution indistinguishability

Lynch, *Distributed Algorithms*, §8.7 (printed p. 229), defines when two
executions are indistinguishable to a common component. Each composition
supplies its own coordinate map to the state of that component. For initialized
product executions these projections are themselves initialized executions
(`family_execution_projection` for a family product).

The definition compares the local start and the entire word of local actions
paired with their successor states, including internal actions and self-loops.
The observable and boundary statements below are companion consequences.
-/

namespace DistributedAlgorithms.IOA.Path

variable {Local Left Right Act : Type}

/-- Two executions are indistinguishable to `A` when their projections through
the respective component coordinates give the same local execution. -/
def IndistinguishableTo (A : Automaton Local Act)
    (leftCoord : Left → Local) (rightCoord : Right → Local)
    (left : Path Left Act) (right : Path Right Act) : Prop :=
  left.project A leftCoord = right.project A rightCoord

namespace IndistinguishableTo

variable {A : Automaton Local Act} {leftCoord : Left → Local} {rightCoord : Right → Local}
    {left : Path Left Act} {right : Path Right Act}

/-- Erasing the internal actions and states gives equal local external traces. -/
theorem observable_eq (same : IndistinguishableTo A leftCoord rightCoord left right) :
    (left.project A leftCoord).observable A = (right.project A rightCoord).observable A :=
  congrArg (fun r => r.observable A) same

/-- Restricting each composition's trace to the common signature also gives
equal words when its visibility agrees with the component's on that signature. -/
theorem filtered_observable_eq {L : Automaton Left Act} {R : Automaton Right Act}
    (same : IndistinguishableTo A leftCoord rightCoord left right)
    (leftVisibility : ∀ a, (external L a && signature A a) = external A a)
    (rightVisibility : ∀ a, (external R a && signature A a) = external A a) :
    (left.observable L).filter (signature A) = (right.observable R).filter (signature A) := by
  rw [left.project_observable L A leftCoord leftVisibility,
      right.project_observable R A rightCoord rightVisibility]
  exact same.observable_eq

/-- Global boundaries `m` and `n` are at the same local time when equally
many component events precede them. This includes boundaries in silent tails
and beyond the end of a finite path. Each participation law comes from the
corresponding composition's step rule. -/
theorem coordinate_eq_of_localCount_eq {L : Automaton Left Act} {R : Automaton Right Act}
    (same : IndistinguishableTo A leftCoord rightCoord left right)
    (leftLegal : left.Legal L) (rightLegal : right.Legal R)
    (leftParticipant : ∀ {s a t}, L.step s a t → Participates A (leftCoord s) a (leftCoord t))
    (rightParticipant : ∀ {s a t}, R.step s a t → Participates A (rightCoord s) a (rightCoord t))
    (m n : Nat) (counts : left.localCount A m = right.localCount A n) :
    leftCoord (left.stateAt m) = rightCoord (right.stateAt n) := by
  rw [← project_stateAt leftLegal leftParticipant m, ← project_stateAt rightLegal rightParticipant n,
      counts, show left.project A leftCoord = right.project A rightCoord from same]

end IndistinguishableTo
end DistributedAlgorithms.IOA.Path

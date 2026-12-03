import DistributedAlgorithms.SharedMemory.ObjectComposition

open DistributedAlgorithms.SharedMemory
open AtomicHistory AtomicComposition

namespace CompositionControls

private abbrev Input (_ : Bool) := Unit
private abbrev Output (_ : Bool) := Unit
private abbrev State (_ : Bool) := Unit

private def first : Key := ⟨0, 0⟩
private def second : Key := ⟨0, 1⟩

private def log : TaggedHistory Input Output :=
  [.invoke first ⟨true, ()⟩, .respond first ⟨true, ()⟩,
   .invoke second ⟨false, ()⟩, .respond second ⟨false, ()⟩]

private def earlier : Chosen log := ⟨first, ⟨true, ()⟩, ⟨true, ()⟩, ⟨0, by decide⟩, some ⟨1, by decide⟩⟩
private def later : Chosen log := ⟨second, ⟨false, ()⟩, ⟨false, ()⟩, ⟨2, by decide⟩, some ⟨3, by decide⟩⟩

private def step (o : Bool) (_ : State o) (_ : Input o) (_ : Output o) (_ : State o) : Prop := True

-- Replaying both coordinates succeeds in reverse order, but the observed
-- response before the other object's invocation rules that order out.
example : Replay (TaggedStep step) (fun _ => ()) [later, earlier] ∧
    ¬ Linearization (TaggedStep step) (fun _ => ()) log [later, earlier] := by
  refine ⟨⟨fun _ => (), ⟨⟨false, (), ()⟩, rfl, rfl, trivial, fun _ _ => rfl⟩,
    fun _ => (), ⟨⟨true, (), ()⟩, rfl, rfl, trivial, fun _ _ => rfl⟩, trivial⟩, ?_⟩
  intro linear
  exact (List.pairwise_cons.mp linear.2.2).1 earlier (by simp)
    ⟨⟨1, by decide⟩, ⟨rfl, rfl⟩, by decide⟩

#print axioms globalReplayTo_iff_local
#print axioms linearization_of_local
#print axioms infinite_linearization_of_local
#print axioms fair_product_completes

end CompositionControls

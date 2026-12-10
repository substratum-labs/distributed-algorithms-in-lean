import DistributedAlgorithms.IOA.AsyncHybridBFSEpochCausality

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable (G : Wiring Node Edge) (root : Node) (width : Nat)

abbrev Outgoing (i : Node) := {e : Edge // G.source e = i}

abbrev Task (i : Node) :=
  Outgoing G i ⊕ (Outgoing G i ⊕ (Outgoing G i ⊕ (Command ⊕ Unit)))

def taskOf (i : Node) : Act Node Edge → Option (Task G i)
  | .send e p =>
    if owner : G.source e = i then
      match p.payload with
      | .work _ => some (.inl ⟨e,owner⟩)
      | .ack _ => some (.inr (.inl ⟨e,owner⟩))
      | .finish => some (.inr (.inr (.inl ⟨e,owner⟩)))
    else none
  | .internal j c => if j = i then some (.inr (.inr (.inr (.inl c)))) else none
  | .respond j _ => if j = i then some (.inr (.inr (.inr (.inr ())))) else none
  | _ => none

noncomputable def processTasks [Countable Edge] (i : Node) : TaskPartition (process G root width i) where
  Task := Task G i
  member c a := taskOf G i a = some c
  nonempty c := by
    rcases c with ⟨e,source⟩ | (⟨e,source⟩ | (⟨e,source⟩ | (command | result)))
    · exact ⟨.send e ⟨0,.work (.wake 0)⟩,by simp [taskOf,source]⟩
    · exact ⟨.send e ⟨0,.ack false⟩,by simp [taskOf,source]⟩
    · exact ⟨.send e ⟨0,.finish⟩,by simp [taskOf,source]⟩
    · exact ⟨.internal i command,by simp [taskOf]⟩
    · cases result
      exact ⟨.respond i 0,by simp [taskOf]⟩
  covers a := by
    cases a with
    | invoke _ impossible => exact impossible.elim
    | stop | receive =>
      simp [taskOf,LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | respond j result | internal j result =>
      by_cases here : j = i <;>
        simp [here,taskOf,LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e p =>
      cases p with
      | mk tag body =>
        cases body <;> by_cases here : G.source e = i <;>
          simp [here,taskOf,LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
  disjoint := fun first second => Option.some.inj (first.symm.trans second)

noncomputable abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root width) :=
  PointToPoint.tasks (endpoints G root width) (processTasks G root width)


end DistributedAlgorithms.HybridBFS.Epochs


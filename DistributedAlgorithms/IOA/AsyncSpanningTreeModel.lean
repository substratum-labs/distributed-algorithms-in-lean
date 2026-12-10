import DistributedAlgorithms.IOA.PointToPoint
import Mathlib.Basic.Countable.Basic

namespace DistributedAlgorithms.AsyncSpanningTree

open IOA
open IOA.PointToPoint (Topology Endpoints)

variable {Node Edge : Type}

structure Wiring (Node Edge : Type) extends Topology Node Edge where
  reverse : Edge → Edge
  source_reverse : ∀ e, source (reverse e) = target e
  target_reverse : ∀ e, target (reverse e) = source e
  reverse_reverse : ∀ e, reverse (reverse e) = e

structure Local (Edge : Type) where
  parent : Option Edge
  sent : Edge → Bool
  reported : Bool
  stopped : Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Unit Empty Edge Empty
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Unit

variable [DecidableEq Node] [DecidableEq Edge]
variable (G : Wiring Node Edge) (root : Node)

def initial : Local Edge := ⟨none,fun _ => false,false,false⟩

def discovered (root i : Node) (s : Local Edge) : Prop := i = root ∨ s.parent.isSome

/-- A first search selects the incoming edge permanently. Root searches
are available from initialization. The reverse of the parent edge is
excluded from the child's searches. -/
def takeSearch (root i : Node) (e : Edge) (s : Local Edge) : Local Edge :=
  if s.stopped = true ∨ i = root ∨ s.parent.isSome then s else {s with parent := some e}

def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e _,t => G.source e = i ∧ s.stopped = false ∧ discovered root i s ∧
      s.sent e = false ∧ (∀ pe ∈ s.parent, e ≠ G.reverse pe) ∧
      t = {s with sent := (Function.update s.sent e true)}
  | .receive e _,t => G.target e = i ∧ t = takeSearch root i e s
  | .respond j e,t => j = i ∧ i ≠ root ∧ s.stopped = false ∧ s.reported = false ∧
      s.parent = some e ∧ t = {s with reported := true}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ | .internal _ x,_ => nomatch x

def process (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = initial
  step := localStep G root i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond j _ | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e _ | receive e _ =>
      obtain ⟨here,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond | send =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at role
      split at role <;> contradiction
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | receive e _ =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩

def endpoints : Endpoints G.toTopology (fun _ => Local Edge) Unit Empty Edge Empty :=
  ⟨process G root,fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root)

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G root i) where
  Task := {e : Edge // G.source e = i} ⊕ Edge
  member c a := match a with
    | .send e _ => ∃ port : {e : Edge // G.source e = i}, c = .inl port ∧ e = port.val
    | .respond j e => c = .inr e ∧ j = i
    | _ => False
  nonempty
    | .inl port => ⟨.send port.val (),port,rfl,rfl⟩
    | .inr e => ⟨.respond i e,rfl,rfl⟩
  covers a := by
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | send e m =>
      have localIff : LocallyControlled (process G root i) (.send e m) ↔ G.source e = i := by
        by_cases here : G.source e = i <;>
          simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,
            PointToPoint.listener,here]
      rw [localIff]
      constructor
      · intro here
        exact ⟨.inl ⟨e,here⟩,⟨e,here⟩,rfl,rfl⟩
      · rintro ⟨_,⟨port,_,rfl⟩⟩
        exact port.property
    | respond j e =>
      by_cases here : j = i <;>
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,
          PointToPoint.listener,here]
  disjoint := by
    intro c d a hc hd
    cases a with
    | send e _ =>
      obtain ⟨first,rfl,equalFirst⟩ := hc
      obtain ⟨second,rfl,equalSecond⟩ := hd
      exact congrArg Sum.inl (Subtype.ext (equalFirst.symm.trans equalSecond))
    | respond => exact hc.1.trans hd.1.symm
    | internal | receive | stop | invoke => exact hc.elim

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root) :=
  PointToPoint.tasks (endpoints G root) (processTasks G root)

/-- A local step can attach a new parent, and retains every existing one. -/
theorem local_parent_persists {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root i s a t) {pe : Edge} (before : s.parent = some pe) :
    t.parent = some pe := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | send => rw [step.2.2.2.2.2]; exact before
  | respond => rw [step.2.2.2.2.2]; exact before
  | stop => rw [step.2]; exact before
  | receive =>
    rw [step.2,takeSearch]
    simp [before]

theorem first_search_parent {i : Node} {s t : Local Edge} {e : Edge}
    (step : localStep G root i s (.receive e ()) t)
    (running : s.stopped = false) (nonRoot : i ≠ root) (fresh : s.parent = none) :
    t.parent = some e := by
  rw [step.2,takeSearch]
  simp [running,nonRoot,fresh]

end DistributedAlgorithms.AsyncSpanningTree

import DistributedAlgorithms.IOA.AsyncHybridBFSBlock

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)
open IOA.PointToPoint (Endpoints)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]

structure WorkState (Edge : Type) where
  search : Local Edge
  stopped : Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Frame Empty Empty Empty
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => WorkState Edge) Edge Frame

variable (G : Wiring Node Edge) (b : Block) (old : Node → Option Nat) (parents : Node → Option Edge)

/-- Initialize the bounded search from an existing ball; the frontier is
the only source of initial advertisements. -/
def initial (i : Node) : WorkState Edge :=
  ⟨seed G i b ⟨old i, parents i, fun _ => []⟩, false⟩

def localStep (i : Node) (s : WorkState Edge) : Act Node Edge → WorkState Edge → Prop
  | .send e m,t =>
    G.source e = i ∧ s.stopped = false ∧ ∃ tail, s.search.pending e = m::tail ∧
      t = {s with search := {s.search with pending := Function.update s.search.pending e tail}}
  | .receive e m,t =>
    G.target e = i ∧ t = if s.stopped then s else {s with search := receive G i b e m s.search}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ | .internal _ x,_ | .respond _ x,_ => nomatch x

def process (i : Node) : Automaton (WorkState Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = initial G b old parents i
  step := localStep G b i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s act t legal
    cases act with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop j =>
      obtain ⟨rfl,_⟩ := legal
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e _ | receive e _ =>
      obtain ⟨here,_⟩ := legal
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  input_enabled := by
    intro s act hRole
    cases act with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | send =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at hRole
      split at hRole <;> contradiction
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using hRole
      exact ⟨_,here,rfl⟩
    | receive e m =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using hRole
      exact ⟨_,here,rfl⟩

def endpoints : Endpoints G.toTopology (fun _ => WorkState Edge) Frame Empty Empty Empty :=
  ⟨process G b old parents,fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G b old parents)

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G b old parents i) where
  Task := {e : Edge // G.source e = i}
  member port act := match act with
    | .send e _ => e = port.val
    | _ => False
  nonempty port := ⟨.send port.val ⟨b.base,b.base⟩,rfl⟩
  covers act := by
    cases act with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | send e m =>
      have localIff : LocallyControlled (process G b old parents i) (.send e m) ↔ G.source e = i := by
        by_cases here : G.source e = i <;>
          simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
      rw [localIff]
      constructor
      · intro here
        exact ⟨⟨e,here⟩,rfl⟩
      · rintro ⟨port,rfl⟩
        exact port.property
  disjoint := by
    intro c d act hc hd
    cases act with
    | send e _ => exact Subtype.ext (hc.symm.trans hd)
    | receive | stop | invoke | respond | internal => exact hc.elim

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G b old parents) :=
  PointToPoint.tasks (endpoints G b old parents) (processTasks G b old parents)

variable {G b}

omit [DecidableEq Edge] in
theorem initial_port_budget (i : Node) (e : Edge)
    (oldWithin : ∀ d, old i = some d → d ≤ b.base) :
    ((initial G b old parents i).search.pending e).length +
      remaining b (initial G b old parents i).search.distance ≤ b.width := by
  unfold initial seed
  split
  · rename_i frontier
    change old i = some b.base at frontier
    by_cases sends : G.source e = i ∧ b.base < b.limit
    · simp [advertise,sends,frontier,remaining]
      simp only [Block.limit] at sends
      omega
    · simp [advertise,sends,frontier,remaining]
  · cases distance : old i with
    | none => simp [remaining]
    | some d =>
      have within := oldWithin d distance
      simp [remaining]
      omega

end DistributedAlgorithms.HybridBFS

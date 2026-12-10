import DistributedAlgorithms.IOA.AsyncHybridBFSDelayedSeed
import DistributedAlgorithms.IOA.AsyncHybridBFSRegistration

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]

inductive Job where
  | wake (base : Nat)
  | search (frame : HybridBFS.Frame)
  | register (flag : Bool)
  deriving DecidableEq, Nonempty

inductive Frame where
  | work (job : Job)
  | acknowledgment
  deriving DecidableEq, Nonempty

structure LocalState (Edge : Type) where
  search : DelayedSeed.LocalState Edge
  wakePending : Edge → Bool
  oldChildren : Edge → Bool
  children : Edge → Bool
  registrationPending : Edge → List Bool
  engagedVia : Option Edge
  outstanding : Edge → Nat
  acks : Edge → Nat
  stopped : Bool
  reported : Bool

variable (G : Wiring Node Edge) (root : Node) (b : Block)
variable (old : Node → Option Nat) (parents : Node → Option Edge)

def makeInitial (i : Node) : LocalState Edge where
  search := ⟨⟨old i,parents i,fun _ => []⟩,false⟩
  wakePending := fun _ => false
  oldChildren := fun e => decide (G.source e = i ∧ parents (G.target e) = some e)
  children := fun e => decide (G.source e = i ∧ parents (G.target e) = some e)
  registrationPending := fun _ => []
  engagedVia := none
  outstanding := fun _ => 0
  acks := fun _ => 0
  stopped := false
  reported := false

/-- The immutable old parent ports are used only to distribute the start.
Credit withdrawal and newly installed shortest-path parents are distinct. -/
def activate (i : Node) (s : LocalState Edge) : LocalState Edge :=
  if s.search.started then s else
    {s with
      search := DelayedSeed.activate G i b (decide (old i = some b.base)) s.search
      wakePending := s.oldChildren}

def perform (i : Node) (e : Edge) (job : Job) (s : LocalState Edge) : LocalState Edge :=
  match job with
  | .wake tag => if tag = b.base ∧ parents i = some e then activate G b old i s else s
  | .search frame =>
    let next := DelayedSeed.acceptSearch G i b e frame s.search
    let before : Registration.Local Edge := ⟨s.search.work.parent,s.children,s.registrationPending⟩
    let updated := Registration.changeParent G i next.work.parent before
    {s with search := next, registrationPending := updated.pending}
  | .register flag =>
    {s with children := Function.update s.children (G.reverse e) flag}

def engageOrAck (i : Node) (e : Edge) (s : LocalState Edge) : LocalState Edge :=
  if i = root ∨ s.engagedVia.isSome then
    {s with acks := Function.update s.acks (G.reverse e) (s.acks (G.reverse e)+1)}
  else {s with engagedVia := some e}

def receiveWork (i : Node) (e : Edge) (job : Job) (s : LocalState Edge) : LocalState Edge :=
  if s.stopped then s else engageOrAck G root i e (perform G b old parents i e job s)

def ready (i : Node) (s : LocalState Edge) : Prop :=
  ∀ e, G.source e = i →
    s.wakePending e = false ∧ (s.search.work.pending e) = [] ∧ s.registrationPending e = [] ∧
      s.outstanding e = 0

inductive Command where
  | begin
  | release
  deriving DecidableEq

instance : Countable Command := by
  let code : Command → Bool
    | .begin => false
    | .release => true
  exact Function.Injective.countable (f := code) (by intro x y h; cases x <;> cases y <;> simp_all [code])

abbrev Act (Node Edge : Type) := IOA.PointToPoint.Action Node Edge Frame Empty Unit Command

def localStep (i : Node) (s : LocalState Edge) : Act Node Edge → LocalState Edge → Prop
  | .internal j .begin,t =>
    j = i ∧ i = root ∧ s.stopped = false ∧ s.search.started = false ∧
      t = activate G b old i s
  | .internal j .release,t =>
    j = i ∧ i ≠ root ∧ s.stopped = false ∧ ready G i s ∧
      ∃ e, s.engagedVia = some e ∧ t =
        {s with engagedVia := none, acks := Function.update s.acks (G.reverse e) (s.acks (G.reverse e)+1)}
  | .respond j (),t =>
    j = i ∧ i = root ∧ s.stopped = false ∧ s.search.started = true ∧
      ready G i s ∧ s.reported = false ∧ t = {s with reported := true}
  | .send e (.work (.wake tag)),t =>
    G.source e = i ∧ s.stopped = false ∧ (i = root ∨ s.engagedVia.isSome) ∧
      s.wakePending e = true ∧ tag = b.base ∧ t = {s with
        wakePending := Function.update s.wakePending e false
        outstanding := Function.update s.outstanding e (s.outstanding e+1)}
  | .send e (.work (.search frame)),t =>
    G.source e = i ∧ s.stopped = false ∧ (i = root ∨ s.engagedVia.isSome) ∧
      ∃ tail, s.search.work.pending e = frame::tail ∧
        t = {s with
          search := {s.search with work := {s.search.work with pending := Function.update s.search.work.pending e tail}}
          outstanding := Function.update s.outstanding e (s.outstanding e+1)}
  | .send e (.work (.register flag)),t =>
    G.source e = i ∧ s.stopped = false ∧ (i = root ∨ s.engagedVia.isSome) ∧
      ∃ tail, s.registrationPending e = flag::tail ∧
        t = {s with
          registrationPending := Function.update s.registrationPending e tail
          outstanding := Function.update s.outstanding e (s.outstanding e+1)}
  | .send e .acknowledgment,t =>
    G.source e = i ∧ s.stopped = false ∧ 0 < s.acks e ∧
      t = {s with acks := Function.update s.acks e (s.acks e-1)}
  | .receive e (.work job),t => G.target e = i ∧ t = receiveWork G root b old parents i e job s
  | .receive e .acknowledgment,t =>
    G.target e = i ∧
      t = {s with outstanding := Function.update s.outstanding (G.reverse e) (s.outstanding (G.reverse e)-1)}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ => nomatch x

def process (i : Node) : Automaton (LocalState Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = makeInitial G old parents i
  step := localStep G root b old parents i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | respond j x =>
      cases x
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control]
    | internal j c =>
      cases c <;>
        obtain ⟨rfl,_⟩ := step <;>
        simp [PointToPoint.role,PointToPoint.control]
    | send e frame =>
      cases frame with
      | acknowledgment =>
        obtain ⟨here,_⟩ := step
        simp [PointToPoint.role,PointToPoint.control,here]
      | work job =>
        cases job <;>
          obtain ⟨here,_⟩ := step <;>
          simp [PointToPoint.role,PointToPoint.control,here]
    | receive e frame =>
      cases frame <;>
        obtain ⟨here,_⟩ := step <;>
        simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x => exact x.elim
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | receive e frame =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      cases frame <;> exact ⟨_,here,rfl⟩
    | send | respond | internal =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at role
      split at role <;> contradiction

def endpoints :
    PointToPoint.Endpoints G.toTopology (fun _ => LocalState Edge) Frame Empty Unit Command :=
  ⟨process G root b old parents,fun _ _ => rfl⟩

abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => LocalState Edge) Edge Frame

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root b old parents)

abbrev Outgoing (i : Node) := {e : Edge // G.source e = i}
abbrev Task (i : Node) := Outgoing G i ⊕ (Outgoing G i ⊕ (Command ⊕ Unit))

def taskOf (i : Node) : Act Node Edge → Option (Task G i)
  | .send e (.work _) => if h : G.source e = i then some (.inl ⟨e,h⟩) else none
  | .send e .acknowledgment => if h : G.source e = i then some (.inr (.inl ⟨e,h⟩)) else none
  | .internal j c => if j = i then some (.inr (.inr (.inl c))) else none
  | .respond j () => if j = i then some (.inr (.inr (.inr ()))) else none
  | _ => none

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G root b old parents i) where
  Task := Task G i
  member c a := taskOf G i a = some c
  nonempty c := by
    rcases c with ⟨e,source⟩ | (⟨e,source⟩ | (command | report))
    · exact ⟨.send e (.work (.wake b.base)),by simp [taskOf,source]⟩
    · exact ⟨.send e .acknowledgment,by simp [taskOf,source]⟩
    · exact ⟨.internal i command,by simp [taskOf]⟩
    · cases report
      exact ⟨.respond i (),by simp [taskOf]⟩
  covers a := by
    cases a with
    | invoke _ x => exact x.elim
    | stop | receive =>
      simp [taskOf,LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | respond j x =>
      cases x
      by_cases here : j = i <;>
        simp [here,taskOf,LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | internal j command =>
      by_cases here : j = i <;>
        simp [here,taskOf,LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e frame =>
      cases frame <;> by_cases here : G.source e = i <;>
        simp [here,taskOf,LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
  disjoint := fun first second => Option.some.inj (first.symm.trans second)

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root b old parents) :=
  PointToPoint.tasks (endpoints G root b old parents) (processTasks G root b old parents)

end DistributedAlgorithms.HybridBFS.Integrated


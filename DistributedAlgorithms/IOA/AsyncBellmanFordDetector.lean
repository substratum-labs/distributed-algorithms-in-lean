import DistributedAlgorithms.IOA.AsyncBellmanFordModel

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

noncomputable section

inductive Frame where
  | work (estimate : ℝ≥0)
  | acknowledgment
  deriving Nonempty

structure Local (Edge : Type) where
  work : AsyncBellmanFord.Local Edge
  engagesVia : Option Edge
  outstanding : Edge → Nat
  acknowledgments : Edge → Nat
  reported : Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Frame Empty Unit Unit
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Frame

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable (G : Wiring Node Edge) (root : Node) (w : Weights G)

def start (i : Node) : Local Edge :=
  ⟨AsyncBellmanFord.initial G root i,none,fun _ => 0,fun _ => 0,false⟩

def engaged (i : Node) (s : Local Edge) : Prop := i = root ∨ s.engagesVia.isSome

def readyToReturn (i : Node) (s : Local Edge) : Prop :=
  ∀ e, G.source e = i → s.work.pending e = [] ∧ s.outstanding e = 0

def workReceived (i : Node) (e : Edge) (m : ℝ≥0) (s : Local Edge) : Local Edge :=
  if s.work.stopped = true then s else
    let next := AsyncBellmanFord.relax G w i e m s.work
    if i = root ∨ s.engagesVia.isSome then
      {s with
        work := next
        acknowledgments := Function.update s.acknowledgments (G.reverse e) (s.acknowledgments (G.reverse e)+1)}
    else
      {s with work := next,engagesVia := some e}

def ackReceived (e : Edge) (s : Local Edge) : Local Edge :=
  {s with outstanding := Function.update s.outstanding (G.reverse e) (s.outstanding (G.reverse e)-1)}

def ackSent (e : Edge) (s : Local Edge) : Local Edge :=
  {s with acknowledgments := Function.update s.acknowledgments e (s.acknowledgments e-1)}

def returnToParent (e : Edge) (s : Local Edge) : Local Edge :=
  {s with
    engagesVia := none
    acknowledgments := Function.update s.acknowledgments (G.reverse e) (s.acknowledgments (G.reverse e)+1)}

/-- Acknowledgment obligations are separate from shortest-path parent
pointers. A first receipt engages an idle nonroot until it returns the
withheld acknowledgment. -/
def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e (.work m),t =>
    G.source e = i ∧ engaged root i s ∧ s.work.stopped = false ∧
      ∃ tail, s.work.pending e = m::tail ∧
        t = {s with
          work := {s.work with pending := Function.update s.work.pending e tail}
          outstanding := Function.update s.outstanding e (s.outstanding e+1)}
  | .send e .acknowledgment,t =>
    G.source e = i ∧ s.work.stopped = false ∧ s.acknowledgments e > 0 ∧ t = ackSent e s
  | .receive e (.work m),t => G.target e = i ∧ t = workReceived G root w i e m s
  | .receive e .acknowledgment,t => G.target e = i ∧ t = ackReceived G e s
  | .internal j (),t =>
    j = i ∧ i ≠ root ∧ s.work.stopped = false ∧ readyToReturn G i s ∧
      ∃ e, s.engagesVia = some e ∧ t = returnToParent G e s
  | .respond j (),t =>
    j = i ∧ i = root ∧ s.work.stopped = false ∧ readyToReturn G i s ∧
      s.reported = false ∧ t = {s with reported := true}
  | .stop j,t => j = i ∧ t = {s with work := {s.work with stopped := true}}
  | .invoke _ x,_ => nomatch x

def process (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = start G root i
  step := localStep G root w i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | respond j x | internal j x =>
      cases x
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control]
    | send e frame | receive e frame =>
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

def endpoints : PointToPoint.Endpoints G.toTopology (fun _ => Local Edge) Frame Empty Unit Unit :=
  ⟨process G root w,fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root w)

abbrev Outgoing (i : Node) := {e : Edge // G.source e = i}
abbrev Job (i : Node) := Outgoing G i ⊕ (Outgoing G i ⊕ Bool)

def taskOf (i : Node) : Act Node Edge → Option (Job G i)
  | .send e (.work _) =>
    if h : G.source e = i then some (.inl ⟨e,h⟩) else none
  | .send e .acknowledgment =>
    if h : G.source e = i then some (.inr (.inl ⟨e,h⟩)) else none
  | .internal j () => if j = i then some (.inr (.inr false)) else none
  | .respond j () => if j = i then some (.inr (.inr true)) else none
  | _ => none

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G root w i) where
  Task := Job G i
  member c a := taskOf G i a = some c
  nonempty c := by
    rcases c with ⟨e,source⟩ | (⟨e,source⟩ | job)
    · exact ⟨.send e (.work 0),by simp [taskOf,source]⟩
    · exact ⟨.send e .acknowledgment,by simp [taskOf,source]⟩
    · cases job
      · exact ⟨.internal i (),by simp [taskOf]⟩
      · exact ⟨.respond i (),by simp [taskOf]⟩
  covers a := by
    cases a with
    | invoke _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,taskOf]
      split <;> simp
    | send e frame =>
      cases frame <;>
        by_cases here : G.source e = i <;>
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,taskOf,here]
    | internal j x | respond j x =>
      cases x
      by_cases here : j = i <;>
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,taskOf,here]
  disjoint hc hd := Option.some.inj (hc.symm.trans hd)

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root w) :=
  PointToPoint.tasks (endpoints G root w) (processTasks G root w)

def workAction : Act Node Edge → Option (AsyncBellmanFord.Act Node Edge)
  | .send e (.work m) => some (.send e m)
  | .receive e (.work m) => some (.receive e m)
  | .stop i => some (.stop i)
  | .invoke _ x => nomatch x
  | _ => none

/-- Detector-only steps do not change the underlying local relaxation.
Work and stop transitions retain the same local work step. -/
theorem preserves_local_work {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root w i s a t) :
    match workAction a with
    | some b => AsyncBellmanFord.localStep G w i s.work b t.work
    | none => t.work = s.work := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨here,eq⟩ := move
    exact ⟨here,by rw [eq]⟩
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,e,_,eq⟩ := move
    rw [eq]
    rfl
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,eq⟩ := move
    rw [eq]
    rfl
  | send e frame =>
    cases frame with
    | work m =>
      obtain ⟨here,_,active,tail,waiting,eq⟩ := move
      exact ⟨here,active,tail,waiting,by rw [eq]⟩
    | acknowledgment =>
      obtain ⟨_,_,_,eq⟩ := move
      rw [eq]
      rfl
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,eq⟩ := move
      rw [eq]
      rfl
    | work m =>
      obtain ⟨here,eq⟩ := move
      refine ⟨here,?_⟩
      rw [eq,workReceived]
      by_cases stopped : s.work.stopped = true
      · rw [ite_eq_left stopped]
        simp [AsyncBellmanFord.relax,stopped]
      · rw [ite_eq_right stopped]
        split <;> rfl

end
end DistributedAlgorithms.AsyncBellmanFord.Detector

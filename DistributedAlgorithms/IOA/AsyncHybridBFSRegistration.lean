import DistributedAlgorithms.IOA.AsyncSpanningTreeModel

namespace DistributedAlgorithms.HybridBFS.Registration

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]

/-- Outgoing registration notices are sent to candidate parents on
reverse ports. The receiver stores only the child flags for its own ports. -/
structure Local (Edge : Type) where
  parent : Option Edge
  children : Edge → Bool
  pending : Edge → List Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Bool (Option Edge) Empty Empty
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Bool

variable (G : Wiring Node Edge)

/-- A parent update withdraws the old registration and issues a new one
on the reverse of the chosen incoming port. Each reverse FIFO preserves
the order of the notices to the corresponding parent. -/
def changeParent (i : Node) (next : Option Edge) (s : Local Edge) : Local Edge :=
  if (∀ e, next = some e → G.target e = i) ∧ next ≠ s.parent then
    {s with
      parent := next
      pending := fun d =>
        s.pending d ++
          if s.parent = some (G.reverse d) then [false]
          else if next = some (G.reverse d) then [true] else []}
  else s

def receiveFlag (e : Edge) (m : Bool) (s : Local Edge) : Local Edge :=
  {s with children := Function.update s.children (G.reverse e) m}

def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .invoke j choice,t => j = i ∧ t = changeParent G i choice s
  | .send e m,t => G.source e = i ∧
    ∃ tail, s.pending e = m::tail ∧ t = {s with pending := Function.update s.pending e tail}
  | .receive e m,t => G.target e = i ∧ t = receiveFlag G e m s
  | .stop j,t => j = i ∧ t = s
  | .respond _ x,_ | .internal _ x,_ => nomatch x

variable (oldParent : Node → Option Edge) (registered : Edge → Bool)

def initial (i : Node) : Local Edge :=
  ⟨oldParent i,fun e => if G.source e = i then registered e else false, fun _ => []⟩

def process (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = initial G oldParent registered i
  step := localStep G i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | respond _ x | internal _ x => exact x.elim
    | invoke j _ | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e _ | receive e _ =>
      obtain ⟨here,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  input_enabled := by
    intro s a role
    cases a with
    | respond _ x | internal _ x => exact x.elim
    | invoke j _ | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | receive e m =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | send =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at role
      split at role <;> contradiction

def endpoints :
    PointToPoint.Endpoints G.toTopology (fun _ => Local Edge) Bool (Option Edge) Empty Empty :=
  ⟨process G oldParent registered,fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G oldParent registered)

abbrev node (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)
abbrev transit (s : Config Node Edge) (e : Edge) : List Bool := s (.inr e)

def actor : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .stop i | .invoke i _ | .respond i _ | .internal i _ => i

variable {G oldParent registered}

theorem actor_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G oldParent registered).step s a t) :
    localStep G (actor G a) (node s (actor G a)) a (node t (actor G a)) := by
  have part : Participates (process G oldParent registered (actor G a))
      (node s (actor G a)) a (node t (actor G a)) := move.2 (.inl (actor G a))
  cases a <;>
    simpa [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part

theorem other_node {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G oldParent registered).step s a t) {i : Node} (different : actor G a ≠ i) :
    node t i = node s i := by
  have part : Participates (process G oldParent registered i) (node s i) a (node t i) := move.2 (.inl i)
  cases a <;> simp_all [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

def channelPort : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

theorem channel_unchanged {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G oldParent registered).step s a t) (off : channelPort a ≠ some e) :
    transit t e = transit s e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Bool) (Act Node Edge))
      (transit s e) a (transit t e) := move.2 (.inr e)
  cases a <;> simp_all [channelPort,Participates,PointToPoint.fifo,
    LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

theorem sent_appends {s t : Config Node Edge} {e : Edge} {m : Bool}
    (move : (network G oldParent registered).step s (.send e m) t) :
    transit t e = transit s e ++ [m] := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Bool) (Act Node Edge))
      (transit s e) (.send e m) (transit t e) := move.2 (.inr e)
  cases m <;> simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using h

theorem received_removes {s t : Config Node Edge} {e : Edge} {m : Bool}
    (move : (network G oldParent registered).step s (.receive e m) t) :
    transit s e = m :: transit t e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Bool) (Act Node Edge))
      (transit s e) (.receive e m) (transit t e) := move.2 (.inr e)
  cases m <;> simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using h

end DistributedAlgorithms.HybridBFS.Registration

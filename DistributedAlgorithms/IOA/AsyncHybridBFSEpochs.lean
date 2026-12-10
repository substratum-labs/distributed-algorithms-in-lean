import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedDiscoveryPayload

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]

inductive Payload where
  | work (job : Integrated.Job)
  | ack (found : Bool)
  | finish
  deriving DecidableEq, Nonempty

structure Packet where
  epoch : Nat
  payload : Payload
  deriving DecidableEq, Nonempty

inductive Command where
  | block (command : Integrated.Command)
  | close
  | advance
  | finish
  deriving DecidableEq

instance : Countable Command := by
  let code : Command → Nat
    | .block .begin => 0
    | .block .release => 1
    | .close => 2
    | .advance => 3
    | .finish => 4
  apply Function.Injective.countable (f := code)
  intro a b same
  cases a <;> cases b <;> (try cases_type* Integrated.Command) <;> simp_all [code]

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Packet Empty Nat Command

structure Local (Edge : Type) where
  epoch : Nat
  startDepth : Option Nat
  startParent : Option Edge
  core : Integrated.LocalState Edge
  found : Bool
  finished : Bool
  finishPending : Edge → Bool
  returned : Bool

variable (G : Wiring Node Edge) (root : Node) (width : Nat)

def blockAt (width epoch : Nat) : Block := ⟨epoch * width, width⟩

def initial (i : Node) : Local Edge :=
  let old : Node → Option Nat := fun j => if j = root then some 0 else none
  ⟨0,old i,none,Integrated.makeInitial G old (fun _ => none) i,false,false,fun _ => false,false⟩

/-- Opening a fresh epoch copies only this process's local snapshot. -/
def reset (epoch : Nat) (s : Local Edge) : Local Edge :=
  ⟨epoch,s.core.search.work.distance,s.core.search.work.parent,
    { search := ⟨⟨s.core.search.work.distance,s.core.search.work.parent,fun _ => []⟩,false⟩
      wakePending := fun _ => false
      oldChildren := s.core.children
      children := s.core.children
      registrationPending := fun _ => []
      engagedVia := none
      outstanding := fun _ => 0
      acks := fun _ => 0
      stopped := s.core.stopped
      reported := false },
    false,false,fun _ => false,false⟩

def localDrained (i : Node) (s : Local Edge) : Prop :=
  s.core.engagedVia = none ∧ Integrated.ready G i s.core ∧
  ∀ e, G.source e = i → s.core.acks e = 0

def inner (i : Node) (s : Local Edge) (a : Integrated.Act Node Edge)
    (next : Integrated.LocalState Edge) : Prop :=
  Integrated.localStep G root (blockAt width s.epoch)
    (fun _ => s.startDepth) (fun _ => s.startParent) i s.core a next

/-- Received work is interpreted with the locally saved starting depth and
parent of the packet's epoch. A first search may precede the tree wake. -/
def acceptWork (i : Node) (e : Edge) (job : Integrated.Job) (s : Local Edge) : Local Edge :=
  let next := Integrated.receiveWork G root (blockAt width s.epoch)
    (fun _ => s.startDepth) (fun _ => s.startParent) i e job s.core
  let learned := match job with
    | .search _ => s.core.search.work.distance.isNone && next.search.work.distance.isSome
    | _ => false
  {s with core := next, found := s.found || learned}

def finishHere (s : Local Edge) : Local Edge :=
  {s with finished := true, finishPending := s.core.children}

/-- The guards only inspect the recipient's memory and the incoming packet.
Stale packets and inapplicable inputs leave that local state unchanged. -/
noncomputable def receivePacket (i : Node) (e : Edge) (p : Packet) (s : Local Edge) : Local Edge := by
  classical
  exact if s.core.stopped || s.finished then s else
    match p.payload with
    | .work job =>
      if p.epoch = s.epoch then acceptWork G root width i e job s
      else if s.epoch < p.epoch ∧ i ≠ root ∧ localDrained G i s then
        acceptWork G root width i e job (reset p.epoch s)
      else s
    | .ack flag =>
      if p.epoch = s.epoch then
        let back := G.reverse e
        let debt := Function.update s.core.outstanding back (s.core.outstanding back - 1)
        {s with core := {s.core with outstanding := debt}, found := s.found || flag}
      else s
    | .finish =>
      if i ≠ root ∧ s.epoch = p.epoch ∧ s.core.search.work.parent = some e ∧ localDrained G i s then
        finishHere s
      else s

/-- Root advance and finish are enabled only after closing the current block.
No process receives a globally supplied snapshot on a transition. -/
noncomputable def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .internal j (.block command),t =>
    j = i ∧ s.finished = false ∧
      ∃ next, inner G root width i s (.internal j command) next ∧ t = {s with core := next}
  | .internal j .close,t =>
    j = i ∧ s.finished = false ∧
      ∃ next, inner G root width i s (.respond j ()) next ∧ t = {s with core := next}
  | .internal j .advance,t =>
    j = i ∧ i = root ∧ s.core.stopped = false ∧ s.finished = false ∧
      s.core.reported = true ∧ s.found = true ∧ localDrained G i s ∧ t = reset (s.epoch+1) s
  | .internal j .finish,t =>
    j = i ∧ i = root ∧ s.core.stopped = false ∧ s.finished = false ∧
      s.core.reported = true ∧ s.found = false ∧ localDrained G i s ∧ t = finishHere s
  | .send e p,t =>
    G.source e = i ∧ p.epoch = s.epoch ∧
      (match p.payload with
       | .work job => s.finished = false ∧
         ∃ next, inner G root width i s (.send e (.work job)) next ∧ t = {s with core := next}
       | .ack flag => s.finished = false ∧ flag = s.found ∧
         ∃ next, inner G root width i s (.send e .acknowledgment) next ∧ t = {s with core := next}
       | .finish => s.core.stopped = false ∧ s.finished = true ∧ s.finishPending e = true ∧
         t = {s with finishPending := Function.update s.finishPending e false})
  | .receive e p,t => G.target e = i ∧ t = receivePacket G root width i e p s
  | .respond j result,t =>
    j = i ∧ s.core.stopped = false ∧ s.finished = true ∧ s.returned = false ∧
      s.core.search.work.distance = some result ∧ t = {s with returned := true}
  | .stop j,t => j = i ∧ t = {s with core := {s.core with stopped := true}}
  | .invoke _ impossible,_ => nomatch impossible

noncomputable def process (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = initial G root i
  step := localStep G root width i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ impossible => exact impossible.elim
    | send e p =>
      have source := step.1
      simp [PointToPoint.role,PointToPoint.control,source]
    | receive e p =>
      have target := step.1
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,target]
    | stop j =>
      have here := step.1
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
    | respond j result =>
      have here := step.1
      simp [PointToPoint.role,PointToPoint.control,here]
    | internal j cmd =>
      cases cmd <;> exact by
        have here := step.1
        simp [PointToPoint.role,PointToPoint.control,here]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ impossible => exact impossible.elim
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | receive e p =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | send | respond | internal =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at role
      split at role <;> contradiction

noncomputable def endpoints :
    PointToPoint.Endpoints G.toTopology (fun _ => Local Edge) Packet Empty Nat Command :=
  ⟨process G root width, fun _ _ => rfl⟩

abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Packet

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root width)

abbrev node (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)
abbrev transit (s : Config Node Edge) (e : Edge) : List Packet := s (.inr e)

end DistributedAlgorithms.HybridBFS.Epochs


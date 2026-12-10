import DistributedAlgorithms.IOA.AsyncBellmanFordBFS

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

inductive Frame where
  | phase (layer : Nat)
  | search (layer : Nat)
  | answer (layer : Nat) (found : Bool)
  | done (layer : Nat) (found : Bool)
  | finished
  deriving Nonempty

inductive Mode where
  | idle
  | advance (layer : Nat)
  | active (layer : Nat)
  | done
  deriving DecidableEq

inductive Command where
  | begin
  | complete
  deriving DecidableEq

structure Local (Edge : Type) where
  depth : Option Nat
  parent : Option Edge
  children : Edge → Bool
  mode : Mode
  lastPhase : Option Nat
  waitAnswer : Edge → Bool
  waitDone : Edge → Bool
  found : Bool
  pending : Edge → List Frame
  notified : Bool
  reported : Bool
  stopped : Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Frame Empty (Option Edge) Command
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Frame

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable (G : Wiring Node Edge) (root : Node)

def start (i : Node) : Local Edge :=
  { depth := if i = root then some 0 else none, parent := none, children := fun _ => false
    mode := if i = root then .advance 0 else .idle, lastPhase := none
    waitAnswer := fun _ => false, waitDone := fun _ => false, found := false, pending := fun _ => []
    notified := false, reported := false, stopped := false }

def appendOn (s : Local Edge) (e : Edge) (m : Frame) : Local Edge :=
  {s with pending := Function.update s.pending e (s.pending e ++ [m])}

def searchEligible (i : Node) (s : Local Edge) (d : Edge) : Prop :=
  G.source d = i ∧ s.parent ≠ some (G.reverse d)

def childPort (i : Node) (s : Local Edge) (d : Edge) : Prop :=
  G.source d = i ∧ s.children d = true

instance (i : Node) (s : Local Edge) (d : Edge) : Decidable (searchEligible G i s d) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (i : Node) (s : Local Edge) (d : Edge) : Decidable (childPort G i s d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Only the frontier searches. Previously discovered interior nodes instead
pass the phase down the existing child ports and wait for their returns. -/
def startLayer (i : Node) (h : Nat) (s : Local Edge) : Local Edge :=
  if s.depth = some h then
    {s with
      mode := .active h
      lastPhase := some h
      found := false
      waitAnswer := fun d => decide (searchEligible G i s d)
      waitDone := fun _ => false
      pending := fun d => if searchEligible G i s d then s.pending d ++ [.search h] else s.pending d}
  else
    {s with
      mode := .active h
      lastPhase := some h
      found := false
      waitAnswer := fun _ => false
      waitDone := fun d => decide (childPort G i s d)
      pending := fun d => if childPort G i s d then s.pending d ++ [.phase h] else s.pending d}

def finishNotify (i : Node) (s : Local Edge) : Local Edge :=
  {s with
    mode := .done
    notified := true
    pending := fun d => if childPort G i s d then s.pending d ++ [.finished] else s.pending d}

def phaseReceived (i : Node) (e : Edge) (h : Nat) (s : Local Edge) : Local Edge :=
  if s.mode = .idle ∧ s.parent = some e ∧
      (s.depth.map (fun d => decide (d ≤ h))).getD false = true ∧
      (s.lastPhase.map (fun old => decide (old < h))).getD true = true then startLayer G i h s else s

def searchReceived (e : Edge) (h : Nat) (s : Local Edge) : Local Edge :=
  if s.depth = none then
    appendOn {s with depth := some (h+1),parent := some e} (G.reverse e) (.answer h true)
  else
    appendOn s (G.reverse e) (.answer h false)

def answerReceived (e : Edge) (h : Nat) (found : Bool) (s : Local Edge) : Local Edge :=
  let port := G.reverse e
  if s.mode = .active h ∧ s.waitAnswer port = true then
    {s with
      waitAnswer := Function.update s.waitAnswer port false
      children := if found then Function.update s.children port true else s.children
      found := s.found || found}
  else s

def doneReceived (e : Edge) (h : Nat) (found : Bool) (s : Local Edge) : Local Edge :=
  let port := G.reverse e
  if s.mode = .active h ∧ s.waitDone port = true then
    {s with waitDone := Function.update s.waitDone port false,found := s.found || found}
  else s

def handleFrame (i : Node) (e : Edge) (s : Local Edge) : Frame → Local Edge
  | .phase h => phaseReceived G i e h s
  | .search h => searchReceived G e h s
  | .answer h found => answerReceived G e h found s
  | .done h found => doneReceived G e h found s
  | .finished =>
    if s.mode = .idle ∧ s.parent = some e ∧ !s.notified then finishNotify G i s else s

def receiveFrame (i : Node) (e : Edge) (m : Frame) (s : Local Edge) : Local Edge :=
  if s.stopped then s else handleFrame G i e s m

def localDone (i : Node) (s : Local Edge) : Prop :=
  ∀ d, G.source d = i → s.waitAnswer d = false ∧ s.waitDone d = false

/-- Phase completion is justified by local search replies or local child
returns. The root starts the next phase only after its own reduction. -/
def closeLayer (i : Node) (h : Nat) (s : Local Edge) (t : Local Edge) : Prop :=
  if i = root then
    t = if s.found then {s with mode := .advance (h+1)} else finishNotify G i s
  else
    ∃ e, s.parent = some e ∧ t = appendOn {s with mode := .idle} (G.reverse e) (.done h s.found)

def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send d m,t =>
    G.source d = i ∧ s.stopped = false ∧ ∃ tail, s.pending d = m::tail ∧
      t = {s with pending := Function.update s.pending d tail}
  | .receive d m,t => G.target d = i ∧ t = receiveFrame G i d m s
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .internal j .begin,t =>
    j = i ∧ i = root ∧ s.stopped = false ∧ ∃ layer, s.mode = .advance layer ∧ t = startLayer G i layer s
  | .internal j .complete,t =>
    j = i ∧ s.stopped = false ∧ localDone G i s ∧ ∃ h, s.mode = .active h ∧ closeLayer G root i h s t
  | .respond j p,t =>
    j = i ∧ s.stopped = false ∧ s.notified = true ∧ s.reported = false ∧ p = s.parent ∧
      t = {s with reported := true}
  | .invoke _ x,_ => nomatch x

def process (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = start root i
  step := localStep G root i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | internal j cmd =>
      cases cmd <;>
        obtain ⟨rfl,_⟩ := step <;>
        simp [PointToPoint.role,PointToPoint.control]
    | respond j x =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control]
    | send e _ | receive e _ =>
      obtain ⟨here,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x => exact x.elim
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | receive e m =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | send | respond | internal =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at role
      split at role <;> contradiction

def endpoints : PointToPoint.Endpoints G.toTopology (fun _ => Local Edge) Frame Empty (Option Edge) Command :=
  ⟨process G root,fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root)

abbrev Outgoing (i : Node) := {e : Edge // G.source e = i}
instance : Countable Command := by
  let code : Command → Bool := fun
    | .begin => false
    | .complete => true
  exact Function.Injective.countable (f := code) (by
    intro a b equal
    cases a <;> cases b <;> simp_all [code])

abbrev Job (i : Node) := Outgoing G i ⊕ (Command ⊕ Unit)

def taskOf (i : Node) : Act Node Edge → Option (Job G i)
  | .send d _ => if h : G.source d = i then some (.inl ⟨d,h⟩) else none
  | .internal j cmd => if j = i then some (.inr (.inl cmd)) else none
  | .respond j _ => if j = i then some (.inr (.inr ())) else none
  | _ => none

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G root i) where
  Task := Job G i
  member c a := taskOf G i a = some c
  nonempty c := by
    rcases c with ⟨port,owned⟩ | (command | output)
    · exact ⟨.send port .finished,by simp [taskOf,owned]⟩
    · exact ⟨.internal i command,by simp [taskOf]⟩
    · cases output
      exact ⟨.respond i none,by simp [taskOf]⟩
  covers a := by
    cases a with
    | invoke _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,taskOf]
      split <;> simp
    | send e _ =>
      by_cases owned : G.source e = i <;>
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,taskOf,owned]
    | internal j _ | respond j _ =>
      by_cases here : j = i <;>
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,taskOf,here]
  disjoint a b := Option.some.inj (a.symm.trans b)

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root) :=
  PointToPoint.tasks (endpoints G root) (processTasks G root)

end DistributedAlgorithms.LayeredBFS

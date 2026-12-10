import DistributedAlgorithms.IOA.AsyncSpanningTreeModel
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! One rooted broadcast with replies along the same paired ports.
Positive replies carry a completed subtree's maximum contribution.
Negative replies acknowledge searches that did not establish parenthood. -/
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)
open IOA.PointToPoint (Endpoints)

inductive Reply where
  | nonChild
  | childComplete (aggregate : Nat)
  deriving DecidableEq, Nonempty

inductive Packet where
  | search (payload : Nat)
  | answer (reply : Reply)
  deriving DecidableEq, Nonempty

structure Local (Edge : Type) where
  payload : Option Nat
  parent : Option Edge
  heard : Edge → Bool
  sent : Edge → Bool
  refusals : Edge → Bool
  replies : Edge → Option Reply
  completed : Bool
  stopped : Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Packet Empty Nat Empty
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Packet

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable (G : Wiring Node Edge) (root : Node)

def initial (value : Nat) (i : Node) : Local Edge where
  payload := if i = root then some value else none
  parent := none
  heard := fun _ => false
  sent := fun _ => false
  refusals := fun _ => false
  replies := fun _ => none
  completed := false
  stopped := false

def outgoing (i : Node) (s : Local Edge) : Finset Edge :=
  Finset.univ.filter fun e => G.source e = i ∧ s.parent.map G.reverse ≠ some e

def ready (i : Node) (s : Local Edge) : Prop :=
  s.payload.isSome ∧ ∀ e ∈ outgoing G i s, (s.replies e).isSome

def childValue : Option Reply → Nat
  | some (.childComplete result) => result
  | _ => 0

def childReply : Option Reply → Bool
  | some (.childComplete _) => true
  | _ => false

def children (i : Node) (s : Local Edge) : Finset Edge :=
  (outgoing G i s).filter fun e => childReply (s.replies e)

def aggregate (own : Nat) (i : Node) (s : Local Edge) : Nat :=
  max own ((outgoing G i s).sup fun e => childValue (s.replies e))

/-- A first search adopts the sender and the broadcast payload. A search
on any other link is acknowledged as a nonchild. Every search is handled
at most once per incoming link. -/
def searchReceived (i : Node) (e : Edge) (value : Nat) (s : Local Edge) : Local Edge :=
  if s.stopped || s.heard e then s
  else
    let recorded := {s with heard := Function.update s.heard e true}
    if i ≠ root ∧ s.payload = none then
      {recorded with payload := some value,parent := some e}
    else {recorded with refusals := (Function.update s.refusals (G.reverse e) true)}

def answerReceived (e : Edge) (reply : Reply) (s : Local Edge) : Local Edge :=
  let request := G.reverse e
  if s.stopped = false ∧ s.sent request = true ∧ s.replies request = none then
    {s with replies := (Function.update s.replies request (some reply))}
  else s

/-- Each search gets either an immediate negative response or a positive
response once the new child has obtained all of its own responses. The
root's result uses exactly the same readiness rule as a child's response. -/
def localStep (own : Nat) (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e (.search value),t =>
    e ∈ outgoing G i s ∧ s.stopped = false ∧ s.payload = some value ∧ s.sent e = false ∧
      t = {s with sent := (Function.update s.sent e true)}
  | .send e (.answer .nonChild),t =>
    G.source e = i ∧ s.stopped = false ∧ s.refusals e = true ∧
      t = {s with refusals := (Function.update s.refusals e false)}
  | .send e (.answer (.childComplete value)),t =>
    G.source e = i ∧ i ≠ root ∧ s.stopped = false ∧ s.completed = false ∧
      s.parent.map G.reverse = some e ∧ ready G i s ∧ value = aggregate G own i s ∧
      t = {s with completed := true}
  | .receive e (.search value),t =>
    G.target e = i ∧ t = searchReceived G root i e value s
  | .receive e (.answer response),t =>
    G.target e = i ∧ t = answerReceived G e response s
  | .respond j value,t =>
    j = i ∧ i = root ∧ s.stopped = false ∧ s.completed = false ∧ ready G i s ∧
      value = aggregate G own i s ∧ t = {s with completed := true}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ | .internal _ x,_ => nomatch x

private theorem send_owner (own : Nat) (i : Node) {s t : Local Edge} {e : Edge} {m : Packet}
    (step : localStep G root own i s (.send e m) t) : G.source e = i := by
  cases m with
  | search _ => exact (Finset.mem_filter.mp step.1).2.1
  | answer reply => cases reply <;> exact step.1

def process (value own : Nat) (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = initial root value i
  step := localStep G root own i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond j _ | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e m =>
      have here := send_owner G root own i step
      simp [PointToPoint.role,PointToPoint.control,here]
    | receive e m =>
      have here : G.target e = i := by cases m <;> exact step.1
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
    | receive e m =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      cases m <;> exact ⟨_,here,rfl⟩

def endpoints (value : Nat) (input : Node → Nat) :
    Endpoints G.toTopology (fun _ => Local Edge) Packet Empty Nat Empty :=
  ⟨fun i => process G root value (input i) i,fun _ _ => rfl⟩

noncomputable abbrev network (value : Nat) (input : Node → Nat) :
    Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root value input)

/-- A port offers three independent jobs. A nonchild reply and a search
on the same port can both be pending, so both receive fair service. -/
def sendKind : Packet → Fin 3
  | .search _ => 0
  | .answer .nonChild => 1
  | .answer (.childComplete _) => 2

def kindSample : Fin 3 → Packet
  | 0 => .search 0
  | 1 => .answer .nonChild
  | 2 => .answer (.childComplete 0)

theorem sendKind_sample (c : Fin 3) : sendKind (kindSample c) = c := by decide +revert

def processTasks [Countable Edge] (value own : Nat) (i : Node) :
    TaskPartition (process G root value own i) where
  Task := ({e : Edge // G.source e = i} × Fin 3) ⊕ Unit
  member c a := match a with
    | .send e m => ∃ port : {e : Edge // G.source e = i}, c = .inl (port,sendKind m) ∧ e = port.val
    | .respond j _ => c = .inr () ∧ j = i
    | _ => False
  nonempty
    | .inl (port,kind) => ⟨.send port.val (kindSample kind),port,by rw [sendKind_sample],rfl⟩
    | .inr () => ⟨.respond i 0,rfl,rfl⟩
  covers a := by
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | send e m =>
      have localIff : LocallyControlled (process G root value own i) (.send e m) ↔ G.source e = i := by
        by_cases here : G.source e = i <;>
          simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,
            PointToPoint.listener,here]
      rw [localIff]
      constructor
      · intro here
        exact ⟨.inl (⟨e,here⟩,sendKind m),⟨e,here⟩,rfl,rfl⟩
      · rintro ⟨_,⟨port,_,rfl⟩⟩
        exact port.property
    | respond j _ =>
      by_cases here : j = i <;>
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,
          PointToPoint.listener,here]
  disjoint := by
    intro c d a hc hd
    cases a with
    | send e m =>
      obtain ⟨first,rfl,equalFirst⟩ := hc
      obtain ⟨second,rfl,equalSecond⟩ := hd
      have same : first = second := Subtype.ext (equalFirst.symm.trans equalSecond)
      rw [same]
    | respond => exact hc.1.trans hd.1.symm
    | internal | receive | stop | invoke => exact hc.elim

abbrev tasks [Countable Node] [Countable Edge] (value : Nat) (input : Node → Nat) :
    TaskPartition (network G root value input) :=
  PointToPoint.tasks (endpoints G root value input) (fun i => processTasks G root value (input i) i)

end DistributedAlgorithms.AsyncBroadcastAck

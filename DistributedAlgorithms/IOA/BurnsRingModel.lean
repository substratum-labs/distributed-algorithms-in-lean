import DistributedAlgorithms.HS
import DistributedAlgorithms.IOA.PointToPoint

/-! Uniform endpoints and boundary-delayed lines for the asynchronous ring
message lower bound. -/
namespace DistributedAlgorithms.Burns

open IOA
open HS (Side)

/-- The endpoint receives its identifier only during initialization.
Its transitions have no access to the ring size or to its position. -/
structure Protocol (State Message Private : Type) where
  initial : Nat → State → Prop
  initialized : ∀ id, ∃ s, initial id s
  send : State → Side → Message → State → Prop
  receive : State → Side → Message → State → Prop
  inputEnabled : ∀ s d m, ∃ t, receive s d m t
  internal : State → Private → State → Prop
  announce : State → State → Prop

abbrev Edge (Node : Type) := Node × Side
abbrev Config (Node State Message : Type) :=
  PointToPoint.NetworkState (fun _ : Node => State) (Edge Node) Message
abbrev Act (Node Message Private : Type) :=
  PointToPoint.Action Node (Edge Node) Message Empty Unit Private

variable {Node State Message Private : Type} [DecidableEq Node]

def topology (target : Edge Node → Node) : PointToPoint.Topology Node (Edge Node) :=
  ⟨Prod.fst,target⟩

def localStep (P : Protocol State Message Private) (target : Edge Node → Node) (i : Node)
    (s : State) : Act Node Message Private → State → Prop
  | .send e m, t => e.1 = i ∧ P.send s e.2 m t
  | .receive e m, t => target e = i ∧ P.receive s e.2.reverse m t
  | .internal j c, t => j = i ∧ P.internal s c t
  | .respond j _, t => j = i ∧ P.announce s t
  | .stop j, t => j = i ∧ t = s
  | .invoke _ x, _ => nomatch x

def endpoint (P : Protocol State Message Private) (target : Edge Node → Node)
    (ids : Node → Nat) (i : Node) : Automaton State (Act Node Message Private) where
  initial := P.initial (ids i)
  role := PointToPoint.role (topology target) (.inl i)
  step := localStep P target i
  initialized := P.initialized _
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | send e v =>
      obtain ⟨here,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,topology,here]
    | receive e v =>
      obtain ⟨here,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology,here]
    | internal j _ | respond j _ | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
  input_enabled := by
    intro s a h
    cases a with
    | invoke _ x => exact x.elim
    | send | internal | respond =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology] at h
      split at h <;> contradiction
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using h
      exact ⟨s,here,rfl⟩
    | receive e m =>
      have here : target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology] using h
      obtain ⟨t,step⟩ := P.inputEnabled s e.2.reverse m
      exact ⟨t,here,step⟩

def endpoints (P : Protocol State Message Private) (target : Edge Node → Node) (ids : Node → Nat) :
    PointToPoint.Endpoints (topology target) (fun _ => State) Message Empty Unit Private :=
  ⟨endpoint P target ids,fun _ _ => rfl⟩

noncomputable abbrev network (P : Protocol State Message Private) (target : Edge Node → Node)
    (ids : Node → Nat) : Automaton (Config Node State Message) (Act Node Message Private) :=
  PointToPoint.network (endpoints P target ids)

abbrev node (s : Config Node State Message) (i : Node) : State := s (.inl i)
abbrev queue (s : Config Node State Message) (e : Edge Node) : List Message := s (.inr e)

def ringTarget {n : Nat} [NeZero n] (e : Edge (Fin n)) : Fin n := HS.route e.1 e.2

/-- An open line delays delivery on wraparound edges. It still records
and charges each send to such an edge. -/
def insideLine {n : Nat} (e : Edge (Fin n)) : Prop :=
  match e.2 with
  | .left => 0 < e.1.val
  | .right => e.1.val + 1 < n

def boundaryQuiet (internalEdge : Edge Node → Prop) : Act Node Message Private → Prop
  | .receive e _ => internalEdge e
  | .stop _ => False
  | _ => True

def sends : List (Act Node Message Private) → Nat :=
  List.countP fun a => match a with
    | .send _ _ => true
    | _ => false

end DistributedAlgorithms.Burns

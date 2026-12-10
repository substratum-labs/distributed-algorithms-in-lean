import DistributedAlgorithms.IOA.PointToPoint
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace DistributedAlgorithms.AsyncFloodMax

open IOA
open IOA.PointToPoint (Topology Endpoints)

structure Packet where
  round : Nat
  value : Nat
  deriving DecidableEq, Nonempty

structure Local (Edge : Type) where
  values : List Nat
  sent : Edge → Nat
  incoming : Edge → List Packet
  announced : Bool
  stopped : Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Packet Empty Bool Unit
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Packet

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable (G : Topology Node Edge)

def initial (own : Nat) : Local Edge :=
  ⟨[own],fun _ => 0,fun _ => [],false,false⟩

def inbound (i : Node) : Finset Edge :=
  Finset.univ.filter fun e => G.target e = i

def nextRound (s : Local Edge) : Nat := s.values.length-1

def hasRound (s : Local Edge) (e : Edge) : Prop :=
  ∃ packet, (s.incoming e)[nextRound s]? = some packet ∧ packet.round = nextRound s

def nextValue (i : Node) (s : Local Edge) : Nat :=
  max (s.values.getLastD 0)
    ((inbound G i).sup fun e => ((s.incoming e)[nextRound s]?.getD ⟨0,0⟩).value)

def store (e : Edge) (packet : Packet) (s : Local Edge) : Local Edge :=
  if s.stopped then s else {s with incoming := Function.update s.incoming e (s.incoming e ++ [packet])}

/-- Independent sends can lag behind local advancement. Their cursors
preserve the order of tags on each outgoing FIFO. An advance consults
only messages of the next required round. Retained earlier entries
provide immutable occurrence indices for the proof. -/
def localStep (diameter own : Nat) (i : Node) (s : Local Edge) :
    Act Node Edge → Local Edge → Prop
  | .send e m,t => G.source e = i ∧ s.stopped = false ∧ s.sent e < diameter ∧
      m.round = s.sent e ∧ s.values[m.round]? = some m.value ∧
      t = {s with sent := Function.update s.sent e (m.round+1)}
  | .receive e m,t => G.target e = i ∧ t = store e m s
  | .internal j _,t => j = i ∧ s.stopped = false ∧ nextRound s < diameter ∧
      (∀ e ∈ inbound G i, hasRound s e) ∧ t = {s with values := s.values ++ [nextValue G i s]}
  | .respond j leader,t => j = i ∧ s.stopped = false ∧ s.announced = false ∧
      nextRound s = diameter ∧ leader = decide (s.values.getLastD 0 = own) ∧
      t = {s with announced := true}
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ => nomatch x

def process (diameter own : Nat) (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G (.inl i)
  initial s := s = initial own
  step := localStep G diameter own i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | respond j _ | stop j | internal j _ =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e _ | receive e _ =>
      obtain ⟨here,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x => exact x.elim
    | respond | internal | send =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at role
      split at role <;> contradiction
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | receive e m =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩

def endpoints (diameter : Nat) (uid : Node → Nat) :
    Endpoints G (fun _ => Local Edge) Packet Empty Bool Unit :=
  ⟨fun i => process G diameter (uid i) i, fun _ _ => rfl⟩

noncomputable abbrev network (diameter : Nat) (uid : Node → Nat) :
    Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G diameter uid)

def processTasks (diameter own : Nat) (i : Node) : TaskPartition (process G diameter own i) where
  Task := {e : Edge // G.source e = i} ⊕ Bool
  member c a := match a with
    | .send e _ => ∃ port : {e : Edge // G.source e = i}, c = .inl port ∧ e = port.val
    | .internal j _ => c = .inr false ∧ j = i
    | .respond j _ => c = .inr true ∧ j = i
    | _ => False
  nonempty
    | .inl port => ⟨.send port.val ⟨0,own⟩,port,rfl,rfl⟩
    | .inr false => ⟨.internal i (),rfl,rfl⟩
    | .inr true => ⟨.respond i true,rfl,rfl⟩
  covers a := by
    cases a with
    | invoke _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | send e m =>
      have localIff : LocallyControlled (process G diameter own i) (.send e m) ↔ G.source e = i := by
        by_cases here : G.source e = i <;>
          simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,
            PointToPoint.listener,here]
      rw [localIff]
      constructor
      · intro here
        exact ⟨.inl ⟨e,here⟩,⟨e,here⟩,rfl,rfl⟩
      · rintro ⟨_,⟨port,_,rfl⟩⟩
        exact port.property
    | internal j _ | respond j _ =>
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
    | internal | respond => exact hc.1.trans hd.1.symm
    | receive | stop | invoke => exact hc.elim

abbrev tasks [Countable Node] (diameter : Nat) (uid : Node → Nat) :
    TaskPartition (network G diameter uid) :=
  PointToPoint.tasks (endpoints G diameter uid) (fun i => processTasks G diameter (uid i) i)

end DistributedAlgorithms.AsyncFloodMax

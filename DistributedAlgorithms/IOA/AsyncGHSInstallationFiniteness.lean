import DistributedAlgorithms.IOA.AsyncGHSReportRequestIdentity
import Mathlib.Data.Set.Finite.Lattice

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An actual local Initiate head service at some process. -/
private def IsInstallation (r : Path (Config Node Port) (Action Node Port)) (j : Nat) : Prop :=
  ∃ i t p l core mode tail, r.events.get? j = some (.internal i (),t) ∧
    (r.stateAt j (.inl i)).inbox = (p,.initiate l core mode) :: tail

/-- A physical Initiate send event, independent of its payload. -/
def IsInitiateSend (r : Path (Config Node Port) (Action Node Port)) (s : Nat) : Prop :=
  ∃ p l core mode t, r.events.get? s = some (.send p (.initiate l core mode),t)

structure InstallationOrigin (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) where
  wire : Port
  level : Nat
  core : Nat
  mode : Mode
  sentAt : Nat
  deliveredAt : Nat
  sentState : Config Node Port
  deliveryState : Config Node Port
  serviceState : Config Node Port
  labels : List (Nat × (Port × Packet))
  sent : r.events.get? sentAt = some (.send wire (.initiate level core mode),sentState)
  delivered : r.events.get? deliveredAt = some (.receive wire (.initiate level core mode),deliveryState)
  handled : r.events.get? j = some (.internal (G.target wire) (),serviceState)
  head : inboxOccurrences G r (G.target wire) j =
    (deliveredAt,G.reverse wire,.initiate level core mode) :: labels
  ordinal : WireOccurrenceMatch r wire sentAt deliveredAt

theorem installation_has_origin_on_input_wire (run : r.IsExecution (network G))
    {j i t p l core mode tail} (service : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.initiate l core mode) :: tail) :
    ∃ origin : InstallationOrigin G r j, origin.wire = G.reverse p := by
  obtain ⟨d,before,labels,v,labeled,receive⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨s,earlier,u,sent,ordinal⟩ := receive_has_wire_occurrence run receive
  obtain ⟨_,_,_,target⟩ := inbox_occurrence_label_is_delivery G (labeled ▸ List.mem_cons_self ..)
  have serviceAtTarget : r.events.get? j = some (.internal (G.target (G.reverse p)) (),t) :=
    target.symm ▸ service
  have atTarget : inboxOccurrences G r (G.target (G.reverse p)) j =
      (d,p,.initiate l core mode) :: labels := target.symm ▸ labeled
  exact ⟨⟨G.reverse p,l,core,mode,s,d,u,v,t,labels,sent,receive,serviceAtTarget,
    by simpa only [G.reverse_reverse] using atTarget,ordinal⟩,rfl⟩

private theorem installation_has_physical_origin (run : r.IsExecution (network G))
    {j} (actual : IsInstallation r j) : Nonempty (InstallationOrigin G r j) := by
  obtain ⟨i,t,p,l,core,mode,tail,service,head⟩ := actual
  obtain ⟨origin,_⟩ := installation_has_origin_on_input_wire run service head
  exact ⟨origin⟩

theorem InstallationOrigin.same_send_same_service (run : r.IsExecution (network G))
    {i j} (first : InstallationOrigin G r i) (second : InstallationOrigin G r j)
    (same : first.sentAt = second.sentAt) : i = j := by
  obtain ⟨p,l,core,mode,s,d,u,v,t,labels,sent,received,handled,head,ordinal⟩ := first
  obtain ⟨q,l',core',mode',s',d',u',v',t',labels',sent',received',handled',head',ordinal'⟩ := second
  change s = s' at same
  subst s'
  have matchSend := Option.some.inj (sent.symm.trans sent')
  obtain ⟨samePort,metadata⟩ := PointToPoint.Action.send.inj (Prod.mk.inj matchSend).1
  subst q
  obtain ⟨rfl,rfl,rfl⟩ := Packet.initiate.inj metadata
  exact request_send_has_unique_installation run received received' ordinal ordinal'
    handled handled' head head'

/-- If physical Initiate sends are bounded by a finite prefix, then
all installations are also bounded by a finite prefix. This uses
occurrence identity, so equal metadata cannot create more services. -/
theorem bounded_initiate_sends_bound_installation_indices (run : r.IsExecution (network G))
    {cutoff : Nat} (sentBefore : ∀ s, IsInitiateSend r s → s < cutoff) :
    ∃ bound, ∀ i n, bound ≤ n → NoInstallation r i bound n := by
  classical
  let services := {j : Nat // IsInstallation r j}
  let origin (j : services) := (installation_has_physical_origin run j.property).some
  let sendIndex (j : services) : Fin cutoff :=
    ⟨(origin j).sentAt,sentBefore _ ⟨(origin j).wire,(origin j).level,(origin j).core,
      (origin j).mode,(origin j).sentState,(origin j).sent⟩⟩
  have injection : Function.Injective sendIndex := by
    intro i j equal
    exact Subtype.ext ((origin i).same_send_same_service run (origin j) (congrArg Fin.val equal))
  let finiteServices : Finite services := Finite.of_injective sendIndex injection
  have finite : Set.Finite {j : Nat | IsInstallation r j} := Set.toFinite _
  obtain ⟨last,upper⟩ := finite.bddAbove
  refine ⟨last+1,?_⟩
  intro i n after j earlier before t p l core mode tail event head
  exact (Nat.not_lt_of_ge (upper (show IsInstallation r j from ⟨i,t,p,l,core,mode,tail,event,head⟩))) earlier

/-- When physical Initiate sends have a finite upper index, levels,
cores and parents of all processes are eventually constant. -/
theorem bounded_initiate_sends_give_stable_metadata (run : r.IsExecution (network G))
    {cutoff : Nat} (sentBefore : ∀ s, IsInitiateSend r s → s < cutoff) :
    ∃ bound, ∀ n, bound ≤ n → ∀ i,
      (r.stateAt n (.inl i)).core = (r.stateAt bound (.inl i)).core ∧
      (r.stateAt n (.inl i)).level = (r.stateAt bound (.inl i)).level ∧
      (r.stateAt n (.inl i)).parent = (r.stateAt bound (.inl i)).parent := by
  obtain ⟨bound,stable⟩ := bounded_initiate_sends_bound_installation_indices run sentBefore
  exact ⟨bound,fun n after i => metadata_preserved_without_installation run after (stable i n after)⟩


end DistributedAlgorithms.GHS.Protocol


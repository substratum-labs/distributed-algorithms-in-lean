import DistributedAlgorithms.IOA.AsyncGHSFirstRejection
import DistributedAlgorithms.IOA.AsyncGHSTestSnapshot

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

structure SameCoreTestTrace (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (input : Port) where
  send : Nat
  delivery : Nat
  service : Nat
  level : Nat
  core : Nat
  sendBeforeDelivery : send < delivery
  deliveryBeforeService : delivery < service
  serviceByRejection : service ≤ n
  tail : List (Port × Packet)
  afterSend : Config Node Port
  afterDelivery : Config Node Port
  afterService : Config Node Port
  sendEvent : r.events.get? send = some (.send (G.reverse input) (.test level (some core)),afterSend)
  receiveEvent : r.events.get? delivery =
    some (.receive (G.reverse input) (.test level (some core)),afterDelivery)
  serviceEvent : r.events.get? service = some (.internal (G.source input) (),afterService)
  head : (r.stateAt service (.inl (G.source input))).inbox = (input,.test level (some core)) :: tail
  senderLevel : (r.stateAt send (.inl (G.target input))).level = level
  senderCore : (r.stateAt send (.inl (G.target input))).core = some core
  receiverReady : level ≤ (r.stateAt service (.inl (G.source input))).level
  receiverCore : (r.stateAt service (.inl (G.source input))).core = some core
  earlierSendsDelivered : ∀ k < send, ∀ packet u,
    r.events.get? k = some (.send (G.reverse input) packet,u) →
      ∃ d, k < d ∧ d < delivery ∧ ∃ v, r.events.get? d = some (.receive (G.reverse input) packet,v)

private theorem serviced_same_core_test_trace (run : r.IsExecution (network G))
    {n j p l f t tail} (before : j ≤ n)
    (event : r.events.get? j = some (.internal (G.source p) (),t))
    (head : (r.stateAt j (.inl (G.source p))).inbox = (p,.test l f) :: tail)
    (ready : l ≤ (wake (G.incident (G.source p)) G.weight
      {r.stateAt j (.inl (G.source p)) with inbox := tail}).level)
    (same : f = (wake (G.incident (G.source p)) G.weight
      {r.stateAt j (.inl (G.source p)) with inbox := tail}).core) :
    Nonempty (SameCoreTestTrace G r n p) := by
  have mem : (p,Packet.test l f) ∈ (r.stateAt j (.inl (G.source p))).inbox :=
    head ▸ List.mem_cons_self ..
  obtain ⟨_,d,prior,u,received⟩ := inbox_packet_has_receive run j mem
  obtain ⟨a,earlier,v,sent,_,prefixDelivered⟩ := receive_has_residence_and_ordered_prefix run received
  cases f with
  | none => exact (inbox_test_has_name run mem rfl).elim
  | some f =>
    have metadata := sent_test_has_current_metadata run sent
    rw [G.source_reverse] at metadata
    let rest := {r.stateAt j (.inl (G.source p)) with inbox := tail}
    have levelEq : (wake (G.incident (G.source p)) G.weight rest).level =
        (r.stateAt j (.inl (G.source p))).level :=
      wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run j
        (G.source p) (sleeping_core_invariant.stateAt run j (G.source p) asleep))
    have coreEq : (wake (G.incident (G.source p)) G.weight rest).core =
        (r.stateAt j (.inl (G.source p))).core := by
      unfold wake
      split
      · split <;> rfl
      · rfl
    exact ⟨⟨a,d,j,l,f,earlier,prior,before,tail,v,u,t,sent,received,event,head,metadata.1,metadata.2,
      ready.trans_eq levelEq,(same.trans coreEq).symm,prefixDelivered⟩⟩

/-- The Test responsible for a new rejection was actually serviced as
a ready same-core Test, by one endpoint or the other. -/
theorem rejection_cause_has_same_core_trace (run : r.IsExecution (network G))
    {n i p msg tail} (event : ∃ t, r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail)
    (cause : RejectionCause (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} msg) :
    Nonempty (SameCoreTestTrace G r n p) ∨ Nonempty (SameCoreTestTrace G r n (G.reverse p)) := by
  have mem : (p,msg) ∈ (r.stateAt n (.inl i)).inbox := head ▸ List.mem_cons_self ..
  obtain ⟨owner,d,receiveBefore,u,received⟩ := inbox_packet_has_receive run n mem
  cases cause with
  | explicit =>
    obtain ⟨a,sendBefore,v,sent,_⟩ := receive_has_wire_residence run received
    obtain ⟨j,prior,t,l,f,rest,service,testHead,ready,same,_⟩ := sent_reject_has_test_service run sent
    exact Or.inr (serviced_same_core_test_trace run (prior.trans (sendBefore.trans receiveBefore)).le
      service testHead ready same)
  | sameCore ready same =>
    obtain ⟨t,service⟩ := event
    subst i
    exact Or.inl (serviced_same_core_test_trace run le_rfl service head ready same)

/-- By the actual same-core Test service, the link endpoints are
connected in the physical Initiate-send history. The ready Test itself
is still buffered at its service prestate. -/
theorem SameCoreTestTrace.endpoints_connected
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {n p}
    (trace : SameCoreTestTrace W.toLinks r n p) :
    InitiatedConnected W.toLinks r trace.service (W.source p) (W.target p) := by
  have pending : Packet.test trace.level (some trace.core) ∈
      pendingOn W.toLinks (r.stateAt trace.service) (W.reverse p) := by
    unfold pendingOn
    rw [W.reverse_reverse,W.target_reverse]
    exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr
      (trace.head ▸ List.mem_cons_self ..)))
  have same : some trace.core = (r.stateAt trace.service (.inl (W.target (W.reverse p)))).core := by
    rw [W.target_reverse]
    exact trace.receiverCore.symm
  have connected := matching_test_endpoints_connected W run distinct pending same
  change InitiatedConnected W.toLinks r trace.service (W.source (W.reverse p))
    (W.target (W.reverse p)) at connected
  rw [W.source_reverse,W.target_reverse] at connected
  exact .symm _ _ connected

/-- When a Rejected mark is first created, the two endpoints are
already connected by earlier physical Initiates. In the explicit Reject
case the path is inherited from its earlier ready Test service. -/
theorem rejection_service_already_connects_endpoints (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p msg tail} (event : ∃ t, r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail)
    (cause : RejectionCause (W.incident i) W.weight {r.stateAt n (.inl i) with inbox := tail} msg) :
    InitiatedConnected W.toLinks r n (W.source p) (W.target p) := by
  rcases rejection_cause_has_same_core_trace run event head cause with ⟨⟨trace⟩⟩ | ⟨⟨trace⟩⟩
  · exact initiated_path_persists trace.serviceByRejection (trace.endpoints_connected W run distinct)
  · have path := trace.endpoints_connected W run distinct
    change InitiatedConnected W.toLinks r trace.service (W.source (W.reverse p)) (W.target (W.reverse p)) at path
    rw [W.source_reverse,W.target_reverse] at path
    exact initiated_path_persists trace.serviceByRejection (.symm _ _ path)


end DistributedAlgorithms.GHS.Protocol


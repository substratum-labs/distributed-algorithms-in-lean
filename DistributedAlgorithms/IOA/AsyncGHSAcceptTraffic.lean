import DistributedAlgorithms.IOA.AsyncGHSTestTraffic
import DistributedAlgorithms.IOA.AsyncGHSSearchingInitiate

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A queued Accept retains its actual generation handler and its continuous outbox window. -/
theorem queued_accept_has_staging_window (run : r.IsExecution (network G))
    {n e} (queued : (e, Packet.accept) ∈ (r.stateAt n (.inl (G.source e))).outbox) :
    let i := G.source e
    ∃ j < n, ∃ u l f tail, r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (e,.test l f) :: tail ∧
      (let woken := wake (G.incident i) G.weight
        {r.stateAt j (.inl i) with inbox := tail}
       l ≤ woken.level ∧ f ≠ woken.core) ∧
      ∀ k, j < k → k ≤ n → (e,Packet.accept) ∈ (r.stateAt k (.inl i)).outbox := by
  let i := G.source e
  obtain ⟨j,before,a,u,event,absent,window⟩ := staged_packet_has_stable_window run n
    queued
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have queued := post ▸ (window (j+1) (Nat.lt_succ_self j) before).1
  have part : Participates (process G i) (r.stateAt j (.inl i)) a (u (.inl i)) :=
    (run.2 j a u event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (absent (part ▸ queued)).elim
  · have move : localStep G i (r.stateAt j (.inl i)) a (u (.inl i)) := part
    rcases local_outbox_origin (cause := fun s p packet =>
      AcceptOrigin (G.incident i) G.weight s e p packet)
      (fun _ => wake_no_accept) (fun _ _ _ => dispatch_accept_origin)
      move queued with previous | ⟨p,packet,tail,rfl,head,origin⟩
    · exact (absent previous).elim
    · obtain ⟨rfl,l,f,rfl,ready,foreign⟩ := origin
      exact ⟨j,before,u,l,f,tail,event,head,⟨ready,foreign⟩,fun k start finish =>
        (window k start finish).1⟩

private theorem sent_accept_has_staging_window (run : r.IsExecution (network G))
    {n e t} (sent : r.events.get? n = some (.send e .accept,t)) :
    let i := G.source e
    ∃ j < n, ∃ u l f tail, r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (e,.test l f) :: tail ∧
      (let woken := wake (G.incident i) G.weight
        {r.stateAt j (.inl i) with inbox := tail}
       l ≤ woken.level ∧ f ≠ woken.core) ∧
      ∀ k, j < k → k ≤ n → (e,Packet.accept) ∈ (r.stateAt k (.inl i)).outbox :=
  queued_accept_has_staging_window run (sent_packet_in_outbox run sent)

/-- An unrejected port's buffered Accept retains a live physical
Test exchange through the observation, even if the port has become
Branch in the meantime. -/
theorem buffered_unrejected_accept_has_live_exchange (run : r.IsExecution (network G))
    {n i p} (mem : (p,Packet.accept) ∈ (r.stateAt n (.inl i)).inbox)
    (unrejected : ∀ k ≤ n, (r.stateAt k (.inl i)).status p ≠ .rejected)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ x : AcceptExchange G r n i p,
      (∀ k, x.acceptDelivery < k → k ≤ n → (p,Packet.accept) ∈ (r.stateAt k (.inl i)).inbox) ∧
      (∀ k, x.testSend ≤ k → k ≤ n → (r.stateAt k (.inl i)).testing = some p) ∧
      ∀ k < x.acceptSend, ∀ packet v, r.events.get? k = some (.send (G.reverse p) packet,v) →
        ∃ d, k < d ∧ d < x.acceptDelivery ∧ ∃ u, r.events.get? d = some (.receive (G.reverse p) packet,u) := by
  obtain ⟨owner,v,vBefore,sv,accepted,inbox⟩ := inbox_packet_has_receive_window run n mem
  obtain ⟨u,uBefore,su,acceptSent,wire,earlierDeliveries⟩ := receive_has_residence_and_ordered_prefix run accepted
  obtain ⟨b,bBefore,sb,l,f,tail,replied,replyHead,⟨ready,foreign⟩,outbox⟩ :=
    sent_accept_has_staging_window run acceptSent
  rw [G.source_reverse] at replied replyHead ready foreign outbox
  have req : (G.reverse p,Packet.test l f) ∈ (r.stateAt b (.inl (G.target p))).inbox :=
    replyHead ▸ List.mem_cons_self ..
  have bToN := bBefore.trans (uBefore.trans vBefore)
  obtain ⟨a,aBefore,d,dBefore,aToD,sa,sd,testSent,testReceived,pendingTest,_⟩ :=
    buffered_test_has_latest_physical_send run req (fun k prior => counts k (prior.trans bToN.le))
  rw [G.reverse_reverse] at testSent testReceived pendingTest
  obtain ⟨x,sendAt,_,replyAt,acceptSendAt,acceptDeliveryAt⟩ :=
    accept_exchange_from_occurrences run owner aToD dBefore bBefore uBefore vBefore
      testSent testReceived replied replyHead ready foreign acceptSent accepted
  refine ⟨x,?_,?_,?_⟩
  · rw [acceptDeliveryAt]
    exact inbox
  · rw [sendAt]
    intro k start finish
    have positive : 0 < probeMessages G (r.stateAt k) p := by
      by_cases beforeReply : k ≤ b
      · have testOn : Packet.test l f ∈ pendingOn G (r.stateAt k) p := by
          rcases start.eq_or_lt with rfl | later
          · exact List.mem_append_right _ (mem_portPayloads.mpr (sent_packet_in_outbox run testSent))
          · rcases pendingTest k later beforeReply with inWire | inInbox
            · exact List.mem_append_left _ (List.mem_append_right _ inWire)
            · exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr inInbox))
        have testPositive : 0 < countOn G (r.stateAt k) p testPacket :=
          List.countP_pos_iff.mpr ⟨_,testOn,rfl⟩
        have notRejected : (r.stateAt k (.inl (G.source p))).status p ≠ .rejected := by
          rw [owner]
          exact unrejected k finish
        unfold probeMessages
        rw [ite_eq_right notRejected]
        omega
      · have acceptOn : Packet.accept ∈ pendingOn G (r.stateAt k) (G.reverse p) := by
          unfold pendingOn
          by_cases beforeSend : k ≤ u
          · rw [G.source_reverse]
            exact List.mem_append_right _ (mem_portPayloads.mpr
              (outbox k (Nat.lt_of_not_ge beforeReply) beforeSend))
          · by_cases beforeDelivery : k ≤ v
            · exact List.mem_append_left _ (List.mem_append_right _ (wire k
                (Nat.lt_of_not_ge beforeSend) beforeDelivery))
            · rw [G.reverse_reverse,G.target_reverse,owner]
              exact List.mem_append_left _ (List.mem_append_left _
                (mem_portPayloads.mpr (inbox k (Nat.lt_of_not_ge beforeDelivery) finish)))
        have acceptPositive : 0 < countOn G (r.stateAt k) (G.reverse p) testReply :=
          List.countP_pos_iff.mpr ⟨_,acceptOn,rfl⟩
        unfold probeMessages
        omega
    rw [counts k finish p,owner] at positive
    by_contra missing
    simp [missing] at positive
  · rw [acceptSendAt,acceptDeliveryAt]
    exact earlierDeliveries

/-- At a buffered Basic-port Accept, the exact exchange holds the requester
slot continuously from its physical Test send to observation. The matched
Accept remains buffered after its delivery. The Accept
send is matched by its receive's FIFO ordinal and carries its earlier-send delivery prefix. -/
theorem buffered_basic_accept_has_live_exchange (run : r.IsExecution (network G))
    {n i p} (mem : (p,Packet.accept) ∈ (r.stateAt n (.inl i)).inbox)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ x : AcceptExchange G r n i p,
      (∀ k, x.acceptDelivery < k → k ≤ n → (p,Packet.accept) ∈ (r.stateAt k (.inl i)).inbox) ∧
      (∀ k, x.testSend ≤ k → k ≤ n → (r.stateAt k (.inl i)).testing = some p) ∧
      ∀ k < x.acceptSend, ∀ packet v, r.events.get? k = some (.send (G.reverse p) packet,v) →
        ∃ d, k < d ∧ d < x.acceptDelivery ∧ ∃ u, r.events.get? d = some (.receive (G.reverse p) packet,u) := by
  apply buffered_unrejected_accept_has_live_exchange run mem _ counts
  intro k before rejected
  exact nonbasic_persists run.2 before (fun equal => by rw [rejected] at equal; cases equal) basic

/-- A Basic-port Accept exchange cannot be interrupted by any searching
Initiate at the requester while both step counts are valid. -/
theorem buffered_basic_accept_excludes_searching_installation (run : r.IsExecution (network G))
    {n i p} (mem : (p,Packet.accept) ∈ (r.stateAt n (.inl i)).inbox)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ x : AcceptExchange G r n i p,
      ∀ k, x.testSend ≤ k → k < n → ∀ u q l f rest,
        r.events.get? k = some (.internal i (),u) →
        (r.stateAt k (.inl i)).inbox ≠ (q,.initiate l f .searching) :: rest := by
  obtain ⟨x,_,live,_⟩ := buffered_basic_accept_has_live_exchange run mem basic counts
  refine ⟨x,?_⟩
  intro k start finish u q l f rest event head
  have post : r.stateAt (k+1) = u := by simp only [Path.stateAt,event]
  have before := counts k finish.le
  have after : ProbeMessageInvariant G u := post ▸ counts (k+1) finish
  exact (searching_initiate_preserves_iff_no_owned_slot G run event head before).1 after
    p x.sourcePort (live k start finish.le)

/-- In the ordinal-matched Basic-port exchange, a change of request tag at
the requester would need an intervening settled Initiate. -/
theorem buffered_basic_accept_tag_change_requires_settled (run : r.IsExecution (network G))
    {n i p} (mem : (p,Packet.accept) ∈ (r.stateAt n (.inl i)).inbox)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ x : AcceptExchange G r n i p,
      ((r.stateAt n (.inl i)).level ≠ x.testLevel ∨ (r.stateAt n (.inl i)).core ≠ x.testCore) →
        ∃ k, x.testSend ≤ k ∧ k < n ∧ ∃ t q l f tail,
          r.events.get? k = some (.internal i (),t) ∧
          (r.stateAt k (.inl i)).inbox = (q,.initiate l f .settled) :: tail ∧
          (r.stateAt k (.inl i)).testing = some p := by
  obtain ⟨x,_,live,_⟩ := buffered_basic_accept_has_live_exchange run mem basic counts
  refine ⟨x,fun changed => ?_⟩
  obtain ⟨k,start,finish,u,q,l,f,mode,tail,event,head⟩ := x.tag_change_requires_installation run changed
  cases mode with
  | searching =>
    have post : r.stateAt (k+1) = u := by simp only [Path.stateAt,event]
    have before := counts k finish.le
    have after : ProbeMessageInvariant G u := post ▸ counts (k+1) finish
    exact ((searching_initiate_preserves_iff_no_owned_slot G run event head before).1 after
      p x.sourcePort (live k start finish.le)).elim
  | settled => exact ⟨k,start,finish,u,q,l,f,tail,event,head,live k start finish.le⟩


end DistributedAlgorithms.GHS.Protocol


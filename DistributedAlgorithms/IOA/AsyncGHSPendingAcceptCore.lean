import DistributedAlgorithms.IOA.AsyncGHSAnnouncementProbeOrder
import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept
import DistributedAlgorithms.IOA.AsyncGHSSearchingCoreBoundary

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- If the early peer Test is deferred while the exact Basic-port Accept
is pending, connectedness at the peer's Test tag requires the requester
to have already announced that core on a different local port. -/
theorem early_test_with_pending_accept_classifies_reciprocal_levels
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n j i p l f ta tail} (before : j < n)
    (acceptEvent : r.events.get? j = some (.internal i (),ta))
    (acceptHead : (r.stateAt j (.inl i)).inbox = (p,.accept) :: tail)
    (basic : (r.stateAt j (.inl i)).status p = .basic)
    (buffered : (p,Packet.test l (some f)) ∈ (r.stateAt n (.inl i)).inbox)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (noDrop : ∀ k < n, ∀ node : Node,
      (r.stateAt k (.inl node)).level ≤ (r.stateAt (k+1) (.inl node)).level) :
    ∃ x : AcceptExchange W.toLinks r j i p,
      ∃ s < n, ∃ ts, r.events.get? s = some (.send (W.reverse p) (.test l (some f)),ts) ∧
      (s < x.acceptSend → ∃ h, x.acceptDelivery < h ∧ h < j ∧
        (p,Packet.accept) ∈ (r.stateAt h (.inl i)).inbox ∧
        (r.stateAt h (.inl i)).level < l ∧
        l ≤ (r.stateAt h (.inl (W.target p))).level ∧
        ∃ v rest, r.events.get? h = some (.internal i (),v) ∧
          (r.stateAt h (.inl i)).inbox = (p,.test l (some f)) :: rest ∧
          (Relation.EqvGen (CompletedInitiateHop W.toLinks r h l f) (W.target p) i →
            l = (r.stateAt h (.inl i)).level + 1 ∧
            ∃ e, W.source e = i ∧ W.weight e = f ∧ e ≠ p ∧
              ∃ b a, b < a ∧ a < h ∧ ∃ u t remote rest',
                r.events.get? b = some (.internal i (),u) ∧
                (r.stateAt b (.inl i)).inbox = (e,.connect remote) :: rest' ∧
                r.events.get? a = some (.send e (.initiate l f .searching),t) ∧
                CoreAnnouncementAt W.toLinks r e b l ∧
                Nonempty (ReciprocalCoreCompletion W.toLinks r e b a h l f remote) ∧
                HasBranch (r.stateAt h) (W.target e) (W.reverse e) ∧
                (x.testLevel < (r.stateAt h (.inl i)).level →
                  x.testSend < b ∧ (r.stateAt b (.inl i)).testing = some p))) := by
  obtain ⟨x,resident,live,s,sBefore,ts,sent,defers⟩ := early_test_has_deferral_before_basic_accept
    run before acceptEvent acceptHead basic buffered counts
  refine ⟨x,s,sBefore,ts,sent,?_⟩
  intro earlier
  obtain ⟨h,afterDelivery,prior,v,rest,service,head,below⟩ := defers earlier
  have sentBefore := earlier.trans (x.timeDelivery.trans afterDelivery)
  have sentLevel := (sent_test_has_current_metadata run sent).1
  change (r.stateAt s (.inl (W.source (W.reverse p)))).level = l at sentLevel
  rw [W.source_reverse] at sentLevel
  have ordered : ∀ a, s ≤ a → a ≤ h → (r.stateAt s (.inl (W.target p))).level ≤
      (r.stateAt a (.inl (W.target p))).level := by
    intro a later
    induction later with
    | refl => exact fun _ => le_rfl
    | @step k _ ih =>
      intro finish
      exact (ih (Nat.le_of_succ_le finish)).trans
        (noDrop k ((Nat.lt_of_succ_le finish).trans (prior.trans before)) (W.target p))
  have reached := sentLevel.symm.trans_le (ordered h sentBefore.le le_rfl)
  refine ⟨h,afterDelivery,prior,resident h afterDelivery prior.le,below,reached,v,rest,service,head,?_⟩
  intro connected
  obtain ⟨nextLevel,e,owner,weight,b,a,stageBefore,sendBefore,u,t,remote,rest',coreService,coreHead,coreSent,announcement,atSend,window,⟨completion⟩⟩ :=
    connected_lower_vertex_has_earlier_core_service W run distinct
      (fun k earlier => noDrop k (earlier.trans (prior.trans before))) below reached connected
  have exactPort : e ≠ p := by
    intro same
    have marked := nonbasic_persists run.2 (sendBefore.trans prior).le
      (sent_initiate_uses_nonbasic_port run coreSent)
    rw [owner,same] at marked
    exact marked basic
  refine ⟨nextLevel,e,owner,weight,exactPort,b,a,stageBefore,sendBefore,u,t,remote,rest',
    coreService,coreHead,coreSent,announcement,⟨completion⟩,?_,?_⟩
  · exact branch_persists run.2
      (completion.connectBeforeStage.trans (stageBefore.trans sendBefore)).le completion.connectBranch
  · intro gap
    have probe := (sent_test_has_current_metadata run x.testSendEvent).1
    rw [x.sourcePort] at probe
    have sendFirst : x.testSend < a := by
      by_contra! order
      have mono : ∀ k, a ≤ k → k ≤ h → (r.stateAt a (.inl i)).level ≤ (r.stateAt k (.inl i)).level := by
        intro k later
        induction later with
        | refl => exact fun _ => le_rfl
        | @step k _ ih =>
          intro stop
          exact (ih (Nat.le_of_succ_le stop)).trans
            (noDrop k ((Nat.lt_of_succ_le stop).trans (prior.trans before)) i)
      have testBeforeH := x.timeTest.trans (x.timeReply.trans (x.timeSend.trans (x.timeDelivery.trans afterDelivery)))
      have later := mono x.testSend order testBeforeH.le
      rw [probe] at later
      omega
    have order := earlier_test_send_precedes_connect_announcement_staging run x.testSendEvent
      x.sourcePort coreService coreHead sendFirst window
    exact ⟨order,live b order.le (stageBefore.trans (sendBefore.trans prior)).le⟩


end DistributedAlgorithms.GHS.Protocol


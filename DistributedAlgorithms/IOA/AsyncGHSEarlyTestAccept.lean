import DistributedAlgorithms.IOA.AsyncGHSSettledAncestry
import DistributedAlgorithms.IOA.AsyncGHSAcceptTraffic
import DistributedAlgorithms.IOA.AsyncGHSInboxBarrier
import DistributedAlgorithms.IOA.AsyncGHSCoreSeedOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A discrete upward crossing of a level threshold is a physical local
installation whose packet advertises the level reached just afterward. -/
theorem level_threshold_crossing_has_initiate (run : r.IsExecution (network G))
    {i : Node} {m n threshold : Nat} (ordered : m ≤ n)
    (below : (r.stateAt m (.inl i)).level < threshold)
    (atLeast : threshold ≤ (r.stateAt n (.inl i)).level) :
    ∃ k, m ≤ k ∧ k < n ∧ (r.stateAt k (.inl i)).level < threshold ∧
      ∃ t p level core mode tail,
        r.events.get? k = some (.internal i (),t) ∧
        (r.stateAt k (.inl i)).inbox = (p,.initiate level core mode) :: tail ∧
        (t (.inl i)).level = level ∧ threshold ≤ level := by
  obtain ⟨k, lo, hi, pre, post⟩ :
      ∃ k, m ≤ k ∧ k < n ∧ (r.stateAt k (.inl i)).level < threshold ∧
        threshold ≤ (r.stateAt (k+1) (.inl i)).level := by
    induction ordered with
    | refl => exact (Nat.not_lt_of_ge atLeast below).elim
    | @step k start ih =>
      by_cases already : threshold ≤ (r.stateAt k (.inl i)).level
      · obtain ⟨q,low,high,pre,post⟩ := ih already
        exact ⟨q,low,high.trans (Nat.lt_succ_self k),pre,post⟩
      · exact ⟨k,start,Nat.lt_succ_self k,Nat.lt_of_not_ge already,atLeast⟩
  have install : ∃ t p level core mode tail,
      r.events.get? k = some (.internal i (),t) ∧
      (r.stateAt k (.inl i)).inbox = (p,.initiate level core mode) :: tail := by
    by_contra! absent
    have equal := (metadata_preserved_without_installation run (i := i)
      (Nat.le_succ k) (by
        intro j lo hi
        have same : j = k := by omega
        subst j
        exact absent)).2.1
    rw [equal] at post
    exact (Nat.not_lt_of_ge post pre)
  obtain ⟨t,p,level,core,mode,tail,event,head⟩ := install
  have effect := service_head_effect run.2 event head
  have newLevel : (t (.inl i)).level = level := by
    rw [effect]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have state : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
  rw [state,newLevel] at post
  exact ⟨k,lo,hi,pre,t,p,level,core,mode,tail,event,head,newLevel,post⟩



private theorem test_receive_drains_wire (run : r.IsExecution (network G))
    {n e l f t} (event : r.events.get? n = some (.receive e (.test l f),t))
    (count : ProbeMessageInvariant G (r.stateAt n)) :
    (wirePackets t e).countP testPacket = 0 := by
  have shape : wirePackets (r.stateAt n) e = Packet.test l f :: wirePackets t e := by
    simpa using (receive_wire G (p := e) (run.2 n _ t event))
  have one := pending_test_count_of_probe_invariant count e
  simp only [countOn,pendingOn,List.countP_append,shape,List.countP_cons,testPacket,ite_true] at one
  omega

private theorem accept_receipt_has_no_prior_inbox_accept (run : r.IsExecution (network G))
    {n p t} (event : r.events.get? n = some (.receive (G.reverse p) .accept,t))
    (count : ProbeMessageInvariant G (r.stateAt n)) :
    (p,Packet.accept) ∉ (r.stateAt n (.inl (G.source p))).inbox := by
  intro already
  have shape : wirePackets (r.stateAt n) (G.reverse p) =
      Packet.accept :: wirePackets t (G.reverse p) := by
    simpa using (receive_wire G (p := G.reverse p) (run.2 n _ t event))
  have onPort : Packet.accept ∈ portPayloads (G.reverse (G.reverse p))
      (r.stateAt n (.inl (G.target (G.reverse p)))).inbox := by
    rw [G.reverse_reverse,G.target_reverse]
    exact mem_portPayloads.mpr already
  have positive : 0 < (portPayloads (G.reverse (G.reverse p))
      (r.stateAt n (.inl (G.target (G.reverse p)))).inbox).countP testReply :=
    List.countP_pos_iff.mpr ⟨_,onPort,rfl⟩
  have one := count p
  unfold probeMessages at one
  simp only [countOn,pendingOn,List.countP_append,shape,List.countP_cons,testReply,ite_true] at one
  by_cases live : (r.stateAt n (.inl (G.source p))).testing = some p <;>
    simp only [live,ite_true,ite_false] at one <;> omega

omit [DecidableEq Node] in
private theorem ready_test_removes_head (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l : Nat) (f : Option Nat) (ready : l ≤ (wake ports w s).level) :
    (receiveTest ports w s p l f).inbox = s.inbox := by
  unfold receiveTest
  dsimp only
  rw [ite_eq_right (Nat.not_lt_of_ge ready)]
  split
  · exact wake_inbox _ _ _
  · split
    · rw [probe_inbox]
      unfold rejectBasic
      split <;> exact wake_inbox _ _ _
    · unfold emit rejectBasic
      split <;> exact wake_inbox _ _ _

private theorem test_service_with_continuous_residence_defers
    (run : r.IsExecution (network G)) {k i p l f t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.test l f) :: tail)
    (remains : (p,Packet.test l f) ∈ (t (.inl i)).inbox)
    (count : ProbeMessageInvariant G (r.stateAt k)) :
    (r.stateAt k (.inl i)).level < l := by
  obtain ⟨owner,_,_,_,_⟩ := inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)
  let rest : State Port := {r.stateAt k (.inl i) with inbox := tail}
  have awakeLevel : (wake (G.incident i) G.weight rest).level = (r.stateAt k (.inl i)).level :=
    wake_keeps_level_of_sleep_zero (s := rest) (fun asleep => coreless_level_invariant.stateAt run k i
      (sleeping_core_invariant.stateAt run k i asleep))
  by_contra! notEarly
  have ready : l ≤ (wake (G.incident i) G.weight rest).level := by rwa [awakeLevel]
  rw [service_head_effect run.2 event head] at remains
  change (p,Packet.test l f) ∈ (receiveTest (G.incident i) G.weight rest p l f).inbox at remains
  rw [ready_test_removes_head _ _ _ _ _ _ ready] at remains
  have positive : 0 < (portPayloads p tail).countP testPacket :=
    List.countP_pos_iff.mpr ⟨_,mem_portPayloads.mpr remains,rfl⟩
  have one := pending_test_count_of_probe_invariant count (G.reverse p)
  unfold countOn pendingOn at one
  have payloadShape : portPayloads p ((p,Packet.test l f) :: tail) =
      Packet.test l f :: portPayloads p tail := by simp [portPayloads]
  rw [G.reverse_reverse,G.target_reverse,owner,head,payloadShape] at one
  simp only [List.countP_append,List.countP_cons,testPacket,ite_true] at one
  omega

/-- If the matched Test was sent before the exact Basic-port Accept, the
receiver defers that Test after delivery and before servicing the Accept. -/
theorem early_test_has_deferral_before_basic_accept (run : r.IsExecution (network G))
    {n j i p l f ta tail} (before : j < n)
    (acceptEvent : r.events.get? j = some (.internal i (),ta))
    (acceptHead : (r.stateAt j (.inl i)).inbox = (p,.accept) :: tail)
    (basic : (r.stateAt j (.inl i)).status p = .basic)
    (buffered : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ x : AcceptExchange G r j i p,
      (∀ k, x.acceptDelivery < k → k ≤ j → (p,Packet.accept) ∈ (r.stateAt k (.inl i)).inbox) ∧
      (∀ k, x.testSend ≤ k → k ≤ j → (r.stateAt k (.inl i)).testing = some p) ∧
      ∃ s < n, ∃ ts, r.events.get? s = some (.send (G.reverse p) (.test l f),ts) ∧
        (s < x.acceptSend → ∃ k, x.acceptDelivery < k ∧ k < j ∧ ∃ u rest,
          r.events.get? k = some (.internal i (),u) ∧
          (r.stateAt k (.inl i)).inbox = (p,.test l f) :: rest ∧
          (r.stateAt k (.inl i)).level < l) := by
  obtain ⟨x,acceptResidence,live,earlierDeliveries⟩ := buffered_basic_accept_has_live_exchange run
    (acceptHead ▸ List.mem_cons_self ..) basic (fun k earlier => counts k (earlier.trans before.le))
  obtain ⟨s,sBefore,d,dBefore,sToD,ts,td,sent,_,wire,inbox,_⟩ :=
    buffered_test_has_exact_residence run buffered counts
  refine ⟨x,acceptResidence,live,s,sBefore,ts,sent,?_⟩
  intro sentFirst
  obtain ⟨h,afterSend,hBefore,u,received⟩ := earlierDeliveries s sentFirst _ _ sent
  have dLeH : d ≤ h := by
    by_contra! earlier
    have cleared := test_receive_drains_wire run received
      (counts h (hBefore.le.trans (x.timeBuffered.le.trans before.le)))
    have post : r.stateAt (h+1) = u := by simp only [Path.stateAt,received]
    have remains := wire (h+1) (afterSend.trans (Nat.lt_succ_self h)) earlier
    rw [post] at remains
    exact (List.countP_eq_zero.mp cleared _ remains) rfl
  have dBeforeAccept := dLeH.trans_lt hBefore
  have earlierIn := inbox x.acceptDelivery dBeforeAccept (x.timeBuffered.le.trans before.le)
  have absent := accept_receipt_has_no_prior_inbox_accept run x.acceptDeliveryEvent
    (counts x.acceptDelivery (x.timeBuffered.le.trans before.le))
  have localNode : G.target (G.reverse p) = i := (G.target_reverse p).trans x.sourcePort
  rw [x.sourcePort] at absent
  have receiverBefore : (p,Packet.test l f) ∈
      (r.stateAt x.acceptDelivery (.inl (G.target (G.reverse p)))).inbox := by
    rw [localNode]
    exact earlierIn
  obtain ⟨k,afterDelivery,prior,t,rest,service,head⟩ :=
    earlier_inbox_entry_serviced_before_new_delivery run x.acceptDeliveryEvent x.timeBuffered
      receiverBefore (by rw [G.reverse_reverse,localNode]; exact absent)
      (by simp) (by simpa only [localNode] using acceptEvent)
      (by rw [G.reverse_reverse,localNode]; exact acceptHead)
  rw [localNode] at service head
  have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,service]
  have still := inbox (k+1) (dBeforeAccept.trans (afterDelivery.trans (Nat.lt_succ_self k)))
    (show k+1 ≤ n from prior.trans before)
  rw [post] at still
  exact ⟨k,afterDelivery,prior,t,rest,service,head,
    test_service_with_continuous_residence_defers run service head still (counts k (prior.trans before).le)⟩


/-- In the early-send case, the original request level is strictly below
the level at Accept. A settled Initiate at the requester must occur between
the witnessed deferral and the improving Accept and cross the peer Test level. -/
theorem early_same_core_test_requires_settled_threshold_crossing (run : r.IsExecution (network G))
    {n i p l f t tail} (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (cause : RejectedBestCause (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p (.test l f))
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k))
    (noDrop : ∀ k < n, ∀ node : Node,
      (r.stateAt k (.inl node)).level ≤ (r.stateAt (k+1) (.inl node)).level) :
    ∃ j < n, ∃ x : AcceptExchange G r j i p,
      ∃ s < n, ∃ ts, r.events.get? s = some (.send (G.reverse p) (.test l f),ts) ∧
      (s < x.acceptSend → x.testLevel < (r.stateAt j (.inl i)).level ∧
        ∃ h k, x.acceptDelivery < h ∧ h < k ∧ k < j ∧
          (r.stateAt k (.inl i)).level < l ∧
          ∃ u q level core rest, r.events.get? k = some (.internal i (),u) ∧
            (r.stateAt k (.inl i)).inbox = (q,.initiate level core .settled) :: rest ∧
            (u (.inl i)).level = level ∧ l ≤ level ∧
            Nonempty (SettledThresholdOrigin G r i k q l level core)) := by
  obtain ⟨_,j,before,_,_,ta,rest,accepted,acceptHead,_,_,window,_,_,_,_⟩ :=
    same_core_test_of_basic_best_has_accept run event head cause
  have buffered : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox := head ▸ List.mem_cons_self ..
  have nowBasic := (window n before le_rfl).2.1
  have basic : (r.stateAt j (.inl i)).status p = .basic := by
    by_contra nonbasic
    exact nonbasic_persists run.2 before.le nonbasic nowBasic
  obtain ⟨x,_,live,s,sBefore,ts,sent,deferred⟩ := early_test_has_deferral_before_basic_accept
    run before accepted acceptHead basic buffered counts
  refine ⟨j,before,x,s,sBefore,ts,sent,?_⟩
  intro firstSend
  obtain ⟨h,afterDelivery,hBefore,v,deferredTail,service,deferredHead,early⟩ := deferred firstSend
  have ready : l ≤ (r.stateAt n (.inl i)).level := by
    have woken : (wake (G.incident i) G.weight
        {r.stateAt n (.inl i) with inbox := tail}).level = (r.stateAt n (.inl i)).level :=
      wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run n i
        (sleeping_core_invariant.stateAt run n i asleep))
    cases cause with
    | test _ _ _ afterWake _ => exact afterWake.trans_eq woken
  have atAccept : l ≤ (r.stateAt j (.inl i)).level :=
    ready.trans_eq (window n before le_rfl).2.2.2.1
  have orderedLevels {a b : Nat} (ordered : a ≤ b) : b ≤ n →
      (r.stateAt a (.inl i)).level ≤ (r.stateAt b (.inl i)).level := by
    induction ordered with
    | refl => exact fun _ => le_rfl
    | @step k _ ih =>
      intro limit
      exact (ih (Nat.le_of_succ_le limit)).trans (noDrop k (Nat.lt_of_succ_le limit) i)
  have sendBeforeH := x.timeTest.trans (x.timeReply.trans (x.timeSend.trans
    (x.timeDelivery.trans afterDelivery)))
  have probe := (sent_test_has_current_metadata run x.testSendEvent).1
  rw [x.sourcePort] at probe
  have requesterRise := (early.trans_le atAccept)
  refine ⟨probe.symm.trans_lt ((orderedLevels sendBeforeH.le (hBefore.trans before).le).trans_lt
    requesterRise),?_⟩
  obtain ⟨k,afterDeferral,kBefore,kBelow,u,q,level,core,mode,installTail,install,
    installHead,installed,crossed⟩ :=
    level_threshold_crossing_has_initiate run hBefore.le early atAccept
  have strict : h < k := by
    rcases afterDeferral.eq_or_lt with same | later
    · subst k
      have impossible := congrArg Prod.snd (List.cons.inj (deferredHead.symm.trans installHead)).1
      cases impossible
    · exact later
  cases mode with
  | searching =>
    have atPost : r.stateAt (k+1) = u := by simp only [Path.stateAt,install]
    have preCount := counts k (kBefore.trans before).le
    have postCount : ProbeMessageInvariant G u := atPost ▸ counts (k+1) (kBefore.trans before)
    exact ((searching_initiate_preserves_iff_no_owned_slot G run install installHead preCount).1
      postCount p x.sourcePort (live k (sendBeforeH.trans strict).le kBefore.le)).elim
  | settled =>
    have origin := settled_threshold_installation_has_origin run install installHead kBelow crossed
      (fun a earlier => noDrop a (earlier.trans (kBefore.trans before)) i)
    exact ⟨h,k,afterDelivery,strict,kBefore,kBelow,u,q,level,core,installTail,install,
      installHead,installed,crossed,origin⟩


end DistributedAlgorithms.GHS.Protocol


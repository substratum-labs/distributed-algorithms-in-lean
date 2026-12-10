import DistributedAlgorithms.IOA.AsyncGHSStableProbes
import DistributedAlgorithms.IOA.AsyncGHSReadyTestIdentity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem sent_test_reply_staging_window (run : r.IsExecution (network G))
    {n e t} {reply : TestReply} (sent : r.events.get? n = some (.send e reply.packet,t)) :
    ∃ j < n, ∃ u l f tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e,.test l f) :: tail ∧
      (l ≤ (wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail}).level) ∧
      ∀ k, j < k → k ≤ n → (e,reply.packet) ∈ (r.stateAt k (.inl (G.source e))).outbox := by
  obtain ⟨j,prior,a,u,event,fresh,window⟩ :=
    staged_packet_has_stable_window run n (sent_packet_in_outbox run sent)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) prior).1
  have part : Participates (process G (G.source e)) (r.stateAt j (.inl (G.source e))) a
      (u (.inl (G.source e))) := (run.2 j a u event).2 (.inl (G.source e))
  unfold Participates at part
  split at part
  · exact (fresh (part ▸ staged)).elim
  · rcases local_outbox_origin
      (cause := fun s p m => ReplyOrigin reply (G.incident (G.source e)) G.weight s e p m)
      (fun _ => wake_no_reply) (fun _ _ _ => dispatch_reply_origin) part staged with
        old | ⟨p,packet,tail,rfl,head,origin⟩
    · exact (fresh old).elim
    · have shape : p = e ∧ ∃ l f, packet = .test l f ∧
          l ≤ (wake (G.incident (G.source e)) G.weight
            {r.stateAt j (.inl (G.source e)) with inbox := tail}).level := by
        cases reply
        · obtain ⟨same,l,f,label,ready,_⟩ := origin
          exact ⟨same,l,f,label,ready⟩
        · obtain ⟨same,l,f,label,ready,_,_⟩ := origin
          exact ⟨same,l,f,label,ready⟩
      obtain ⟨rfl,l,f,rfl,ready⟩ := shape
      exact ⟨j,prior,u,l,f,tail,event,head,ready,fun k after before => (window k after before).1⟩

private theorem reject_service_pops_head (run : r.IsExecution (network G))
    {j i p t tail} (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.reject) :: tail) :
    (t (.inl i)).inbox = tail := by
  rw [service_head_effect run.2 event head]
  change (probe (G.incident i) G.weight
    (rejectBasic {r.stateAt j (.inl i) with inbox := tail} p)).inbox = tail
  rw [probe_inbox]
  unfold rejectBasic
  split <;> rfl

private theorem reject_service_nonbasic (run : r.IsExecution (network G))
    {j i p t tail} (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.reject) :: tail) :
    (t (.inl i)).status p ≠ .basic := by
  obtain ⟨retry⟩ := reject_update G run.2 event head
  rw [retry.status]
  exact reject_basic_is_nonbasic _ _

private structure RejectService (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) where
  wire : Port
  deliveredAt : Nat
  deliveryState : Config Node Port
  serviceState : Config Node Port
  labels : List (Nat × (Port × Packet))
  received : r.events.get? deliveredAt = some (.receive wire .reject,deliveryState)
  handled : r.events.get? j = some (.internal (G.target wire) (),serviceState)
  head : inboxOccurrences G r (G.target wire) j =
    (deliveredAt,G.reverse wire,.reject) :: labels

private theorem reject_service_has_delivery (run : r.IsExecution (network G))
    {j i p t tail} (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.reject) :: tail) :
    ∃ hit : RejectService G r j, hit.wire = G.reverse p ∧ G.target hit.wire = i := by
  obtain ⟨d,_,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery G (labeled ▸ List.mem_cons_self ..)
  have atTarget : r.events.get? j = some (.internal (G.target (G.reverse p)) (),t) :=
    owner.symm ▸ event
  have proper : inboxOccurrences G r (G.target (G.reverse p)) j =
      (d,p,.reject) :: labels := owner.symm ▸ labeled
  exact ⟨⟨G.reverse p,d,v,t,labels,received,atTarget,by simpa only [G.reverse_reverse] using proper⟩,rfl,owner⟩

private theorem RejectService.same_delivery_same_service (run : r.IsExecution (network G))
    {j k} (first : RejectService G r j) (second : RejectService G r k)
    (equal : first.deliveredAt = second.deliveredAt) : j = k := by
  have sameWire := (PointToPoint.Action.receive.inj (Prod.mk.inj
    (Option.some.inj (first.received.symm.trans (equal ▸ second.received)))).1).1
  have gone {j k} (service : RejectService G r j) (later : j < k) :
      service.deliveredAt ∉ inboxDeliveryLabels G r (G.target service.wire) k := by
    have erased := inbox_occurrences_erase G run (G.target service.wire) j
    rw [service.head,List.map_cons] at erased
    exact consumed_head_label_cannot_recur service.handled service.head
      (reject_service_pops_head run service.handled erased.symm) later
  rcases lt_trichotomy j k with earlier | same | later
  · have listed : second.deliveredAt ∈ inboxDeliveryLabels G r (G.target second.wire) k := by
      simp [inboxDeliveryLabels,second.head]
    have atWire : second.deliveredAt ∈ inboxDeliveryLabels G r (G.target first.wire) k := by
      rwa [sameWire]
    exact (gone first earlier (equal.symm ▸ atWire)).elim
  · exact same
  · have listed : first.deliveredAt ∈ inboxDeliveryLabels G r (G.target first.wire) j := by
      simp [inboxDeliveryLabels,first.head]
    have atWire : first.deliveredAt ∈ inboxDeliveryLabels G r (G.target second.wire) j := by
      rwa [←sameWire]
    exact (gone second later (equal ▸ atWire)).elim

section Fair

variable [Countable Node] [Countable Port] [Finite Node] [Finite Port]

/-- Bounded actual Initiate installations and stable statuses force
finite physical Test traffic in a live weakly fair execution. -/
theorem stable_test_send_indices_bounded (fair : r.IsFairExecution (tasks G)) {b : Nat}
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (stable : ∀ h, b ≤ h → ∀ i p, (r.stateAt h (.inl i)).status p = (r.stateAt b (.inl i)).status p)
    (installFree : ∀ i h, b ≤ h → NoInstallation r i b h) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ e l f t,
      r.events.get? n ≠ some (.send e (.test l f),t) := by
  classical
  let tracked (p : Port) (m : Packet) :=
    m = .reject ∧ (r.stateAt b (.inl (G.target p))).status (G.reverse p) ≠ .basic
  obtain ⟨readyEnd,readyBefore⟩ := ready_tests_from_old_sends_have_bounded_service fair.1 b
  have earlyStages {n p t} (mark : tracked p .reject)
      (sent : r.events.get? n = some (.send p .reject,t)) :
      ∃ j < readyEnd, ∀ k, j < k → k ≤ n →
        (p,Packet.reject) ∈ (r.stateAt k (.inl (G.source p))).outbox := by
    obtain ⟨j,_,u,l,f,tail,service,head,ready,window⟩ := sent_test_reply_staging_window fair.1 (reply := .reject) sent
    obtain ⟨origin,wire⟩ := ready_test_has_physical_origin fair.1 service head ready
    have actual := origin.sent
    rw [wire] at actual
    have old : origin.sentAt < b := by
      by_contra! later
      have basic := sent_test_uses_basic fair.1 actual
      have atTarget : (r.stateAt origin.sentAt (.inl (G.target p))).status (G.reverse p) = .basic :=
        G.source_reverse p ▸ basic
      exact mark.2 ((stable _ later _ _).symm.trans atTarget)
    exact ⟨j,readyBefore j origin old,window⟩
  have flushEvery (i : Node) : ∃ h, readyEnd ≤ h ∧ (r.stateAt h (.inl i)).outbox = [] := by
    obtain ⟨h,drained⟩ := fair_live_outbox_flush fair (first := readyEnd) (i := i) (fun n _ => live n i)
    exact ⟨h,drained.empty_at_end⟩
  let emptyAt (i : Node) := (flushEvery i).choose
  obtain ⟨sendEnd,sendUpper⟩ := (Set.finite_range emptyAt).bddAbove
  have sendBound : ∀ n p m t, tracked p m → r.events.get? n = some (.send p m,t) → n < sendEnd := by
    intro n p m t mark sent
    have mode : m = .reject := mark.1
    subst m
    by_contra! later
    obtain ⟨j,earlier,window⟩ := earlyStages mark sent
    obtain ⟨after,clear⟩ := (flushEvery (G.source p)).choose_spec
    have atEmpty := window (emptyAt (G.source p)) (earlier.trans_le after)
      ((sendUpper ⟨G.source p,rfl⟩).trans later)
    change (r.stateAt (emptyAt (G.source p)) (.inl (G.source p))).outbox = [] at clear
    simp [clear] at atEmpty
  obtain ⟨receiveEnd,receiveBefore⟩ := bounded_packet_receives fair.1 tracked sendBound
  let services := {j : Nat | ∃ hit : RejectService G r j, tracked hit.wire .reject}
  let witness (j : services) := j.property.choose
  let key (j : services) : Fin receiveEnd :=
    ⟨(witness j).deliveredAt,receiveBefore _ _ _ _ j.property.choose_spec (witness j).received⟩
  have injection : Function.Injective key := by
    intro j k same
    exact Subtype.ext ((witness j).same_delivery_same_service fair.1 (witness k) (congrArg Fin.val same))
  let finite : Finite services := Finite.of_injective key injection
  obtain ⟨last,upper⟩ := (Set.toFinite services).bddAbove
  obtain ⟨cutoff,lateSend⟩ := late_test_send_requires_old_test_via_reject_after fair (last+1) live stable installFree
  refine ⟨cutoff,?_⟩
  intro n later e l f t sent
  obtain ⟨j,after,afterLast,_,u,p,tail,event,head,_⟩ := lateSend n later e l f t sent
  obtain ⟨hit,wire,owner⟩ := reject_service_has_delivery fair.1 event head
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have marked := reject_service_nonbasic fair.1 event head
  rw [←post,stable _ (after.trans (Nat.le_succ j))] at marked
  have trackedHit : tracked hit.wire .reject := by
    refine ⟨rfl,?_⟩
    have pr : G.reverse hit.wire = p := by rw [wire,G.reverse_reverse]
    rw [pr]
    exact owner.symm ▸ marked
  exact (Nat.not_lt_of_ge (upper ⟨hit,trackedHit⟩)) afterLast

omit [Finite Port] in
/-- The finite Test bound applies to both physical Test replies
as well, including old replies delayed in a local outbox. -/
theorem bounded_tests_give_bounded_replies (fair : r.IsFairExecution (tasks G))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    {b : Nat} (testBefore : ∀ n p l f t, r.events.get? n = some (.send p (.test l f),t) → n < b) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ e (reply : TestReply) t,
      r.events.get? n ≠ some (.send e reply.packet,t) := by
  classical
  obtain ⟨readyEnd,readyBefore⟩ := ready_tests_from_old_sends_have_bounded_service fair.1 b
  have flushEvery (i : Node) : ∃ h, readyEnd ≤ h ∧ (r.stateAt h (.inl i)).outbox = [] := by
    obtain ⟨h,drained⟩ := fair_live_outbox_flush fair (first := readyEnd) (i := i) (fun n _ => live n i)
    exact ⟨h,drained.empty_at_end⟩
  let boundary (i : Node) := (flushEvery i).choose
  obtain ⟨cutoff,upper⟩ := (Set.finite_range boundary).bddAbove
  refine ⟨cutoff,?_⟩
  intro n later e reply t sent
  obtain ⟨j,_,u,l,f,tail,service,head,ready,window⟩ := sent_test_reply_staging_window fair.1 sent
  obtain ⟨test,_⟩ := ready_test_has_physical_origin fair.1 service head ready
  have earlier := readyBefore j test (testBefore _ _ _ _ _ test.sent)
  obtain ⟨after,clear⟩ := (flushEvery (G.source e)).choose_spec
  have pending := window (boundary (G.source e)) (earlier.trans_le after)
    ((upper ⟨G.source e,rfl⟩).trans later)
  change (r.stateAt (boundary (G.source e)) (.inl (G.source e))).outbox = [] at clear
  simp [clear] at pending

/-- A Branch forest in a live weakly fair execution implies that all
physical Test, Accept and Reject sends occur in a finite prefix. -/
theorem branch_forest_probe_traffic_bounded (W : WeightedLinks Node Port)
    (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ cutoff,
      (∀ n ≥ cutoff, ∀ e l f t, r.events.get? n ≠ some (.send e (.test l f),t)) ∧
      (∀ n ≥ cutoff, ∀ e (reply : TestReply) t, r.events.get? n ≠ some (.send e reply.packet,t)) := by
  obtain ⟨stableFrom,_,_,installFree,metadata⟩ := stable_control_suffix_of_branch_forest W fair live onePort forest
  obtain ⟨testBound,noTest⟩ := stable_test_send_indices_bounded fair live
    (fun n later i p => (metadata n later i).2.2.2 p) installFree
  have testBefore : ∀ n p l f t, r.events.get? n = some (.send p (.test l f),t) → n < testBound :=
    fun n p l f t sent => Nat.lt_of_not_ge (fun later => noTest n later p l f t sent)
  obtain ⟨replyBound,noReply⟩ := bounded_tests_give_bounded_replies fair live testBefore
  exact ⟨max testBound replyBound,fun n later => noTest n ((le_max_left ..).trans later),
    fun n later => noReply n ((le_max_right ..).trans later)⟩



end Fair

end DistributedAlgorithms.GHS.Protocol


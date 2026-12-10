import DistributedAlgorithms.IOA.AsyncGHSSuccessorParentChronology
import DistributedAlgorithms.IOA.AsyncGHSPeerReportOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- If the ordinary reverse Initiate was installed before the outgoing
successor announcement, the very Connect later handled by the
announcement was previously deferred between that Initiate's delivery
and installation. -/
theorem ordinary_peer_reply_before_successor_requires_deferral
    (run : r.IsExecution (network G)) {a p l b oldLevel f mode v d j receivedState labels}
    (announcement : CoreAnnouncementAt G r p a l)
    (reply : r.events.get? b = some (.send (G.reverse p) (.initiate oldLevel f mode),v))
    (ordinary : oldLevel = (r.stateAt b (.inl (G.source (G.reverse p)))).level)
    (received : r.events.get? d = some (.receive (G.reverse p) (.initiate oldLevel f mode),receivedState))
    (ordinal : WireOccurrenceMatch r (G.reverse p) b d)
    (labeled : inboxDeliveryLabels G r (G.source p) j = d :: labels)
    (dj : d < j) (ja : j < a) :
    ∃ h, d < h ∧ h < j ∧ ∃ t tag tail,
      r.events.get? h = some (.internal (G.source p) (),t) ∧
      (r.stateAt h (.inl (G.source p))).inbox = (p,.connect tag) :: tail ∧
      ¬ CompletedConnect (G.incident (G.source p)) G.weight
        {r.stateAt h (.inl (G.source p)) with inbox := tail} p tag := by
  obtain ⟨tag,tail,u,service,head,marked,_,_⟩ := announcement
  obtain ⟨c,_,_,w,_,arrived⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨b',_,v',incoming,rank⟩ := receive_has_wire_occurrence run arrived
  have sendBefore := ordinary_initiate_requires_earlier_connect run reply ordinary incoming
  have cd := wire_occurrence_receive_lt_of_send_lt sendBefore incoming rank ordinal
  have pending : (p,Packet.connect tag) ∈ (r.stateAt d (.inl (G.source p))).inbox := by
    rcases received_connect_pending_or_completed run arrived cd with pending |
      ⟨h,_,earlier,t,rest,event,old,done⟩
    · rw [G.target_reverse,G.reverse_reverse] at pending
      exact pending
    · rw [G.target_reverse] at event old done
      rw [G.reverse_reverse] at old done
      have conflict := completed_connect_index_unique run event old done service head (Or.inr marked)
      exact ((earlier.trans (dj.trans ja)).ne conflict).elim
  have labeledPending : c ∈ inboxDeliveryLabels G r (G.source p) d := by
    rw [← inbox_occurrences_erase G run (G.source p) d] at pending
    obtain ⟨⟨c',port,msg⟩,member,pair⟩ := List.mem_map.mp pending
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    obtain ⟨_,_,delivery,_⟩ := inbox_occurrence_label_is_delivery G member
    have same := connect_receive_index_unique run delivery arrived
    rw [← same]
    exact List.mem_map_of_mem member
  obtain ⟨h,after,before,t,_,event,front⟩ := pending_label_serviced_after_delivery G
    labeledPending received (G.target_reverse p) dj labeled
  obtain ⟨rest,old⟩ := label_head_is_delivered_pair run arrived front
  rw [G.reverse_reverse] at old
  exact ⟨h,after,before,t,tag,rest,event,old,fun complete =>
    ((before.trans ja).ne (completed_connect_index_unique run event old complete service head (Or.inr marked)))⟩

/-- An ordinary reverse reply to a physical Connect cannot be
installed before the local successor announcement on that link. -/
theorem ordinary_peer_reply_cannot_install_before_successor
    (run : r.IsExecution (network G)) {a p l b oldLevel f mode v d j receivedState labels c tag w}
    (announcement : CoreAnnouncementAt G r p a l)
    (reply : r.events.get? b = some (.send (G.reverse p) (.initiate oldLevel f mode),v))
    (ordinary : oldLevel = (r.stateAt b (.inl (G.source (G.reverse p)))).level)
    (outgoing : r.events.get? c = some (.send p (.connect tag),w))
    (cb : c < b)
    (received : r.events.get? d = some (.receive (G.reverse p) (.initiate oldLevel f mode),receivedState))
    (ordinal : WireOccurrenceMatch r (G.reverse p) b d)
    (labeled : inboxDeliveryLabels G r (G.source p) j = d :: labels)
    (bd : b < d) (dj : d < j) : ¬ j < a := by
  intro ja
  obtain ⟨h,dh,_,t,remote,tail,service,head,deferred⟩ :=
    ordinary_peer_reply_before_successor_requires_deferral run announcement reply ordinary received ordinal
      labeled dj ja
  have branch := branch_persists run.2 (cb.trans (bd.trans dh)).le (sent_connect_has_branch run outgoing)
  have woken := wake_keeps (G.incident (G.source p)) G.weight
    {r.stateAt h (.inl (G.source p)) with inbox := tail} p branch
  exact deferred (Or.inr (fun basic => by rw [basic] at woken; cases woken))

/-- The actual reverse Initiate from a successor exchange installs
after the outgoing successor send, unless some physical level dropped
strictly before the local announcement that staged that send. -/
theorem ReportDebitOccurrence.successor_peer_installation_after_send_or_level_drop
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i n} (debit : ReportDebitOccurrence W.toLinks r i n) (epoch : DebitRequestEpoch debit)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (successor : epoch.level = (r.stateAt epoch.requestSend (.inl (W.source debit.port))).level + 1) :
    ∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
      ∃ b < epoch.installation, ∃ l f mode v,
        r.events.get? b = some (.send (W.reverse debit.port) (.initiate l f mode),v) ∧
      ∃ d j k q t u tail rest nextLevel nextCore nextMode received labels,
        b < d ∧ d < debit.deliveredAt ∧ d < j ∧ j < k ∧ k < n ∧ q ≠ debit.port ∧
        r.events.get? d = some (.receive (W.reverse debit.port) (.initiate l f mode),received) ∧
        WireOccurrenceMatch r (W.reverse debit.port) b d ∧ inboxDeliveryLabels W.toLinks r i j = d :: labels ∧
        r.events.get? j = some (.internal i (),t) ∧
        (r.stateAt j (.inl i)).inbox = (debit.port,.initiate l f mode) :: tail ∧
        r.events.get? k = some (.internal i (),u) ∧
        (r.stateAt k (.inl i)).inbox = (q,.initiate nextLevel nextCore nextMode) :: rest ∧
        (r.stateAt n (.inl i)).parent = some q ∧
        (epoch.requestSend < j ∨
          ∃ h < a, ∃ actor, (r.stateAt (h+1) (.inl actor)).level < (r.stateAt h (.inl actor)).level) := by
  obtain ⟨a,au,announcement,stable,b,bc,l,f,mode,v,reply,c,cb,tag,w,outgoing⟩ :=
    debit.successor_has_peer_exchange_before_installation W run distinct onePort epoch forest good successor
  obtain ⟨d,j,k,q,t,u,tail,rest,nextLevel,nextCore,nextMode,received,labels,bd,dd,dj,jk,kn,
    different,receive,ordinal,labeled,service,head,nextService,nextHead,parent⟩ :=
    debit.earlier_peer_initiate_has_matched_installation_and_later_parent run reply (bc.trans epoch.beforeReport)
  have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
  refine ⟨a,au,announcement,b,bc,l,f,mode,v,reply,d,j,k,q,t,u,tail,rest,nextLevel,nextCore,nextMode,
    received,labels,bd,dd,dj,jk,kn,different,receive,ordinal,labeled,service,head,nextService,nextHead,parent,?_⟩
  rcases lt_trichotomy epoch.requestSend j with after | equal | early
  · exact Or.inl after
  · have conflict := congrArg Prod.fst (Option.some.inj (epoch.sendEvent.symm.trans (equal.symm ▸ service)))
    cases conflict
  · have beforeA : j < a := by
      by_contra! lower
      have event := Eq.mpr (congrArg (fun actor => r.events.get? j = some (.internal actor (),t)) owner) service
      have front := Eq.mpr (congrArg (fun actor =>
        (r.stateAt j (.inl actor)).inbox = (debit.port,.initiate l f mode) :: tail) owner) head
      exact stable j lower early t debit.port l f mode tail event front
    refine Or.inr ?_
    have form := sent_initiate_has_sender_level_or_successor run reply
    rcases form with ordinary | reverseSuccessor
    · rw [← owner] at labeled
      exact (ordinary_peer_reply_cannot_install_before_successor run announcement reply
        ordinary outgoing cb receive ordinal labeled bd dj beforeA).elim
    · obtain ⟨s,sb,reverse⟩ := successor_initiate_send_has_actual_announcement run reply reverseSuccessor
      have sa := sb.trans (bd.trans (dj.trans beforeA))
      by_contra! noDrop
      have requestBefore := epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
        (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))
      have limit : a+1 ≤ n := au.trans requestBefore
      have beforeForest := forest.anti (branch_graph_mono W run.2 limit)
      have beforeGood : InitiatesUseCompletedLinks W r (a+1) := fun h past => good h (past.trans_le limit)
      have equalLevel : l = epoch.level := by
        by_contra unequal
        obtain ⟨h,prior,actor,drop⟩ :=
          unequal_reciprocal_announcements_require_level_drop W run distinct onePort announcement reverse
            (Nat.lt_succ_self a) (sa.trans (Nat.lt_succ_self a)) (fun same => unequal same.symm) beforeForest beforeGood
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ prior) with earlier | same
        · exact (Nat.not_lt_of_ge (noDrop h earlier actor)) drop
        · subst h
          exact (Nat.ne_of_lt drop) (announcement.level_at_next run actor)
      have installed : (r.stateAt (j+1) (.inl i)).level = l := by
        simp only [IOA.Path.stateAt,service]
        rw [service_head_effect run.2 service head]
        exact dispatch_initiate_sets_level ..
      have ordered {x y : Nat} (ordered : x ≤ y) (limit : y ≤ a) :
          (r.stateAt x (.inl i)).level ≤ (r.stateAt y (.inl i)).level := by
        induction ordered with
        | refl => exact le_rfl
        | @step k _ ih =>
          exact (ih ((Nat.le_succ k).trans limit)).trans (noDrop k (Nat.lt_of_succ_le limit) i)
      have atA := ordered beforeA le_rfl
      rw [installed,← owner] at atA
      obtain ⟨tag,tail,z,event,head,marked,ready,advertised⟩ := announcement
      have waking := wake_keeps_level_of_sleep_zero (ports := W.incident (W.source debit.port))
        (w := W.weight) (s := {r.stateAt a (.inl (W.source debit.port)) with inbox := tail})
        (fun asleep => coreless_level_invariant.stateAt run a _ (sleeping_core_invariant.stateAt run a _ asleep))
      rw [waking] at advertised
      change epoch.level = (r.stateAt a (.inl (W.source debit.port))).level + 1 at advertised
      omega


end DistributedAlgorithms.GHS.Protocol


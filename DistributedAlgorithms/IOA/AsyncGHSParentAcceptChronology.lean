import DistributedAlgorithms.IOA.AsyncGHSBranchParentCompletion
import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrenceOrder
import DistributedAlgorithms.IOA.AsyncGHSTestSnapshot

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private def InstallationOrAccept : Packet → Prop
  | .initiate .. | .accept => True
  | _ => False

private theorem installation_or_accept_pops
    (run : r.IsExecution (network G)) {n i q m t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (q,m) :: tail)
    (packet : InstallationOrAccept m) :
    (t (.inl i)).inbox = tail := by
  rw [service_head_effect run.2 event head]
  cases m with
  | initiate l f mode =>
    change (receiveInitiate _ _ _ q l f mode).inbox = tail
    unfold receiveInitiate
    dsimp only
    split <;> simp
  | accept => simp [dispatch]
  | connect | test | reject | report | changeRoot => exact False.elim packet

private theorem installation_or_accept_label_cannot_recur
    (run : r.IsExecution (network G)) {j k i p m t d labels}
    (event : r.events.get? j = some (.internal i (),t))
    (head : inboxOccurrences G r i j = (d,p,m) :: labels)
    (packet : InstallationOrAccept m) (later : j < k) :
    d ∉ inboxDeliveryLabels G r i k := by
  have front := (inbox_occurrences_erase G run i j).symm
  rw [head,List.map_cons] at front
  exact consumed_head_label_cannot_recur event head
    (installation_or_accept_pops run event front packet) later

private theorem installation_accept_delivery_order
    (run : r.IsExecution (network G)) {j k i p q l f mode d h labels labels'}
    (earlier : j < k)
    (firstHead : inboxOccurrences G r i j = (d,p,.initiate l f mode) :: labels)
    (nextHead : inboxOccurrences G r i k = (h,q,.accept) :: labels') :
    d < h := by
  obtain ⟨before,t',firstDelivery,ownerFirst⟩ :=
    inbox_occurrence_label_is_delivery G (firstHead ▸ List.mem_cons_self ..)
  obtain ⟨_,u',secondDelivery,ownerSecond⟩ :=
    inbox_occurrence_label_is_delivery G (nextHead ▸ List.mem_cons_self ..)
  rcases lt_trichotomy d h with forward | equal | backward
  · exact forward
  · subst h
    have conflict := congrArg Prod.fst (Option.some.inj (firstDelivery.symm.trans secondDelivery))
    cases (PointToPoint.Action.receive.inj conflict).2
  · have headLabel : inboxDeliveryLabels G r i j = d :: labels.map Prod.fst := by
      simp [inboxDeliveryLabels,firstHead]
    obtain ⟨a,_,prior,v,rest,service,atHead⟩ :=
      earlier_delivery_serviced_before_later_head G secondDelivery firstDelivery ownerSecond
        ownerFirst backward before headLabel
    cases shape : inboxOccurrences G r i a with
    | nil => simp [inboxDeliveryLabels,shape] at atHead
    | cons entry tail =>
      obtain ⟨label,port,payload⟩ := entry
      have same : label = h := by simpa [inboxDeliveryLabels,shape] using congrArg List.head? atHead
      subst label
      obtain ⟨_,w,hit,_⟩ := inbox_occurrence_label_is_delivery G (shape ▸ List.mem_cons_self ..)
      have samePacket := (PointToPoint.Action.receive.inj
        (congrArg Prod.fst (Option.some.inj (hit.symm.trans secondDelivery)))).2
      subst payload
      have removed := installation_or_accept_label_cannot_recur run service shape
        (show InstallationOrAccept Packet.accept from trivial) (prior.trans earlier)
      exact (removed (by simp [inboxDeliveryLabels,nextHead])).elim

/-- When an Initiate service precedes an Accept service at the same
port, the exact parent announcement was already sent before the
matched physical Accept on the reverse wire. -/
theorem ordered_installation_accept_have_ordered_sends_with_head
    (run : r.IsExecution (network G)) {j k i p l f mode t u tail rest}
    (earlier : j < k)
    (_first : r.events.get? j = some (.internal i (),t))
    (firstHead : (r.stateAt j (.inl i)).inbox = (p,.initiate l f mode) :: tail)
    (_next : r.events.get? k = some (.internal i (),u))
    (nextHead : (r.stateAt k (.inl i)).inbox = (p,.accept) :: rest) :
    ∃ d < j, ∃ h < k, d < h ∧ ∃ v w,
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      r.events.get? h = some (.receive (G.reverse p) .accept,w) ∧
      ∃ a < d, ∃ b < h, a < b ∧ ∃ x y,
        r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),x) ∧
        r.events.get? b = some (.send (G.reverse p) .accept,y) ∧
        WireOccurrenceMatch r (G.reverse p) a d ∧ WireOccurrenceMatch r (G.reverse p) b h ∧
        ∃ labels, inboxOccurrences G r i j = (d,p,.initiate l f mode) :: labels := by
  obtain ⟨d,before,labels,v,head,delivery⟩ := inbox_head_occurrence_has_delivery G run firstHead
  obtain ⟨h,later,labels',w,head',delivery'⟩ := inbox_head_occurrence_has_delivery G run nextHead
  have deliveryOrder := installation_accept_delivery_order run earlier head head'
  obtain ⟨a,sentBefore,x,sent,ordinal⟩ := receive_has_wire_occurrence run delivery
  obtain ⟨b,sentLater,y,sent',ordinal'⟩ := receive_has_wire_occurrence run delivery'
  have ordered := wire_occurrence_send_lt_of_receive_lt deliveryOrder delivery ordinal ordinal'
  exact ⟨d,before,h,later,deliveryOrder,v,w,delivery,delivery',a,sentBefore,b,sentLater,ordered,
    x,y,sent,sent',ordinal,ordinal',labels,head⟩

theorem ordered_installation_accept_have_ordered_sends
    (run : r.IsExecution (network G)) {j k i p l f mode t u tail rest}
    (earlier : j < k)
    (first : r.events.get? j = some (.internal i (),t))
    (firstHead : (r.stateAt j (.inl i)).inbox = (p,.initiate l f mode) :: tail)
    (next : r.events.get? k = some (.internal i (),u))
    (nextHead : (r.stateAt k (.inl i)).inbox = (p,.accept) :: rest) :
    ∃ d < j, ∃ h < k, d < h ∧ ∃ v w,
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      r.events.get? h = some (.receive (G.reverse p) .accept,w) ∧
      ∃ a < d, ∃ b < h, a < b ∧ ∃ x y,
        r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),x) ∧
        r.events.get? b = some (.send (G.reverse p) .accept,y) ∧
        WireOccurrenceMatch r (G.reverse p) a d ∧ WireOccurrenceMatch r (G.reverse p) b h := by
  obtain ⟨d,before,h,later,order,v,w,delivery,delivery',a,sendBefore,b,sendLater,sendOrder,x,y,
    sent,sent',ordinal,ordinal',_⟩ := ordered_installation_accept_have_ordered_sends_with_head
    run earlier first firstHead next nextHead
  exact ⟨d,before,h,later,order,v,w,delivery,delivery',a,sendBefore,b,sendLater,sendOrder,x,y,
    sent,sent',ordinal,ordinal'⟩

/-- The currently observed parent was set by the latest actual
Initiate service at this endpoint. -/
theorem latest_parent_installation (run : r.IsExecution (network G)) {n i p}
    (parent : (r.stateAt n (.inl i)).parent = some p) :
    ∃ j < n, InstallsOn r i j p ∧ NoInstallation r i (j+1) n := by
  classical
  obtain ⟨j,before,t,l,f,mode,tail,event,head⟩ := parent_port_has_earlier_initiate run n parent
  let occurs (k : Nat) := ∃ q, InstallsOn r i k q
  let last := Nat.findGreatest occurs (n-1)
  have bound : last < n := by
    have cap := Nat.findGreatest_le (P := occurs) (n-1)
    omega
  have found : occurs last := Nat.findGreatest_spec (show j ≤ n-1 by omega)
    ⟨p,t,l,f,mode,tail,event,head⟩
  have uninterrupted : NoInstallation r i (last+1) n := by
    intro k begin finish u q level core mode rest service input
    exact Nat.findGreatest_is_greatest (show last < k from begin) (show k ≤ n-1 by omega)
      (show occurs k from ⟨q,u,level,core,mode,rest,service,input⟩)
  obtain ⟨q,selected⟩ := found
  have installed := selected.parent_at_next run
  have unchanged := (metadata_preserved_without_installation run bound uninterrupted).2.2
  have same : p = q := Option.some.inj (parent.symm.trans (unchanged.trans installed))
  exact ⟨last,bound,same.symm ▸ selected,uninterrupted⟩

/-- A saved route using its own parent comes from an exact Accept
service in the installation epoch. The matching physical announce
and reply are ordered, and a later Test requires that this port
was still Basic at the time of the installation. -/
theorem saved_parent_accept_chronology_with_installed_tag_and_head (run : r.IsExecution (network G)) {n p}
    (best : (r.stateAt n (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt n (.inl (G.source p))).parent = some p) :
    ∃ j k a d l f mode t v,
      j < k ∧ k < n ∧
      InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) n ∧
      (r.stateAt (j+1) (.inl (G.source p))).level = l ∧
      (r.stateAt (j+1) (.inl (G.source p))).core = some f ∧
      r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),t) ∧
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      a < d ∧ d < j ∧ WireOccurrenceMatch r (G.reverse p) a d ∧
      (∃ labels, inboxOccurrences G r (G.source p) j = (d,p,.initiate l f mode) :: labels) ∧
      ∃ exchange : AcceptExchange G r k (G.source p) p,
        a < exchange.acceptSend ∧ d < exchange.acceptDelivery ∧
        WireOccurrenceMatch r (G.reverse p) exchange.acceptSend exchange.acceptDelivery ∧
        (r.stateAt n (.inl (G.source p))).bestWeight = some (G.weight p) ∧
        (exchange.testSend < j ∨
          (j < exchange.testSend ∧ (r.stateAt j (.inl (G.source p))).status p = .basic)) := by
  obtain ⟨k,before,u,rest,event,epoch,origin⟩ := best_hop_has_uninterrupted_origin run best
  have kept := (metadata_preserved_without_installation run before.le epoch).2.2
  have thisParent := kept.symm.trans parent
  rcases origin with ⟨head,weight⟩ | ⟨v,head,nonparent,weight⟩
  · obtain ⟨j,prior,installed,last⟩ := latest_parent_installation run thisParent
    obtain ⟨post,l,f,mode,tail,service,input⟩ := installed
    obtain ⟨d,early,h,late,deliveryOrder,t,v,delivered,delivered',a,firstSend,b,secondSend,
      sendOrder,x,y,sent,sent',matchFirst,matchSecond,labels,front⟩ :=
      ordered_installation_accept_have_ordered_sends_with_head run prior service input event head
    obtain ⟨exchange,acceptSent,acceptReceived⟩ := accept_exchange_from_delivery_pair run rfl
      secondSend late sent' delivered'
    have testTag : exchange.testSend ≠ j := by
      intro eq
      have conflict := congrArg Prod.fst (Option.some.inj (exchange.testSendEvent.symm.trans
        (eq.symm ▸ service)))
      cases conflict
    have stillBasic : exchange.testSend < j ∨
        (j < exchange.testSend ∧ (r.stateAt j (.inl (G.source p))).status p = .basic) := by
      rcases lt_or_gt_of_ne testTag with early | later
      · exact Or.inl early
      · refine Or.inr ⟨later,?_⟩
        by_contra nonbasic
        exact nonbasic_persists run.2 later.le nonbasic (sent_test_uses_basic run exchange.testSendEvent)
    have uninterrupted : NoInstallation r (G.source p) (j+1) n := by
      intro m start finish
      by_cases early : m < k
      · exact last m start early
      · exact epoch m (Nat.le_of_not_gt early) finish
    have installedTag : (r.stateAt (j+1) (.inl (G.source p))).level = l ∧
        (r.stateAt (j+1) (.inl (G.source p))).core = some f := by
      have next : r.stateAt (j+1) = post := by simp only [Path.stateAt,service]
      rw [next,service_head_effect run.2 service input]
      exact ⟨dispatch_initiate_sets_level ..,dispatch_initiate_stores_core ..⟩
    exact ⟨j,k,a,d,l,f,mode,x,t,prior,before,⟨post,l,f,mode,tail,service,input⟩,uninterrupted,
      installedTag.1,installedTag.2,sent,
      delivered,firstSend,early,matchFirst,⟨labels,front⟩,exchange,acceptSent ▸ sendOrder,acceptReceived ▸ deliveryOrder,
      by rw [acceptSent,acceptReceived]; exact matchSecond,weight,stillBasic⟩
  · exact (nonparent thisParent).elim

theorem saved_parent_accept_chronology_with_installed_tag (run : r.IsExecution (network G)) {n p}
    (best : (r.stateAt n (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt n (.inl (G.source p))).parent = some p) :
    ∃ j k a d l f mode t v,
      j < k ∧ k < n ∧
      InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) n ∧
      (r.stateAt (j+1) (.inl (G.source p))).level = l ∧
      (r.stateAt (j+1) (.inl (G.source p))).core = some f ∧
      r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),t) ∧
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      a < d ∧ d < j ∧ WireOccurrenceMatch r (G.reverse p) a d ∧
      ∃ exchange : AcceptExchange G r k (G.source p) p,
        a < exchange.acceptSend ∧ d < exchange.acceptDelivery ∧
        WireOccurrenceMatch r (G.reverse p) exchange.acceptSend exchange.acceptDelivery ∧
        (r.stateAt n (.inl (G.source p))).bestWeight = some (G.weight p) ∧
        (exchange.testSend < j ∨
          (j < exchange.testSend ∧ (r.stateAt j (.inl (G.source p))).status p = .basic)) := by
  obtain ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,level,core,sent,received,earlier,
    arrives,ordinal,head,rest⟩ := saved_parent_accept_chronology_with_installed_tag_and_head run best parent
  exact ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,level,core,sent,received,earlier,
    arrives,ordinal,rest⟩

theorem saved_parent_accept_chronology (run : r.IsExecution (network G)) {n p}
    (best : (r.stateAt n (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt n (.inl (G.source p))).parent = some p) :
    ∃ j k a d l f mode t v,
      j < k ∧ k < n ∧
      InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) n ∧
      r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),t) ∧
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      a < d ∧ d < j ∧ WireOccurrenceMatch r (G.reverse p) a d ∧
      ∃ exchange : AcceptExchange G r k (G.source p) p,
        a < exchange.acceptSend ∧ d < exchange.acceptDelivery ∧
        WireOccurrenceMatch r (G.reverse p) exchange.acceptSend exchange.acceptDelivery ∧
        (r.stateAt n (.inl (G.source p))).bestWeight = some (G.weight p) ∧
        (exchange.testSend < j ∨
          (j < exchange.testSend ∧ (r.stateAt j (.inl (G.source p))).status p = .basic)) := by
  obtain ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,_,_,rest⟩ :=
    saved_parent_accept_chronology_with_installed_tag run best parent
  exact ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,rest⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSReciprocalParentTags

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem pending_packet_excludes_installation
    (run : r.IsExecution (network G)) {a i p m}
    (pending : (p,m) ∈ (r.stateAt a (.inl i)).outbox) :
    ¬ ∃ q, InstallsOn r i a q := by
  rintro ⟨q,t,l,f,mode,tail,event,head⟩
  have part : Participates (process G i) (r.stateAt a (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 a _ t event).2 (.inl i)
  have actual : localStep G i (r.stateAt a (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact List.not_mem_nil (actual.2.2.2.2.1 ▸ pending)

/-- A same-level searching request sent to the sender's parent must
trace to a lower-level Connect handled on that same already-parent
port. A queued relay cannot become parent-bound before sending:
while the exact staged request is pending, no local installation can
change the parent. -/
theorem parent_bound_search_requires_exact_absorption
    (run : r.IsExecution (network G)) {a p l f t}
    (sent : r.events.get? a = some (.send p (.initiate l f .searching),t))
    (counted : l = (r.stateAt a (.inl (G.source p))).level)
    (parent : (r.stateAt a (.inl (G.source p))).parent = some p) :
    ∃ c d j k u v z tail labels, c < d ∧ d < j ∧ j < a ∧
      r.events.get? c = some (.send (G.reverse p) (.connect k),u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.connect k),v) ∧
      WireOccurrenceMatch r (G.reverse p) c d ∧
      r.events.get? j = some (.internal (G.source p) (),z) ∧
      inboxOccurrences G r (G.source p) j = (d,p,.connect k) :: labels ∧
      (r.stateAt j (.inl (G.source p))).inbox = (p,.connect k) :: tail ∧
      (r.stateAt j (.inl (G.source p))).parent = some p ∧
      k < (wake (G.incident (G.source p)) G.weight
        {r.stateAt j (.inl (G.source p)) with inbox := tail}).level := by
  obtain ⟨j,ja,u,handler,window,cause⟩ := sent_initiate_handler_cases run sent
  have steady : NoInstallation r (G.source p) (j+1) a := by
    intro h after before z q k w mode tail service head
    exact pending_packet_excludes_installation run (window h after before.le)
      ⟨q,z,k,w,mode,tail,service,head⟩
  rcases cause with ⟨_,q,tail,different,head⟩ | ⟨k,tail,head,_,lower | announcement⟩
  · have prior : (r.stateAt (j+1) (.inl (G.source p))).parent = some q :=
      InstallsOn.parent_at_next run ⟨u,l,f,.searching,tail,handler,head⟩
    have preserved := (metadata_preserved_without_installation run ja steady).2.2
    exact (different (Option.some.inj (prior.symm.trans (preserved.symm.trans parent)))).elim
  · have includingConnect : NoInstallation r (G.source p) j a := by
      intro h after before z q k w mode rest service front
      rcases Nat.eq_or_lt_of_le after with same | later
      · subst h
        have clash := (Prod.mk.inj (List.cons.inj (head.symm.trans front)).1).2
        cases clash
      · exact steady h later before z q k w mode rest service front
    have alreadyParent := (metadata_preserved_without_installation run ja.le includingConnect).2.2.symm.trans parent
    obtain ⟨d,dj,labels,z,labeled,received⟩ := inbox_head_occurrence_has_delivery G run head
    obtain ⟨c,cd,v,connect,ordinal⟩ := receive_has_wire_occurrence run received
    exact ⟨c,d,j,k,v,z,u,tail,labels,cd,dj,ja,connect,received,ordinal,handler,labeled,head,
      alreadyParent,lower.1⟩
  · have level := announcement.2.1
    omega

/-- If the already-parent port was installed by an ordinary Initiate,
the lower-level Connect being absorbed reached a defer service
after delivery of that Initiate and before its installation. -/
theorem parent_port_absorption_requires_earlier_deferral_of_connect
    (run : r.IsExecution (network G)) {j p c d k u v z tail}
    (installed : ParentInstallation G r j p)
    (ordinary : (r.stateAt j (.inl (G.source p))).level =
      (r.stateAt installed.sentAt (.inl (G.source (G.reverse p)))).level)
    (sent : r.events.get? c = some (.send (G.reverse p) (.connect k),u))
    (received : r.events.get? d = some (.receive (G.reverse p) (.connect k),v))
    (matchConnect : WireOccurrenceMatch r (G.reverse p) c d)
    (absorption : r.events.get? j = some (.internal (G.source p) (),z))
    (atHead : (r.stateAt j (.inl (G.source p))).inbox = (p,.connect k) :: tail)
    (lower : k < (wake (G.incident (G.source p)) G.weight
      {r.stateAt j (.inl (G.source p)) with inbox := tail}).level) :
    ∃ h, installed.delivery < h ∧ h < installed.installation ∧ ∃ w rest,
      r.events.get? h = some (.internal (G.source p) (),w) ∧
      (r.stateAt h (.inl (G.source p))).inbox = (p,.connect k) :: rest ∧
      ¬ CompletedConnect (G.incident (G.source p)) G.weight
        {r.stateAt h (.inl (G.source p)) with inbox := rest} p k := by
  have sendBefore := ordinary_initiate_requires_earlier_connect run installed.sent ordinary sent
  have deliveryBefore := wire_occurrence_receive_lt_of_send_lt sendBefore sent matchConnect installed.ordinal
  obtain ⟨_,otherState,otherDelivery,target⟩ := inbox_occurrence_label_is_delivery G
    (installed.installedHead.symm ▸ List.mem_cons_self ..)
  have laterHead : inboxDeliveryLabels G r (G.source p) installed.installation =
      installed.delivery :: installed.deliveryLabels.map Prod.fst := by
    simp [inboxDeliveryLabels,installed.installedHead]
  have pendingRaw : (p,Packet.connect k) ∈
      (r.stateAt installed.delivery (.inl (G.source p))).inbox := by
    rcases received_connect_pending_or_completed run received deliveryBefore with pending | completed
    · simp only [G.reverse_reverse] at pending
      exact Eq.mp (congrArg (fun i => (p,Packet.connect k) ∈
        (r.stateAt installed.delivery (.inl i)).inbox) target) pending
    · obtain ⟨h,_,early,w,rest,service,head,done⟩ := completed
      simp only [G.reverse_reverse] at head done
      have service' := Eq.mp (congrArg (fun i => r.events.get? h =
        some (.internal i (),w)) target) service
      have head' := Eq.mp (congrArg (fun i => (r.stateAt h (.inl i)).inbox =
        (p,.connect k) :: rest) target) head
      have done' := Eq.mp (congrArg (fun i => CompletedConnect (G.incident i) G.weight
        {r.stateAt h (.inl i) with inbox := rest} p k) target) done
      have same := completed_connect_index_unique run service' head' done' absorption atHead (Or.inl lower)
      exact ((early.trans (installed.deliveryBeforeInstallation.trans installed.installedBeforeObservation)).ne same).elim
  have pending : d ∈ inboxDeliveryLabels G r (G.source p) installed.delivery := by
    rw [← inbox_occurrences_erase G run (G.source p) installed.delivery] at pendingRaw
    obtain ⟨⟨b,q,m⟩,inbox,equal⟩ := List.mem_map.mp pendingRaw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    obtain ⟨_,w,older,_⟩ := inbox_occurrence_label_is_delivery G inbox
    have same := connect_receive_index_unique run older received
    subst b
    exact List.mem_map_of_mem inbox
  obtain ⟨h,after,earlier,w,rest,handler,labeled⟩ := pending_label_serviced_after_delivery G
    pending otherDelivery target installed.deliveryBeforeInstallation laterHead
  obtain ⟨⟨b,q,m⟩,remaining,front⟩ :=
    List.exists_cons_of_ne_nil (show inboxOccurrences G r (G.source p) h ≠ [] from by
      intro empty
      simp [inboxDeliveryLabels,empty] at labeled)
  have same : b = d := by
    simp [inboxDeliveryLabels,front] at labeled
    exact labeled.1
  subst b
  obtain ⟨_,x,actualReceipt,_⟩ := inbox_occurrence_label_is_delivery G
    (front.symm ▸ List.mem_cons_self ..)
  have identified := PointToPoint.Action.receive.inj
    (congrArg Prod.fst (Option.some.inj (actualReceipt.symm.trans received)))
  have port : q = p := by
    simpa only [G.reverse_reverse] using congrArg G.reverse identified.1
  have payload : m = .connect k := identified.2
  subst q
  subst m
  have projected := inbox_occurrences_erase G run (G.source p) h
  rw [front,List.map_cons] at projected
  refine ⟨h,after,earlier,w,_,handler,projected.symm,?_⟩
  intro done
  have same := completed_connect_index_unique run handler projected.symm done absorption atHead (Or.inl lower)
  exact (earlier.trans installed.installedBeforeObservation).ne same


end DistributedAlgorithms.GHS.Protocol


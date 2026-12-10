import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrenceOrder
import DistributedAlgorithms.IOA.AsyncGHSReportRequestOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- If the peer sends an Initiate on the same FIFO before its Report,
the exact Initiate must be serviced before the Report can debit the
counter. A nonparent debit then requires a later installation that
sets the parent's input to a different port. -/
theorem ReportDebitOccurrence.earlier_peer_initiate_has_matched_installation_and_later_parent
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {i n} (debit : ReportDebitOccurrence G r i n)
    {a l f mode t}
    (sent : r.events.get? a = some (.send (G.reverse debit.port) (.initiate l f mode),t))
    (earlier : a < debit.sentAt) :
    ∃ d j k q u v tail rest level core nextMode receivedState labels,
      a < d ∧ d < debit.deliveredAt ∧ d < j ∧ j < k ∧ k < n ∧ q ≠ debit.port ∧
      r.events.get? d = some (.receive (G.reverse debit.port) (.initiate l f mode),receivedState) ∧
      WireOccurrenceMatch r (G.reverse debit.port) a d ∧
      inboxDeliveryLabels G r i j = d :: labels ∧
      r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (debit.port,.initiate l f mode) :: tail ∧
      r.events.get? k = some (.internal i (),v) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate level core nextMode) :: rest ∧
      (r.stateAt n (.inl i)).parent = some q := by
  obtain ⟨d,after,first,t',received,matched⟩ := wire_occurrence_earlier_sends_matched run
    debit.sendBeforeDelivery debit.matchOrdinal earlier sent
  have reportHead : inboxDeliveryLabels G r i n = debit.deliveredAt :: debit.labels.map Prod.fst := by
    simp [inboxDeliveryLabels,debit.head]
  have destination : G.target (G.reverse debit.port) = i := by
    have entry : (debit.deliveredAt,debit.port,.report debit.value) ∈ inboxOccurrences G r i n := by
      simp [debit.head]
    obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery G entry
    exact owner
  obtain ⟨j,dBefore,jBefore,u,ids,event,atHead⟩ :=
    earlier_delivery_serviced_before_later_head G received debit.deliveryEvent
      destination destination first debit.deliveryBeforeService reportHead
  have initiates : ∃ tail, (r.stateAt j (.inl i)).inbox = (debit.port,.initiate l f mode) :: tail := by
    cases shape : inboxOccurrences G r i j with
    | nil =>
      simp [inboxDeliveryLabels,shape] at atHead
    | cons item tail =>
      obtain ⟨label,e,packet⟩ := item
      have same : label = d := by
        have eq := atHead
        rw [inboxDeliveryLabels,shape,List.map_cons] at eq
        exact (List.cons.inj eq).1
      subst label
      have entry : (d,e,packet) ∈ inboxOccurrences G r i j := by simp [shape]
      obtain ⟨_,z,hit,_⟩ := inbox_occurrence_label_is_delivery G entry
      have action := congrArg Prod.fst (Option.some.inj (hit.symm.trans received))
      obtain ⟨wire,rfl⟩ := PointToPoint.Action.receive.inj action
      have portEq : e = debit.port := by
        have eq := congrArg G.reverse wire
        simpa only [G.reverse_reverse] using eq
      subst e
      refine ⟨tail.map Prod.snd,?_⟩
      have erased := inbox_occurrences_erase G run i j
      rw [shape,List.map_cons] at erased
      exact erased.symm
  obtain ⟨tail,head⟩ := initiates
  have effect := service_head_effect run.2 event head
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have core := (congrArg State.core effect).trans (dispatch_initiate_stores_core ..)
  have parent := (congrArg State.parent effect).trans (dispatch_initiate_sets_parent ..)
  have named : (r.stateAt n (.inl i)).core ≠ none :=
    core_present_persists run jBefore (by rw [post,core]; simp)
  cases color : (r.stateAt n (.inl i)).core with
  | none => exact (named color).elim
  | some core =>
    obtain ⟨k,prior,v,q,nextMode,rest,latest,latestHead,expected,stable⟩ :=
      last_initiate_installs_current_report_tag run color
    have different : q ≠ debit.port := fun same => debit.nonparent (same ▸ expected)
    have later : j < k := by
      rcases lt_trichotomy j k with greater | same | smaller
      · exact greater
      · subst k
        have sameInput := (Prod.mk.inj (List.cons.inj (latestHead.symm.trans head)).1).1
        exact (different sameInput).elim
      · exact (stable j smaller jBefore u debit.port l f mode tail event head).elim
    exact ⟨d,j,k,q,u,v,tail,rest,_,core,nextMode,t',ids,after,first,dBefore,later,prior,different,
      received,matched,atHead,event,head,latest,latestHead,expected⟩

/-- If the peer sends an Initiate on the same FIFO before its Report,
the exact Initiate must be serviced before the Report can debit the
counter. A nonparent debit then requires a later installation that
sets the parent's input to a different port. -/
theorem ReportDebitOccurrence.earlier_peer_initiate_requires_later_parent
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {i n} (debit : ReportDebitOccurrence G r i n)
    {a l f mode t}
    (sent : r.events.get? a = some (.send (G.reverse debit.port) (.initiate l f mode),t))
    (earlier : a < debit.sentAt) :
    ∃ d j k q u v tail rest level core nextMode,
      a < d ∧ d < debit.deliveredAt ∧ d < j ∧ j < k ∧ k < n ∧ q ≠ debit.port ∧
      r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (debit.port,.initiate l f mode) :: tail ∧
      r.events.get? k = some (.internal i (),v) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate level core nextMode) :: rest ∧
      (r.stateAt n (.inl i)).parent = some q := by
  obtain ⟨d,j,k,q,u,v,tail,rest,level,core,mode,_,_,before,delivery,previous,later,prior,different,
    _,_,_,firstService,firstHead,nextService,nextHead,parent⟩ :=
    debit.earlier_peer_initiate_has_matched_installation_and_later_parent run sent earlier
  exact ⟨d,j,k,q,u,v,tail,rest,level,core,mode,before,delivery,previous,later,prior,different,
    firstService,firstHead,nextService,nextHead,parent⟩


end DistributedAlgorithms.GHS.Protocol


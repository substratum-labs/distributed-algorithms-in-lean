import DistributedAlgorithms.IOA.AsyncGHSHaltOutstandingCredit
import DistributedAlgorithms.IOA.AsyncGHSWinningCountedReturns

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A halt cannot consume a Report sent before its latest parent
announcement unless the same FIFO occurrence was previously deferred
while the halting process searched with this very parent. -/
theorem HaltReportTrace.stale_report_has_earlier_searching_deferral
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h) (older : trace.sendAt < trace.localInstall.sentAt) :
    ∃ j, trace.delivery < j ∧ j < trace.localInstall.installation ∧
      (r.stateAt j (.inl i)).parent = some trace.parent ∧
      (r.stateAt j (.inl i)).phase = .searching ∧
      ∃ t labels, r.events.get? j = some (.internal i (),t) ∧
        inboxOccurrences W.toLinks r i j = (trace.delivery,trace.parent,.report none) :: labels := by
  have installHead := trace.localInstall.installedHead
  rw [trace.owner] at installHead
  obtain ⟨beforeInstall,u,received,here⟩ := inbox_occurrence_label_is_delivery W.toLinks
    (installHead ▸ List.mem_cons_self ..)
  have olderDelivery := wire_occurrence_receive_lt_of_send_lt older trace.sent
    trace.ordinal trace.localInstall.ordinal
  have installLabels : inboxDeliveryLabels W.toLinks r i trace.localInstall.installation =
      trace.localInstall.delivery :: trace.localInstall.deliveryLabels.map Prod.fst := by
    simp [inboxDeliveryLabels,installHead]
  obtain ⟨j,dj,ji,t,rest,event,labeled⟩ := earlier_delivery_serviced_before_later_head W.toLinks
    trace.received received here here olderDelivery beforeInstall installLabels
  have atHalt : trace.delivery ∈ inboxDeliveryLabels W.toLinks r i h := by
    obtain ⟨labels,head⟩ := trace.labeledHead
    simp [inboxDeliveryLabels,head]
  have jh := ji.trans trace.localInstall.installedBeforeObservation
  cases front : inboxOccurrences W.toLinks r i j with
  | nil => simp [inboxDeliveryLabels,front] at labeled
  | cons entry labels =>
    obtain ⟨d,p,packet⟩ := entry
    have same : d = trace.delivery := by
      simpa [inboxDeliveryLabels,front] using congrArg List.head? labeled
    subst d
    obtain ⟨_,_,actual,_⟩ := inbox_occurrence_label_is_delivery W.toLinks
      (front ▸ List.mem_cons_self ..)
    obtain ⟨reverse,reply⟩ := PointToPoint.Action.receive.inj
      (congrArg Prod.fst (Option.some.inj (actual.symm.trans trace.received)))
    have port : p = trace.parent := by
      have equality := congrArg W.reverse reverse
      simpa only [W.toLinks.reverse_reverse] using equality
    subst p
    subst packet
    have parent : (r.stateAt j (.inl i)).parent = some trace.parent := by
      by_contra nonparent
      exact nonparent_report_debit_label_cannot_recur run event front nonparent jh atHalt
    have searching : (r.stateAt j (.inl i)).phase = .searching := by
      by_contra other
      have raw := (inbox_occurrences_erase W.toLinks run i j).symm
      rw [front,List.map_cons] at raw
      have popped : (t (.inl i)).inbox = labels.map Prod.snd := by
        rw [service_head_effect run.2 event raw]
        simp [dispatch,receiveReport,parent,other]
        split
        · unfold followBest
          split
          · rfl
          · split <;> rfl
        · split <;> rfl
      exact consumed_head_label_cannot_recur event front popped jh atHalt
    exact ⟨j,dj,ji,parent,searching,t,labels,event,front⟩

/-- The earlier deferral in the stale case witnesses two distinct
installations on the same parent port, with a searching first epoch. -/
theorem HaltReportTrace.stale_report_requires_same_port_reinstallation
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h) (older : trace.sendAt < trace.localInstall.sentAt) :
    ∃ j, trace.delivery < j ∧ j < trace.localInstall.installation ∧
      ∃ old : ParentInstallation W.toLinks r j trace.parent,
        old.mode = .searching ∧ old.installation < trace.localInstall.installation := by
  obtain ⟨j,dj,ji,parent,searching,_,_,_,_⟩ :=
    trace.stale_report_has_earlier_searching_deferral run older
  have oldParent : (r.stateAt j (.inl (W.source trace.parent))).parent = some trace.parent := by
    rwa [trace.owner]
  obtain ⟨old⟩ := latest_parent_has_precise_initiate run oldParent
  refine ⟨j,dj,ji,old,?_ ,old.installedBeforeObservation.trans ji⟩
  cases mode : old.mode
  · rfl
  · exfalso
    obtain ⟨u,_,_,_,_,event,_⟩ := old.actual
    have raw := (inbox_occurrences_erase W.toLinks run (W.source trace.parent) old.installation).symm
    rw [old.installedHead,List.map_cons,mode] at raw
    have idle : (r.stateAt (old.installation+1) (.inl (W.source trace.parent))).phase ≠ .searching := by
      rw [show r.stateAt (old.installation+1) = u by simp only [Path.stateAt,event],
        service_head_effect run.2 event raw]
      simp [dispatch,receiveInitiate]
    have retained := nonsearching_persists_without_installation run old.installedBeforeObservation
      old.epoch idle
    rw [trace.owner] at retained
    exact retained searching


end DistributedAlgorithms.GHS.Protocol


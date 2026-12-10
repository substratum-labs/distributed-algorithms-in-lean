import DistributedAlgorithms.IOA.AsyncGHSFirstSafetyViolation
import DistributedAlgorithms.IOA.AsyncGHSAtomicUncreditedEpoch

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Sharpens `first_uncounted_debit_at_joint_boundary_has_epoch_exception`
via `ReportDebitOccurrence.successor_replacement_changes_core_or_is_late`:
an uncounted `ChildReportDebit` at the first failing boundary `n` exposes
either an earlier installed-level drop (`< n`), an inherited settled
obligation (`epoch.mode = .settled ∧ InheritedPhysicalObligation epoch`),
or a successor `CoreAnnouncementAt` at `a < epoch.requestSend` together with
a replacement parent `q ≠ debit.port` on `i`'s side of `debit.port`'s
bridge cut that either installed a different core before `a` or installed
strictly after `epoch.requestSend`. -/
theorem first_uncounted_debit_at_joint_boundary_has_drop_settled_or_replacement
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i} (actual : ChildReportDebit r i n)
    (missing : ¬ Nonempty (CountedDebitOrigin W.toLinks r i n))
    (previous : ∀ a < n, BoundaryCertificate W r a)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    (∃ h < n, ∃ v, (r.stateAt (h+1) (.inl v)).level < (r.stateAt h (.inl v)).level) ∨
    ∃ debit : ReportDebitOccurrence W.toLinks r i n, ∃ epoch : DebitRequestEpoch debit,
      (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
      (let cut := (CompletedJoinGraph W r n).deleteEdges {s(W.source debit.port,W.target debit.port)}
       ∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
        ∃ q, W.source q = i ∧ q ≠ debit.port ∧
          ∃ replacement : ParentInstallation W.toLinks r n q,
            cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
            ((replacement.installation < a ∧ replacement.core ≠ W.weight debit.port) ∨
              epoch.requestSend < replacement.installation)) := by
  by_cases noDrop : ∀ h < n, ∀ v,
      (r.stateAt h (.inl v)).level ≤ (r.stateAt (h+1) (.inl v)).level
  · obtain ⟨p,value,t,tail,event,head,parent⟩ := actual
    obtain ⟨debit⟩ := nonparent_report_has_debit_occurrence run event head parent
    obtain ⟨epoch⟩ := debit.has_request_epoch run
    have positive (j) (jn : j < n) (actor) (report : ChildReportDebit r actor j) :
        0 < (r.stateAt j (.inl actor)).reportsDue :=
      counted_origins_exclude_zero_debit run
        (fun k kj => (previous k (kj.trans jn)).counts)
        (fun x k kj => (previous k (kj.trans_lt jn)).origins x) report
    have entry : (debit.deliveredAt,debit.port,.report debit.value) ∈
        inboxOccurrences W.toLinks r i n := debit.head ▸ List.mem_cons_self ..
    obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery W.toLinks entry
    have source : W.source debit.port = i := (W.target_reverse _).symm.trans owner
    have reportedBefore := debit.sendBeforeDelivery.trans debit.deliveryBeforeService
    have installedBefore := epoch.beforeReport.trans reportedBefore
    cases mode : epoch.mode with
    | settled =>
      refine Or.inr ⟨debit,epoch,Or.inl ⟨mode,epoch.inherited_obligation_has_physical_origin run
        (fun k before => positive k (before.trans installedBefore) _)
        ((previous _ installedBefore).counts) ?_⟩⟩
      by_contra! quiet
      have reverseSource := W.source_reverse debit.port
      have installation := epoch.installationEvent
      rw [← reverseSource] at installation
      have head := (inbox_occurrences_erase W.toLinks run (W.target debit.port) epoch.installation).symm
      rw [epoch.installationHead,List.map_cons,mode,← reverseSource] at head
      have owed := quiet.1
      have test := quiet.2
      have stable := epoch.stable
      rw [← reverseSource] at owed test stable
      obtain ⟨k,_,before,empty,⟨prior⟩⟩ :=
        quiet_settled_installation_report_requires_zero_debit run installation head owed test
          debit.sendEvent epoch.beforeReport stable
          (fun k _ older => (previous k (older.trans reportedBefore)).counts)
      have erased := (inbox_occurrences_erase W.toLinks run (W.source (W.reverse debit.port)) k).symm
      rw [prior.head,List.map_cons] at erased
      have actualK : ChildReportDebit r _ k :=
        ⟨prior.port,prior.value,prior.serviceState,_,prior.serviceEvent,erased,prior.nonparent⟩
      exact (Nat.ne_of_gt (positive k (before.trans reportedBefore) _ actualK)) empty
    | searching =>
      have sent := epoch.sendEvent
      rw [mode] at sent
      rcases sent_initiate_has_sender_level_or_successor run sent with same | successor
      · have counted : CountedSearchSend (G := W.toLinks) r i epoch.requestSend :=
          ⟨_,_,_,_,sent,source,same.trans
            (congrArg (fun x => (r.stateAt epoch.requestSend (.inl x)).level) source)⟩
        have before := epoch.beforeDelivery.trans (epoch.beforeInstallation.trans installedBefore)
        exact (missing ⟨⟨debit,epoch,counted,before⟩⟩).elim
      · exact Or.inr ⟨debit,epoch,Or.inr
          (debit.successor_replacement_changes_core_or_is_late W run distinct onePort epoch
            forest (fun a an => (previous a an).completedInitiate) noDrop successor)⟩
  · push Not at noDrop
    exact Or.inl noDrop


end DistributedAlgorithms.GHS.Protocol


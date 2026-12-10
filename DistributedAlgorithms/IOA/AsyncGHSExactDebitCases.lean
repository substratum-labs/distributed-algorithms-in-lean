import DistributedAlgorithms.IOA.AsyncGHSRejectedAnnouncement

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Classify the exact debit observed now, even when its numerical counter
is positive. A settled reply needs an inherited physical obligation, and
a successor reply needs a later different parent at the debiter. -/
theorem ReportDebitOccurrence.counted_or_epoch_exception
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i} (debit : ReportDebitOccurrence W.toLinks r i n) (epoch : DebitRequestEpoch debit)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (positive : ∀ k < n, ∀ x, ChildReportDebit r x k →
      0 < (r.stateAt k (.inl x)).reportsDue) :
    CountedSearchSend (G := W.toLinks) r i epoch.requestSend ∨
      (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
      (∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
        DifferentParentInstallation debit) := by
  have entry : (debit.deliveredAt,debit.port,.report debit.value) ∈
      inboxOccurrences W.toLinks r i n := debit.head ▸ List.mem_cons_self ..
  obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery W.toLinks entry
  have source : W.source debit.port = i := (W.target_reverse _).symm.trans owner
  have reportedBefore := debit.sendBeforeDelivery.trans debit.deliveryBeforeService
  have installedBefore := epoch.beforeReport.trans reportedBefore
  cases mode : epoch.mode with
  | settled =>
    refine Or.inr (Or.inl ⟨rfl,epoch.inherited_obligation_has_physical_origin run
      (fun k before => positive k (before.trans installedBefore) _)
      (counts _ installedBefore) ?_⟩)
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
        debit.sendEvent epoch.beforeReport stable (fun k _ older => counts k (older.trans reportedBefore))
    have erased := (inbox_occurrences_erase W.toLinks run (W.source (W.reverse debit.port)) k).symm
    rw [prior.head,List.map_cons] at erased
    have actual : ChildReportDebit r _ k :=
      ⟨prior.port,prior.value,prior.serviceState,_,prior.serviceEvent,erased,prior.nonparent⟩
    exact (Nat.ne_of_gt (positive k (before.trans reportedBefore) _ actual)) empty
  | searching =>
    have sent := epoch.sendEvent
    rw [mode] at sent
    rcases sent_initiate_has_sender_level_or_successor run sent with exactLevel | successor
    · rw [source] at exactLevel
      exact Or.inl ⟨_,_,_,_,sent,source,exactLevel⟩
    · obtain ⟨a,earlier,announcement⟩ :=
        successor_initiate_send_has_actual_announcement run sent successor
      have an := earlier.trans (epoch.beforeDelivery.trans (epoch.beforeInstallation.trans installedBefore))
      have earlierForest := forest.anti (branch_graph_mono W run.2 an.le)
      have earlierGood : InitiatesUseCompletedLinks W r a := fun k before => good k (before.trans an)
      have valid := announcement.not_rejected_of_completed_initiates W run distinct onePort earlierForest earlierGood
      refine Or.inr (Or.inr ⟨a,earlier,announcement,?_⟩)
      rcases announcement.prestate_cases run with branch | ⟨rejected,_⟩ | ⟨_,asleep,_,_⟩
      · exact debit.branch_request_requires_later_parent epoch run announcement earlier branch
      · exact (valid rejected).elim
      · exact debit.sleeping_request_requires_later_parent epoch run announcement earlier asleep


end DistributedAlgorithms.GHS.Protocol


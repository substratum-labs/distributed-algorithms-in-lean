import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder
import DistributedAlgorithms.IOA.AsyncGHSInheritedSettledReport

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- A successor announcement on a rejected direction consumes the first
completed request on its undirected link. The rejected endpoint cannot
have sent a Connect, and the incoming direction can only complete once. -/
theorem CoreAnnouncementAt.rejected_is_first_completion
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a p l} (announcement : CoreAnnouncementAt W.toLinks r p a l)
    (rejected : (r.stateAt a (.inl (W.source p))).status p = .rejected) :
    JoinCompletedAt W.toLinks r (W.reverse p) a ∧
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) := by
  obtain ⟨tag,tail,t,event,head,marked,ready,_⟩ := announcement
  have done : CompletedConnect (W.incident (W.source p)) W.weight
      {r.stateAt a (.inl (W.source p)) with inbox := tail} p tag := Or.inr marked
  have completed : ConnectCompletedAt W.toLinks r (W.source p) p tag a :=
    ⟨t,tail,event,head,done⟩
  refine ⟨⟨tag,by simpa only [W.target_reverse,W.reverse_reverse] using completed⟩,?_⟩
  rintro (⟨q,source,target,j,earlier,prior⟩ | ⟨q,source,target,j,earlier,prior⟩)
  · have equal := onePort source target
    subst q
    have branch := branch_persists run.2 earlier.le (prior.sender_branch run)
    unfold HasBranch at branch
    rw [rejected] at branch
    cases branch
  · have equal : q = W.reverse p :=
      onePort (source.trans (W.source_reverse p).symm) (target.trans (W.target_reverse p).symm)
    subst q
    obtain ⟨oldTag,oldCompleted⟩ := prior
    have old : ConnectCompletedAt W.toLinks r (W.source p) p oldTag j := by
      simpa only [W.target_reverse,W.reverse_reverse] using oldCompleted
    obtain ⟨u,rest,oldEvent,oldHead,oldDone⟩ := old
    exact earlier.ne (completed_connect_index_unique run oldEvent oldHead oldDone event head done)

/-- Completed-link Initiates and Branch acyclicity exclude a successor
announcement on a rejected port at the observed boundary. -/
theorem CoreAnnouncementAt.not_rejected_of_completed_initiates
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a p l} (announcement : CoreAnnouncementAt W.toLinks r p a l)
    (forest : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r a) :
    (r.stateAt a (.inl (W.source p))).status p ≠ .rejected := by
  intro rejected
  obtain ⟨completed,missing⟩ := announcement.rejected_is_first_completion W run onePort rejected
  have fresh : ¬ (CompletedJoinGraph W r a).Adj (W.source (W.reverse p)) (W.target (W.reverse p)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun adjacent => missing adjacent.symm
  have noRejected := first_completed_edge_cannot_have_prior_rejection W run distinct
    (h := a) le_rfl completed fresh forest good
  apply noRejected.2
  rw [W.target_reverse,W.reverse_reverse]
  exact rejected

/-- In a Branch forest whose Initiates use completed links, a first
zero debit must involve a settled inherited obligation or a successor
request followed by a different parent installation at the debiter. -/
theorem first_zero_debit_under_completed_initiates
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i} (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (previous : ∀ k < n, ∀ x, ChildReportDebit r x k →
      0 < (r.stateAt k (.inl x)).reportsDue)
    (actual : ChildReportDebit r i n)
    (zero : (r.stateAt n (.inl i)).reportsDue = 0) :
    ∃ j ≤ n, ∃ x, ∃ debit : ReportDebitOccurrence W.toLinks r x j,
      ∃ epoch : DebitRequestEpoch debit,
        (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
        (∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
          DifferentParentInstallation debit) := by
  obtain ⟨j,prior,x,debit,epoch,inherited | ⟨a,earlier,announcement,rejected | laterParent⟩⟩ :=
    first_zero_debit_requires_physical_epoch_case run counts previous actual zero
  · exact ⟨j,prior,x,debit,epoch,Or.inl inherited⟩
  · have an := (earlier.trans (epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
        (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService))))).trans_le prior
    have priorForest := forest.anti (branch_graph_mono W run.2 an.le)
    have priorGood : InitiatesUseCompletedLinks W r a :=
      fun k ka => good k (ka.trans an)
    exact (announcement.not_rejected_of_completed_initiates W run distinct onePort priorForest priorGood rejected).elim
  · exact ⟨j,prior,x,debit,epoch,Or.inr ⟨a,earlier,announcement,laterParent⟩⟩


end DistributedAlgorithms.GHS.Protocol


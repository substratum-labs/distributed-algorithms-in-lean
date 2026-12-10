import DistributedAlgorithms.IOA.AsyncGHSExactDebitCases

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Stop at the earliest actual debit without an exact counted origin,
even if its own counter is positive. Every strictly earlier debit has a
counted origin, so first-underflow accounting justifies the positivity
needed for the exact case split. -/
theorem first_uncounted_debit_has_epoch_exception
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i} (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (actual : ChildReportDebit r i n)
    (missing : ¬ Nonempty (CountedDebitOrigin W.toLinks r i n)) :
    ∃ j ≤ n, ∃ x,
      (∀ actor k, k < j → ChildReportDebit r actor k → Nonempty (CountedDebitOrigin W.toLinks r actor k)) ∧
      ¬ Nonempty (CountedDebitOrigin W.toLinks r x j) ∧
      ∃ debit : ReportDebitOccurrence W.toLinks r x j, ∃ epoch : DebitRequestEpoch debit,
        (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
        (∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
          DifferentParentInstallation debit) := by
  classical
  let fails (k : Nat) := ∃ actor, ChildReportDebit r actor k ∧
    ¬ Nonempty (CountedDebitOrigin W.toLinks r actor k)
  have existsFailure : ∃ k, fails k := ⟨n,i,actual,missing⟩
  let j := Nat.find existsFailure
  have before : j ≤ n := Nat.find_min' existsFailure ⟨i,actual,missing⟩
  obtain ⟨x,debited,noOrigin⟩ : fails j := Nat.find_spec existsFailure
  have earlier (actor : Node) (k : Nat) (past : k < j) (debit : ChildReportDebit r actor k) :
      Nonempty (CountedDebitOrigin W.toLinks r actor k) := by
    by_contra missing
    exact Nat.find_min existsFailure past ⟨actor,debit,missing⟩
  have positive (k : Nat) (past : k < j) (actor : Node) (debit : ChildReportDebit r actor k) :
      0 < (r.stateAt k (.inl actor)).reportsDue :=
    counted_origins_exclude_zero_debit run
      (fun h older => counts h ((older.trans past).trans_le before))
      (fun x h older => earlier x h (older.trans_lt past)) debit
  obtain ⟨port,weight,state,tail,event,head,nonparent⟩ := debited
  obtain ⟨debit⟩ := nonparent_report_has_debit_occurrence run event head nonparent
  obtain ⟨epoch⟩ := debit.has_request_epoch run
  have priorForest := forest.anti (branch_graph_mono W run.2 before)
  have priorGood : InitiatesUseCompletedLinks W r j := fun k past => good k (past.trans_le before)
  refine ⟨j,before,x,earlier,noOrigin,debit,epoch,?_⟩
  rcases debit.counted_or_epoch_exception W run distinct onePort epoch priorForest priorGood
      (fun k past => counts k (past.trans_le before)) positive with counted | exception
  · have sentBefore := epoch.beforeDelivery.trans (epoch.beforeInstallation.trans (epoch.beforeReport.trans
      (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))
    exact (noOrigin ⟨⟨debit,epoch,counted,sentBefore⟩⟩).elim
  · exact exception


end DistributedAlgorithms.GHS.Protocol


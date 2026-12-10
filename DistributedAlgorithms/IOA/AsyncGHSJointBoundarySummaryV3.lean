import DistributedAlgorithms.IOA.AsyncGHSJointBoundarySummaryV2

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Master classification of the earliest joint `BoundaryCertificate` failure
`a` (`0 < a ≤ n`) across all five safety components (`upper`,
`completedInitiate`, `staging`, `counts`, `origins`), with both:
- the entire ready-`Test` branch of Component 4 (`counts`) eliminated into
  `SettledAbsorption` (`AsyncGHSJointBoundarySummaryV2`), and
- the settled `InheritedPhysicalObligation` branch of Component 5 (`origins`)
  eliminated into `SettledAbsorption` via `sent_settled_initiate_has_chain`
  and `SettledInitiateChain.completed_absorption_origin`.

Component 5 (`origins`) now has only the cut-side replacement-parent residual. -/
theorem first_joint_boundary_failure_no_settled_origin [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ BoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧ (∀ b < a, BoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      ((∃ z < a, ∃ x, (r.stateAt (z+1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
       (∃ b < a, ∃ q0 tag u' tail',
         r.events.get? b = some (.internal (W.source q0) (),u') ∧
         (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
         tag < (wake (W.incident (W.source q0)) W.weight
           {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
       (∃ root absorbed l f, absorbed < a ∧
         Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
       (∃ m < a, ∃ l f root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
         JoinCompletedAt W.toLinks r root r0 ∧
         ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
         ∃ last, stage < last ∧ last < m ∧
           SearchingWaveRoot W r root stage l f last ∧
         completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root)) ∨
       (∃ root h j b, h < j ∧ j < b ∧ b < a ∧
         JoinCompletedAt W.toLinks r root h ∧
         ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
         (∀ m, h+1 ≤ m → m ≤ j → completedLevels W r m (W.source root) =
           completedLevels W r (h+1) (W.source root)) ∧
         completedLevels W r (h+1) (W.source root) < completedLevels W r (j+1) (W.source root) ∧
         ∃ e, JoinCompletedAt W.toLinks r e j ∧
           ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
           completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) ∧
           let cut := (CompletedJoinGraph W r (j+1)).deleteEdges {s(W.source root,W.target root)}
           (cut.Reachable (W.source root) (W.source e) ∧ cut.Reachable (W.source root) (W.target e)) ∨
           (cut.Reachable (W.target root) (W.source e) ∧ cut.Reachable (W.target root) (W.target e))) ∨
       (∃ a' < a + 1, ∃ e tag, FreshConnectStaging W r e tag a' ∧
         WinningConnectAt W r e a' ∧ (r.stateAt a' (.inl (W.source e))).level = tag ∧
         (tag < completedLevels W r a' (W.source e) ∨
           (¬ (CompletedJoinGraph W r a').Reachable (W.source e) (W.target e) ∧
             (∃ q, (CompletedJoinGraph W r a').Reachable (W.source e) (W.source q) ∧
               ¬ (CompletedJoinGraph W r a').Reachable (W.source e) (W.target q) ∧ W.weight q < W.weight e) ∧
             ∃ root k, k ≤ a' ∧ WinningParentReportAt r root k ∧
               (candidateWeight (r.stateAt a' (.inl (W.source e))).bestWeight ≤
                 candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
                 ChangeRootWeightObstruction W.toLinks r a' a') ∧
               ((CompletedJoinGraph W r a').Reachable (W.source e) root ∨
                 ∃ p, PendingJoin W.toLinks (r.stateAt a') p ∧
                   MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a') (W.source p) (W.target p) ∧
                   (((CompletedJoinGraph W r a').Reachable (W.source e) (W.source p) ∧
                       ¬ (CompletedJoinGraph W r a').Reachable (W.source e) (W.target p) ∧ W.weight p < W.weight e) ∨
                    ((CompletedJoinGraph W r a').Reachable (W.source e) (W.target p) ∧
                       ¬ (CompletedJoinGraph W r a').Reachable (W.source e) (W.source p))))) ∨
           ((CompletedJoinGraph W r a').Reachable (W.source e) (W.target e) ∧
             ¬ (BranchGraph W (r.stateAt (a'+1))).IsAcyclic))) ∨
       (∃ k, k + 1 = a ∧ ∃ i p l f u tail,
         r.events.get? k = some (.internal i (),u) ∧
         (r.stateAt k (.inl i)).inbox = (p,.initiate l f .searching) :: tail ∧
         (r.stateAt k (.inl i)).testing ≠ none ∧
         (r.stateAt k (.inl i)).level < completedLevels W r k i ∧
         (r.stateAt k (.inl i)).level ≤ l ∧ l ≤ completedLevels W r k i) ∨
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
         let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port,W.target debit.port)}
         ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
           ∃ q, W.source q = i ∧ q ≠ debit.port ∧
             ∃ replacement : ParentInstallation W.toLinks r a q,
               cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
               ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                 epoch.requestSend < replacement.installation))) := by
  obtain ⟨a,aPos,aLeN,earlier,inTree,cases⟩ :=
    first_joint_boundary_failure_no_ready_test run minimum distinct onePort fails
  refine ⟨a,aPos,aLeN,earlier,inTree,?_⟩
  rcases cases with
    drop | lowConn | settled | offWave | offJoin | staging | searchLag | origins
  · exact Or.inl drop
  · exact Or.inr (Or.inl lowConn)
  · exact Or.inr (Or.inr (Or.inl settled))
  · exact Or.inr (Or.inr (Or.inr (Or.inl offWave)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offJoin))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl staging)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl searchLag))))))
  · obtain ⟨i,debit,epoch,settledObl | repl⟩ := origins
    · have reqLtA : epoch.requestSend < a :=
        ((((epoch.beforeDelivery.trans epoch.beforeInstallation).trans
          epoch.beforeReport).trans debit.sendBeforeDelivery).trans
          debit.deliveryBeforeService)
      have chain := sent_settled_initiate_has_chain run epoch.requestSend epoch.sendEvent settledObl.1
      have linked : InitiatesUseCompletedLinks W r a :=
        fun b hb => (earlier b hb).completedInitiate
      obtain ⟨root,stage,stageLt,abs,_⟩ := chain.completed_absorption_origin run reqLtA linked
      exact Or.inr (Or.inr (Or.inl ⟨root,stage,epoch.level,epoch.core,stageLt,abs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,debit,epoch,repl⟩))))))


end DistributedAlgorithms.GHS.Protocol


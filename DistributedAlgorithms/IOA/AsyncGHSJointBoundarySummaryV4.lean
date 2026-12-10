import DistributedAlgorithms.IOA.AsyncGHSJointBoundarySummaryV3

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Master classification of the earliest joint `BoundaryCertificate` failure
`a` (`0 < a ≤ n`) across all five safety components (`upper`,
`completedInitiate`, `staging`, `counts`, `origins`), tightening Component 3
(`staging`) from `∃ a' < a + 1` to exact `a' = a` using `earlier : ∀ b < a,
BoundaryCertificate W r b` (which rules out every `a' < a` across all three
`staging` subcases: rank lag, lighter crossing exit, and same-component
cycle). -/
theorem first_joint_boundary_failure_exact_staging [Fintype Node]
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
       (∃ e tag, FreshConnectStaging W r e tag a ∧
         WinningConnectAt W r e a ∧ (r.stateAt a (.inl (W.source e))).level = tag ∧
         (tag < completedLevels W r a (W.source e) ∨
           (¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
             (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e) (W.source q) ∧
               ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target q) ∧ W.weight q < W.weight e) ∧
             ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
               (candidateWeight (r.stateAt a (.inl (W.source e))).bestWeight ≤
                 candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
                 ChangeRootWeightObstruction W.toLinks r a a) ∧
               ((CompletedJoinGraph W r a).Reachable (W.source e) root ∨
                 ∃ p, PendingJoin W.toLinks (r.stateAt a) p ∧
                   MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source p) (W.target p) ∧
                   (((CompletedJoinGraph W r a).Reachable (W.source e) (W.source p) ∧
                       ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target p) ∧ W.weight p < W.weight e) ∨
                    ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target p) ∧
                       ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.source p))))) ∨
           ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
             ¬ (BranchGraph W (r.stateAt (a+1))).IsAcyclic))) ∨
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
    first_joint_boundary_failure_no_settled_origin run minimum distinct onePort fails
  refine ⟨a,aPos,aLeN,earlier,inTree,?_⟩
  rcases cases with
    drop | lowConn | settled | offWave | offJoin | staging | searchLag | origins
  · exact Or.inl drop
  · exact Or.inr (Or.inl lowConn)
  · exact Or.inr (Or.inr (Or.inl settled))
  · exact Or.inr (Or.inr (Or.inr (Or.inl offWave)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offJoin))))
  · obtain ⟨a',a'Lt,e,tag,fresh,win,levEq,sub⟩ := staging
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a'Lt) with lt | rfl
    · exfalso
      obtain ⟨minExit,tagEq⟩ := (earlier a' lt).staging e tag fresh
      rcases sub with lag | ⟨_,⟨q,qIn,qOut,qLight⟩,_⟩ | ⟨reach,_⟩
      · omega
      · have leQ : W.edgeWeight s(W.source e,W.target e) ≤ W.edgeWeight s(W.source q,W.target q) :=
          minExit.2.2 (W.source q) (W.target q) qIn qOut ((W.adjacent_iff ..).2 ⟨q,rfl,rfl⟩)
        rw [← W.correct_weight e, ← W.correct_weight q] at leQ
        omega
      · exact minExit.2.1 reach
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e,tag,fresh,win,levEq,sub⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl searchLag))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr origins))))))


end DistributedAlgorithms.GHS.Protocol


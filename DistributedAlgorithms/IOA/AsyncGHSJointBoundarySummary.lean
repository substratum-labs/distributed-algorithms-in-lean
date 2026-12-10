import DistributedAlgorithms.IOA.AsyncGHSSearchingLiveSlotReduction
import DistributedAlgorithms.IOA.AsyncGHSWinningStagingBridge
import DistributedAlgorithms.IOA.AsyncGHSOriginsRefinement
import DistributedAlgorithms.IOA.AsyncGHSRoutingProbeCount

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Master classification of the earliest joint `BoundaryCertificate` failure
`a` (`0 < a ≤ n`) across all five safety components (`upper`,
`completedInitiate`, `staging`, `counts`, `origins`), routing every component
through its sharpest currently verified reduction:
1. `upper` → `certified_prefix_rank_upper_failure_has_drop_settled_or_bounded_off_core`;
2. `completedInitiate` → `first_premature_initiate_reduces_to_drop_settled_or_off_core`
   (when `upper` holds at `a`, else covered by Component 1);
3. `staging` → `earliest_unsupported_staging_has_lag_winning_route_or_cycle`;
4. `counts` → `first_probe_count_failure_has_search_installation_or_ready_test`,
   further reduced in the searching-`Initiate` case by
   `searching_initiate_live_slot_requires_lag_or_exception` (leaving only
   strict local level lag or the ready-`Test` branch);
5. `origins` → `first_uncounted_debit_at_joint_boundary_has_drop_settled_or_replacement`. -/
theorem first_joint_boundary_failure_classified [Fintype Node]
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
       (∃ k, k + 1 = a ∧ ∃ i p l f u tail,
         r.events.get? k = some (.internal i (),u) ∧
         (r.stateAt k (.inl i)).inbox = (p,.test l f) :: tail ∧
         (r.stateAt k (.inl i)).core ≠ none ∧
         l ≤ (r.stateAt k (.inl i)).level ∧
         ¬ ProbeMessageInvariant W.toLinks u) ∨
       (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
         (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
         (let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port,W.target debit.port)}
          ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
           ∃ q, W.source q = i ∧ q ≠ debit.port ∧
             ∃ replacement : ParentInstallation W.toLinks r a q,
               cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
               ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                 epoch.requestSend < replacement.installation)))) := by
  obtain ⟨a,aPos,aLeN,failsA,earlier,inTree,joined,pendingCerts,sendCerts⟩ :=
    first_boundary_failure_has_certified_history run minimum distinct onePort fails
  have forestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti inTree
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt aPos)
  refine ⟨k+1,aPos,aLeN,earlier,inTree,?_⟩
  rcases BoundaryCertificate.failure_cases failsA with
    ⟨i,excess⟩ | ⟨p,l,f,mode,t,sent,uncomp⟩ | ⟨e,tag,staging,notSupp⟩ | badCount | ⟨i,debit,noOrig⟩
  · -- Component 1: upper
    rcases certified_prefix_rank_upper_failure_has_drop_settled_or_bounded_off_core
        run distinct onePort minimum earlier excess with
      ⟨z,zk,x,dec⟩ | ⟨_,_,root,absorbed,tag,core,absLt,mk,abs,_⟩ |
      ⟨root,h,j,b,hj,jb,bk,rest⟩
    · exact Or.inl ⟨z,zk.trans (Nat.lt_succ_self k),x,dec⟩
    · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,tag,core,(absLt.trans mk).trans (Nat.lt_succ_self k),abs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,h,j,b,hj,jb,bk.trans (Nat.lt_succ_self k),rest⟩))))
  · -- Component 2: completedInitiate
    by_cases upperOk : (r.stateAt (k+1) (.inl (W.source p))).level ≤ completedLevels W r (k+1) (W.source p)
    · rcases first_premature_initiate_reduces_to_drop_settled_or_off_core
          run distinct onePort sent uncomp forestA earlier upperOk
          (fun b bk => sendCerts b bk.le) joined with
        drop | lowConn | ⟨root,absorbed,absLt,abs⟩ | ⟨_,_,root,absorbed,tag,core,absLt,mk,abs,_⟩ |
        ⟨m,mLt,root,stage,r0,rest⟩
      · exact Or.inl drop
      · exact Or.inr (Or.inl lowConn)
      · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,l,f,absLt,abs⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,tag,core,absLt.trans mk,abs⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLt,l,f,root,stage,r0,rest⟩)))
    · have excess : completedLevels W r (k+1) (W.source p) < (r.stateAt (k+1) (.inl (W.source p))).level :=
        Nat.lt_of_not_ge upperOk
      rcases certified_prefix_rank_upper_failure_has_drop_settled_or_bounded_off_core
          run distinct onePort minimum earlier excess with
        ⟨z,zk,x,dec⟩ | ⟨_,_,root,absorbed,tag,core,absLt,mk,abs,_⟩ |
        ⟨root,h,j,b,hj,jb,bk,rest⟩
      · exact Or.inl ⟨z,zk.trans (Nat.lt_succ_self k),x,dec⟩
      · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,tag,core,(absLt.trans mk).trans (Nat.lt_succ_self k),abs⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,h,j,b,hj,jb,bk.trans (Nat.lt_succ_self k),rest⟩))))
  · -- Component 3: staging
    by_cases upperAll : ∀ v, (r.stateAt (k+1) (.inl v)).level ≤ completedLevels W r (k+1) v
    · by_cases initOk : ∀ p l f mode t, r.events.get? (k+1) = some (.send p (.initiate l f mode),t) →
          (CompletedJoinGraph W r (k+1)).Adj (W.source p) (W.target p)
      · have bounded : ∀ j < k+2, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v := by
          intro j hj v
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
          · exact (earlier j lt).upper v
          · exact upperAll v
        have linked : InitiatesUseCompletedLinks W r (k+2) := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
          · exact (earlier j lt).completedInitiate
          · exact initOk
        obtain ⟨a',a'Lt,⟨e',tag',st',win',lev',cases'⟩,_,_,_,_⟩ :=
          earliest_unsupported_staging_has_lag_winning_route_or_cycle
            run minimum distinct onePort bounded linked ⟨k+1,Nat.lt_succ_self _,e,tag,staging,notSupp⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a',a'Lt,e',tag',st',win',lev',cases'⟩)))))
      · push Not at initOk
        obtain ⟨p,l,f,mode,t,sent,uncomp⟩ := initOk
        rcases first_premature_initiate_reduces_to_drop_settled_or_off_core
            run distinct onePort sent uncomp forestA earlier (upperAll (W.source p))
            (fun b bk => sendCerts b bk.le) joined with
          drop | lowConn | ⟨root,absorbed,absLt,abs⟩ | ⟨_,_,root,absorbed,tag',core,absLt,mk,abs,_⟩ |
          ⟨m,mLt,root,stage,r0,rest⟩
        · exact Or.inl drop
        · exact Or.inr (Or.inl lowConn)
        · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,l,f,absLt,abs⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,tag',core,absLt.trans mk,abs⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLt,l,f,root,stage,r0,rest⟩)))
    · push Not at upperAll
      obtain ⟨v,excess⟩ := upperAll
      rcases certified_prefix_rank_upper_failure_has_drop_settled_or_bounded_off_core
          run distinct onePort minimum earlier excess with
        ⟨z,zk,x,dec⟩ | ⟨_,_,root,absorbed,tag',core,absLt,mk,abs,_⟩ |
        ⟨root,h,j,b,hj,jb,bk,rest⟩
      · exact Or.inl ⟨z,zk.trans (Nat.lt_succ_self k),x,dec⟩
      · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,tag',core,(absLt.trans mk).trans (Nat.lt_succ_self k),abs⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,h,j,b,hj,jb,bk.trans (Nat.lt_succ_self k),rest⟩))))
  · -- Component 4: counts
    have firstBad :=
      first_probe_count_failure_has_search_installation_or_ready_test run distinct onePort
        (fun j jk => forestA.anti (branch_graph_mono W run.2 jk.le))
        (fun j jk => (earlier j jk).completedInitiate)
        (fun j jk => (earlier j jk).counts) badCount
    obtain ⟨k',i,p,pkt,tail,u,kEq,ev,head,cases4⟩ := firstBad
    cases Nat.succ.inj kEq
    rcases cases4 with searchCase | testCase
    · obtain ⟨l,f,rfl,liveSlot⟩ := searchCase
      rcases searching_initiate_live_slot_requires_lag_or_exception
          run distinct onePort minimum earlier forestA ev head with
        drop | lowConn | ⟨root,absorbed,absLt,abs⟩ | ⟨_,_,root,absorbed,tag',core,absLt,mk,abs,_⟩ |
        ⟨m,mLt,root,stage,r0,rest⟩ | ⟨root,h,j,b,hj,jb,bk,rest⟩ | ⟨lag,leIn,leRank⟩
      · exact Or.inl drop
      · exact Or.inr (Or.inl lowConn)
      · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,l,f,absLt,abs⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨root,absorbed,tag',core,absLt.trans mk,abs⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLt,l,f,root,stage,r0,rest⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,h,j,b,hj,jb,bk.trans (Nat.lt_succ_self k),rest⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k,rfl,i,p,l,f,u,tail,ev,head,liveSlot,lag,leIn,leRank⟩))))))
    · obtain ⟨l,f,rfl,hasCore,ready⟩ := testCase
      have postEq : r.stateAt (k+1) = u := by simp only [Path.stateAt,ev]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k,rfl,i,p,l,f,u,tail,ev,head,hasCore,ready,postEq ▸ badCount⟩)))))))
  · -- Component 5: origins
    rcases first_uncounted_debit_at_joint_boundary_has_drop_settled_or_replacement
        run distinct onePort debit noOrig earlier forestA with
      drop | ⟨occ,ep,rest⟩
    · exact Or.inl drop
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,occ,ep,rest⟩)))))))


end DistributedAlgorithms.GHS.Protocol


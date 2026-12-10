import DistributedAlgorithms.IOA.AsyncGHSHaltRemoteFrontierCredit

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A marked nonparent output at installation induces an actual
searching child Report, even when its physical Connect did not
complete until after the installation. -/
theorem SearchingReportSnapshot.child_on_initial_branch
    {p b x m e} (snapshot : SearchingReportSnapshot W r p b x m)
    (run : r.IsExecution (network W.toLinks))
    (owner : W.source e = W.source p) (other : e ≠ p)
    (marked : HasBranch (r.stateAt snapshot.installed.installation) (W.source p) e)
    (earlier : ∀ k < b, BoundaryCertificate W r k) :
    ∃ a < b, ∃ _child : SearchingReportSnapshot W r (W.reverse e) a x m,
      (r.stateAt a (.inl (W.source (W.reverse e)))).level = (r.stateAt b (.inl (W.source p))).level := by
  obtain ⟨send,after,sb,d,db,origin,whose,rfl,_,path⟩ :=
    snapshot.returned.searching_report_initial_child_returns run snapshot.sent snapshot.installed
      snapshot.searching owner other marked (fun k kb => (earlier k kb).counts)
      (fun i k kb => (earlier k kb).origins i)
  obtain ⟨installed,installation,mode⟩ := origin.searching_child_report_installation run
  have beforeReport := (origin.debit.sendBeforeDelivery.trans origin.debit.deliveryBeforeService).trans db
  have returned : ReportReturnPath W.toLinks r (W.source (W.reverse origin.debit.port))
      origin.debit.sentAt x m := by rwa [W.source_reverse]
  refine ⟨origin.debit.sentAt,beforeReport,⟨origin.debit.value,origin.debit.sentState,
    origin.debit.sendEvent,installed,mode,returned⟩,?_⟩
  let epoch := origin.epoch
  obtain ⟨_,_,_,_,exactSend,_,sentLevel⟩ := origin.counted
  have same := congrArg Prod.fst (Option.some.inj (epoch.sendEvent.symm.trans exactSend))
  have physical := (Packet.initiate.inj (PointToPoint.Action.send.inj same).2).1.trans sentLevel
  have atSend := (metadata_preserved_without_installation run sb.le
    (fun j aj jb => snapshot.installed.epoch j (after.trans_le aj) jb)).2.1
  have raw := (inbox_occurrences_erase W.toLinks run (W.target origin.debit.port) epoch.installation).symm
  rw [epoch.installationHead,List.map_cons] at raw
  have next : r.stateAt (epoch.installation+1) = epoch.installedState := by
    simp only [Path.stateAt,epoch.installationEvent]
  have atChild : (r.stateAt (epoch.installation+1) (.inl (W.target origin.debit.port))).level =
      epoch.level := by
    rw [next,service_head_effect run.2 epoch.installationEvent raw,dispatch_initiate_sets_level]
  have childLevel := (metadata_preserved_without_installation run epoch.beforeReport epoch.stable).2.1
  rw [W.source_reverse]
  rw [whose] at physical
  exact childLevel.trans (atChild.trans (physical.trans atSend.symm))

/-- Every edge of the completed path is followed by a real counted
return when the original rank is aligned and the destination is
empty. A remote first completion is covered via its initial Branch
mark even when the installing handler did not yet see it completed. -/
theorem SearchingReportSnapshot.aligned_empty_completed_path_has_pending_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p leaf} (path : CompletedSearchPath W r n p leaf)
    {b x m} (snapshot : SearchingReportSnapshot W r p b x m)
    (aligned : (r.stateAt b (.inl (W.source p))).level = completedLevels W r n (W.source p))
    (observed : m ≤ n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none)
    {q} (ownerExit : W.source q = leaf)
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt n) q := by
  induction path generalizing b with
  | here p =>
    exact snapshot.returned.searching_exit_to_empty_snapshot_requires_pending run distinct snapshot.sent
      snapshot.installed snapshot.searching ownerExit observed empty
      (fun k kn => (certified k kn.le).completedInitiate) crossing
  | @child p e leaf owner other completed rest ih =>
    have reportBefore := snapshot.returned.ordered.trans observed
    have linked k (kb : k < b) := (certified k (kb.le.trans reportBefore)).completedInitiate
    have earlier k (kb : k < b) := certified k (kb.le.trans reportBefore)
    have useChild {a} (child : SearchingReportSnapshot W r (W.reverse e) a x m)
        (sameTag : (r.stateAt a (.inl (W.source (W.reverse e)))).level =
          (r.stateAt b (.inl (W.source p))).level) : PendingJoin W.toLinks (r.stateAt n) q := by
      have sameRank := completedLevels_eq_of_reachable W completed.reachable
      have alignedChild := sameTag.trans aligned
      rw [owner] at sameRank
      refine ih child (alignedChild.trans ?_) ownerExit
      simpa only [W.source_reverse] using sameRank
    have cover (covered : (CompletedJoinGraph W r snapshot.installed.installation).Adj
        (W.source e) (W.target e) ∨ ∃ h, snapshot.AbsorbsOn e h) :
        PendingJoin W.toLinks (r.stateAt n) q := by
      obtain ⟨_,_,child,_,sameTag⟩ := snapshot.child_on_completed_or_absorbed_port
        run distinct onePort owner other covered (forest.anti (branch_graph_mono W run.2 reportBefore))
        linked (fun k kb => (earlier k kb).counts) (fun i k kb => (earlier k kb).origins i)
      exact useChild child sameTag
    by_cases initial : (CompletedJoinGraph W r snapshot.installed.installation).Adj
        (W.source e) (W.target e)
    · exact cover (Or.inl initial)
    obtain ⟨h,hn,fresh,done⟩ := completed_edge_has_first_service onePort completed
    by_cases absorbs : snapshot.AbsorbsOn e h
    · exact cover (Or.inr ⟨h,absorbs⟩)
    have later : snapshot.installed.installation ≤ h := by
      apply Nat.le_of_not_gt
      intro tooSoon
      exact initial (done.elim (fun step => Or.inl ⟨e,rfl,rfl,h,tooSoon,step⟩)
        (fun step => Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,h,tooSoon,step⟩))
    let front : SearchReportFrontier W r n leaf x m :=
      ⟨p,e,b,snapshot,owner,other,rest,h,hn,later,fresh,done,absorbs⟩
    subst leaf
    rcases front.aligned_empty_snapshot_frontier_history run distinct onePort (Reachable.refl _)
      aligned observed forest certified empty crossing with ⟨late,_⟩ | ⟨before,remote,_⟩
    · exact (front.empty_snapshot_rules_out_late_completion run distinct forest linked earlier empty late).elim
    · have marked := front.earlier_remote_was_branch_at_installation run before remote empty
      obtain ⟨_,_,child,sameTag⟩ := snapshot.child_on_initial_branch run owner other marked earlier
      exact useChild child sameTag


end DistributedAlgorithms.GHS.Protocol


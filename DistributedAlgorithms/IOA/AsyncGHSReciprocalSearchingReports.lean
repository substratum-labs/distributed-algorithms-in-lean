import DistributedAlgorithms.IOA.AsyncGHSInitialCompletedSideCoverage
import DistributedAlgorithms.IOA.AsyncGHSWinningReportSearchCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The same latest installation is available at any earlier
observation within its uninterrupted epoch. -/
def ParentInstallation.restrict
    (run : r.IsExecution (network G)) {n b p}
    (installed : ParentInstallation G r n p)
    (earlier : b ≤ n) (after : installed.installation < b) :
    ParentInstallation G r b p := by
  have preserved := metadata_preserved_without_installation run earlier
    (fun j bj jn => installed.epoch j (after.trans_le bj) jn)
  exact {
    installation := installed.installation
    sentAt := installed.sentAt
    mode := installed.mode
    core := installed.core
    sentState := installed.sentState
    delivery := installed.delivery
    deliveryLabels := installed.deliveryLabels
    deliveryBeforeInstallation := installed.deliveryBeforeInstallation
    installedHead := by rw [← preserved.2.1]; exact installed.installedHead
    ordinal := installed.ordinal
    sendBeforeInstallation := installed.sendBeforeInstallation
    installedBeforeObservation := after
    actual := installed.actual
    epoch := fun j first jb => installed.epoch j first (jb.trans_le earlier)
    coreAtObservation := preserved.1.symm.trans installed.coreAtObservation
    sent := by rw [← preserved.2.1]; exact installed.sent
  }

theorem ParentInstallation.completed_parent_link
    {n p} (installed : ParentInstallation W.toLinks r n p)
    (linked : InitiatesUseCompletedLinks W r n) :
    (CompletedJoinGraph W r installed.installation).Adj (W.source p) (W.target p) := by
  have earlier := installed.sendBeforeInstallation
  have joined := linked _ (earlier.trans installed.installedBeforeObservation) _ _ _ _ _ installed.sent
  have atInstall := completed_join_graph_mono W earlier.le joined
  rw [W.source_reverse,W.target_reverse] at atInstall
  exact atInstall.symm

/-- Return paths from two reciprocal searching Reports cover both
sides of their common completed parent cut. An exit still crossing
at or after its own side’s physical Report is pending or has an accepted
probe whose weight reaches the appropriate comparison snapshot. -/
theorem reciprocal_searching_reports_cover_common_completed_cut
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {p q anchor b a k m leftValue rightValue t u}
    (leftReport : r.events.get? b = some (.send p (.report leftValue),t))
    (rightReport : r.events.get? a = some (.send (W.reverse p) (.report rightValue),u))
    (left : ParentInstallation W.toLinks r b p)
    (right : ParentInstallation W.toLinks r a (W.reverse p))
    (leftSearching : left.mode = .searching) (rightSearching : right.mode = .searching)
    (leftAnchor : anchor ≤ left.installation) (rightAnchor : anchor ≤ right.installation)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source p) (W.target p))
    (leftReturn : ReportReturnPath W.toLinks r (W.source p) b (W.source p) k)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q))
    (reportedSide :
      (((CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}).Reachable
        (W.source p) (W.source q) ∧ b ≤ m) ∨
      (((CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}).Reachable
        (W.target p) (W.source q) ∧ a ≤ m))
    (forest : (BranchGraph W (r.stateAt m)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r m)
    (counts : ∀ j < m, ProbeMessageInvariant W.toLinks (r.stateAt j))
    (origins : ∀ actor j, j < m → ChildReportDebit r actor j →
      Nonempty (CountedDebitOrigin W.toLinks r actor j)) :
    PendingJoin W.toLinks (r.stateAt m) q ∨
      ∃ j ≤ m, ∃ e, ∃ _probe : AcceptExchange W.toLinks r j (W.source q) e,
        W.weight e ≤ W.weight q ∧
          (ReportContribution W.toLinks r (W.weight e) (W.source p) k ∨
           ReportContribution W.toLinks r (W.weight e) (W.target p) a) := by
  rcases reportedSide with ⟨near,bm⟩ | ⟨far,am⟩
  · have ownReturn := ReportReturnPath.refl (G := W.toLinks) (r := r) (W.source p) b
    rcases ownReturn.initial_completed_side_exit_has_contribution_or_pending run distinct onePort
      leftReport left leftSearching leftAnchor link near
      (forest.anti (branch_graph_mono W run.2 bm)) linked bm
      (fun j before => counts j (before.trans_le bm))
      (fun actor j before => origins actor j (before.trans_le bm)) crossing with pending | contribution
    · exact Or.inl pending
    · obtain ⟨j,jb,e,probe,bound,arrives⟩ := contribution
      exact Or.inr ⟨j,jb.le.trans bm,e,probe,bound,Or.inl (leftReturn.contribution run arrives)⟩
  · have reverseLink : (CompletedJoinGraph W r anchor).Adj
        (W.source (W.reverse p)) (W.target (W.reverse p)) := by
      simpa only [W.source_reverse,W.target_reverse] using link.symm
    have reverseReach : ((CompletedJoinGraph W r anchor).deleteEdges
        {s(W.source (W.reverse p),W.target (W.reverse p))}).Reachable
        (W.source (W.reverse p)) (W.source q) := by
      rw [W.source_reverse,W.target_reverse,Sym2.eq_swap (a := W.target p)]
      exact far
    have rightReturn := ReportReturnPath.refl (G := W.toLinks) (r := r) (W.source (W.reverse p)) a
    rcases rightReturn.initial_completed_side_exit_has_contribution_or_pending run distinct onePort
      rightReport right rightSearching rightAnchor reverseLink reverseReach
      (forest.anti (branch_graph_mono W run.2 am)) linked am
      (fun j before => counts j (before.trans_le am))
      (fun actor j before => origins actor j (before.trans_le am)) crossing with pending | contribution
    · exact Or.inl pending
    · obtain ⟨j,ja,e,probe,bound,arrives⟩ := contribution
      rw [W.source_reverse] at arrives
      exact Or.inr ⟨j,ja.le.trans am,e,probe,bound,Or.inr arrives⟩

/-- The two actual Reports behind a winning comparison bound the
common completed cut when both latest installations were searching.
A lighter exit observed at or after its side’s physical Report carries
a pending Connect. -/
theorem winning_searching_comparison_covers_common_completed_cut
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {p e k a d m value t u labels}
    (comparison : r.events.get? k = some (.internal (W.source p) (),t))
    (head : inboxOccurrences W.toLinks r (W.source p) k = (d,p,.report value) :: labels)
    (parent : (r.stateAt k (.inl (W.source p))).parent = some p)
    (ready : (r.stateAt k (.inl (W.source p))).phase ≠ .searching)
    (wins : improves (r.stateAt k (.inl (W.source p))).bestWeight value = true)
    (peerSend : r.events.get? a = some (.send (W.reverse p) (.report value),u))
    (matched : WireOccurrenceMatch r (W.reverse p) a d)
    (left : ParentInstallation W.toLinks r k p)
    (right : ParentInstallation W.toLinks r a (W.reverse p))
    (leftSearching : left.mode = .searching) (rightSearching : right.mode = .searching)
    (candidate : candidateWeight (some (W.weight e)) ≤
      candidateWeight (r.stateAt k (.inl (W.source p))).bestWeight)
    (observed : k ≤ m) (forest : (BranchGraph W (r.stateAt m)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r m)
    (counts : ∀ j < m, ProbeMessageInvariant W.toLinks (r.stateAt j))
    (origins : ∀ actor j, j < m → ChildReportDebit r actor j →
      Nonempty (CountedDebitOrigin W.toLinks r actor j)) :
    ∃ b < k, ∃ v state, r.events.get? b = some (.send p (.report v),state) ∧
    min left.installation right.installation ≤ b ∧ a < k ∧
    (CompletedJoinGraph W r (min left.installation right.installation)).Adj (W.source p) (W.target p) ∧
    let cut := (CompletedJoinGraph W r (min left.installation right.installation)).deleteEdges
      {s(W.source p,W.target p)}
    ∀ j ≤ m, ∀ q,
      ((cut.Reachable (W.source p) (W.source q) ∧ b ≤ j) ∨
       (cut.Reachable (W.target p) (W.source q) ∧ a ≤ j)) →
      ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q) →
      W.weight e ≤ W.weight q ∨ PendingJoin W.toLinks (r.stateAt j) q := by
  obtain ⟨dk,v,received,_⟩ :=
    inbox_occurrence_label_is_delivery W.toLinks (head ▸ List.mem_cons_self ..)
  obtain ⟨a',a'd,u',send',matching⟩ := receive_has_wire_occurrence run received
  have exactSend := wire_occurrence_send_unique peerSend send' matched matching
  have ak : a < k := exactSend.symm ▸ (a'd.trans dk)
  have raw := (inbox_occurrences_erase W.toLinks run (W.source p) k).symm
  rw [head,List.map_cons] at raw
  have winner : WinningParentReportAt r (W.source p) k := ⟨p,value,t,_,comparison,raw,parent,ready,wins⟩
  obtain ⟨b,bk,jb,p',leftValue,t',src,sent,path⟩ :=
    winner.searching_epoch_has_prior_report run left leftSearching
  have previousParent := sent_report_uses_parent run sent
  rw [src] at previousParent
  have sameParent := (metadata_preserved_without_installation run bk.le
    (fun j bj jk => left.epoch j (jb.trans_le bj) jk)).2.2
  have samePort : p' = p := Option.some.inj (previousParent.symm.trans (sameParent.symm.trans parent))
  subst p'
  let initial := min left.installation right.installation
  let leftReport := left.restrict run bk.le jb
  have am := ak.le.trans observed
  have commonLink : (CompletedJoinGraph W r initial).Adj (W.source p) (W.target p) := by
    change (CompletedJoinGraph W r (min left.installation right.installation)).Adj
      (W.source p) (W.target p)
    rcases le_total left.installation right.installation with earlier | earlier
    · rw [min_eq_left earlier]
      exact left.completed_parent_link (fun j jk => linked j (jk.trans_le observed))
    · rw [min_eq_right earlier]
      have edge := right.completed_parent_link (fun j ja => linked j (ja.trans_le am))
      rw [W.source_reverse,W.target_reverse] at edge
      exact edge.symm
  refine ⟨b,bk,leftValue,t',sent,(min_le_left ..).trans jb.le,ak,commonLink,?_⟩
  intro cut j jm q reportedSide crossing
  rcases reciprocal_searching_reports_cover_common_completed_cut run distinct onePort
    sent peerSend leftReport right leftSearching rightSearching
    (min_le_left ..) (min_le_right ..) commonLink path crossing reportedSide
    (forest.anti (branch_graph_mono W run.2 jm))
    (fun h hj => linked h (hj.trans_le jm))
    (fun h hj => counts h (hj.trans_le jm))
    (fun actor h hj => origins actor h (hj.trans_le jm)) with pending | contribution
  · exact Or.inr pending
  · obtain ⟨_,_,probe,_,weight,leftContribution | rightContribution⟩ := contribution
    · have chosen := WithTop.coe_le_coe.mp (candidate.trans (leftContribution.minimum_le run))
      exact Or.inl (chosen.trans weight)
    · have exactValue := (sent_report_has_ready_minimum run peerSend).1
      rw [W.source_reverse] at exactValue
      have compared := (improves_iff_lt ..).mp wins
      rw [← exactValue] at compared
      have chosen := WithTop.coe_le_coe.mp
        (candidate.trans (compared.le.trans (rightContribution.minimum_le run)))
      exact Or.inl (chosen.trans weight)


end DistributedAlgorithms.GHS.Protocol


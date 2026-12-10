import DistributedAlgorithms.IOA.AsyncGHSReciprocalSearchingReports
import DistributedAlgorithms.IOA.AsyncGHSCompletedBoundaryDuringAbsorption
import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- If a certified rank-retaining join swallows a boundary port,
the joining link is no heavier than that port. The latter was on
the lower fragment's cut just before it was absorbed. -/
theorem retained_rank_attachment_weight_le_swallowed_port
    {h root e p}
    (complete : JoinCompletedAt W.toLinks r e h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (step : CompletedJoinGraph W r (h+1) = CompletedJoinGraph W r h ⊔ edge (W.source e) (W.target e))
    (certified : CompletedJoinCertificate W r h e)
    (sameLevel : completedLevels W r (h+1) root = completedLevels W r h root)
    (sourceInside : (CompletedJoinGraph W r h).Reachable root (W.source p))
    (targetOutside : ¬ (CompletedJoinGraph W r h).Reachable root (W.target p))
    (targetJoins : (CompletedJoinGraph W r (h+1)).Reachable root (W.target p)) :
    W.weight e ≤ W.weight p := by
  have crossed := across_single_edge (step ▸ targetJoins) targetOutside
  have added : (CompletedJoinGraph W r (h+1)).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,h,Nat.lt_succ_self h,complete⟩
  have rootToV : (CompletedJoinGraph W r (h+1)).Reachable root (W.target e) :=
    crossed.elim
      (fun route => (route.1.mono (completed_join_graph_mono W (Nat.le_succ h))).trans added.reachable)
      (fun route => route.1.mono (completed_join_graph_mono W (Nat.le_succ h)))
  have atV := (completedLevels_eq_of_reachable W rootToV).symm
  have cannotBoth (src : completedLevels W r h root ≤ completedLevels W r h (W.source e))
      (dst : completedLevels W r h root ≤ completedLevels W r h (W.target e)) : False := by
    have grown := successor_le_completedLevel_at_fresh_join W complete fresh src dst
    rw [atV,sameLevel] at grown
    exact (Nat.not_succ_le_self _) grown
  have networkEdge : W.graph.Adj (W.source p) (W.target p) := (W.adjacent_iff ..).2 ⟨p,rfl,rfl⟩
  obtain ⟨left,right⟩ := certified
  rcases crossed with ⟨rootAtU,donorToTarget⟩ | ⟨rootAtV,donorToTarget⟩
  · have losing : completedLevels W r h (W.target e) < completedLevels W r h (W.source e) :=
      lt_of_not_ge (fun higher => cannotBoth (completedLevels_eq_of_reachable W rootAtU).le
        ((completedLevels_eq_of_reachable W rootAtU).le.trans higher))
    have donorOutside : ¬ (CompletedJoinGraph W r h).Reachable (W.target e) (W.source p) :=
      fun wrong => targetOutside (sourceInside.trans (wrong.symm.trans donorToTarget))
    have bound := (right losing.le).2.2 (W.target p) (W.source p) donorToTarget donorOutside
      networkEdge.symm
    simpa only [W.correct_weight,Sym2.eq_swap (a := W.target e),Sym2.eq_swap (a := W.target p)] using bound
  · have losing : completedLevels W r h (W.source e) < completedLevels W r h (W.target e) :=
      lt_of_not_ge (fun higher => cannotBoth ((completedLevels_eq_of_reachable W rootAtV).le.trans higher)
        (completedLevels_eq_of_reachable W rootAtV).le)
    have donorOutside : ¬ (CompletedJoinGraph W r h).Reachable (W.source e) (W.source p) :=
      fun wrong => targetOutside (sourceInside.trans (wrong.symm.trans donorToTarget))
    have bound := (left losing.le).2.2 (W.target p) (W.source p) donorToTarget donorOutside
      networkEdge.symm
    simpa only [W.correct_weight,Sym2.eq_swap (a := W.target p)] using bound

/-- At a fixed logical rank, a later lighter exit exposes a historical
lighter edge. If the two Reports already provided coverage when that
edge was still crossing, the edge has a pending Connect. Otherwise its
first swallowing completion precedes the coverage cutoff for that port. -/
theorem later_lighter_exit_localizes_to_pending_or_earlier_completion
    {anchor m root limit q} {cutoff : Port → Nat} (ordered : anchor ≤ m)
    (coverageTimes : ∀ e, (CompletedJoinGraph W r anchor).Reachable root (W.source e) →
      anchor ≤ cutoff e ∧ cutoff e ≤ m)
    (sameLevel : completedLevels W r m root = completedLevels W r anchor root)
    (certified : ∀ h, anchor ≤ h → h < m → ∀ e, JoinCompletedAt W.toLinks r e h →
      ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r h e)
    (covered : ∀ e h, cutoff e ≤ h → h ≤ m →
      (CompletedJoinGraph W r anchor).Reachable root (W.source e) →
      ¬ (CompletedJoinGraph W r h).Reachable (W.source e) (W.target e) →
      limit ≤ W.weight e ∨ PendingJoin W.toLinks (r.stateAt h) e)
    (sourceInside : (CompletedJoinGraph W r m).Reachable root (W.source q))
    (targetOutside : ¬ (CompletedJoinGraph W r m).Reachable root (W.target q))
    (lighter : W.weight q < limit) :
    ∃ p, (CompletedJoinGraph W r anchor).Reachable root (W.source p) ∧
      ¬ (CompletedJoinGraph W r anchor).Reachable root (W.target p) ∧
      W.weight p < limit ∧
      ((∃ h, cutoff p ≤ h ∧ h ≤ m ∧
        ¬ (CompletedJoinGraph W r h).Reachable root (W.target p) ∧
        (h = m ∨ (CompletedJoinGraph W r (h+1)).Reachable root (W.target p)) ∧
        PendingJoin W.toLinks (r.stateAt h) p) ∨
       ∃ h, anchor ≤ h ∧ h < cutoff p ∧
        (∀ j, anchor ≤ j → j ≤ h → ¬ (CompletedJoinGraph W r j).Reachable root (W.target p)) ∧
        (CompletedJoinGraph W r (h+1)).Reachable root (W.target p) ∧
        ∃ e, JoinCompletedAt W.toLinks r e h ∧
          ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) ∧
          W.weight e ≤ W.weight p) := by
  classical
  obtain ⟨p,oldSource,oldOutside,pLight⟩ :=
    lighter_completed_exit_has_historical_witness ordered sameLevel certified sourceInside targetOutside lighter
  obtain ⟨anchorBefore,cutoffBefore⟩ := coverageTimes p oldSource
  refine ⟨p,oldSource,oldOutside,pLight,?_⟩
  have pendingAt {h} (ch : cutoff p ≤ h) (hm : h ≤ m)
      (outside : ¬ (CompletedJoinGraph W r h).Reachable root (W.target p)) :
      PendingJoin W.toLinks (r.stateAt h) p := by
    have atH := oldSource.mono (completed_join_graph_mono W (anchorBefore.trans ch))
    have separated : ¬ (CompletedJoinGraph W r h).Reachable (W.source p) (W.target p) :=
      fun reach => outside (atH.trans reach)
    exact (covered p h ch hm oldSource separated).resolve_left (Nat.not_le_of_gt pLight)
  by_cases recent : (CompletedJoinGraph W r m).Reachable root (W.target p)
  · let enters := fun h => anchor ≤ h ∧ (CompletedJoinGraph W r h).Reachable root (W.target p)
    have existsEntry : ∃ h, enters h := ⟨m,ordered,recent⟩
    have chosen := Nat.find_spec existsEntry
    have byM := Nat.find_min' existsEntry (show enters m from ⟨ordered,recent⟩)
    have after : anchor < Nat.find existsEntry :=
      lt_of_le_of_ne chosen.1 (fun eq => oldOutside (eq.symm ▸ chosen.2))
    obtain ⟨h,stamp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt after))
    have fromAnchor : anchor ≤ h := by omega
    have first : ∀ j, anchor ≤ j → j ≤ h →
        ¬ (CompletedJoinGraph W r j).Reachable root (W.target p) := by
      intro j aj jh joined
      have before : j < Nat.find existsEntry := by omega
      exact Nat.find_min existsEntry before ⟨aj,joined⟩
    have stillOutside := first h fromAnchor le_rfl
    have hm : h+1 ≤ m := by omega
    have afterJoin : (CompletedJoinGraph W r (h+1)).Reachable root (W.target p) := by
      have atEntry := chosen.2
      change (CompletedJoinGraph W r (Nat.find existsEntry)).Reachable root (W.target p) at atEntry
      rw [stamp] at atEntry
      exact atEntry
    rcases lt_or_ge h (cutoff p) with early | later
    · refine Or.inr ⟨h,fromAnchor,early,first,afterJoin,?_⟩
      rcases completed_join_graph_step W (r := r) (n := h) with same | ⟨e,done,fresh,step⟩
      · exact (stillOutside (same ▸ (afterJoin))).elim
      · have atH : completedLevels W r h root = completedLevels W r anchor root :=
          le_antisymm ((completedLevels_mono W ((Nat.le_succ h).trans hm) root).trans sameLevel.le)
            (completedLevels_mono W fromAnchor root)
        have atNext : completedLevels W r (h+1) root = completedLevels W r anchor root :=
          le_antisymm ((completedLevels_mono W hm root).trans sameLevel.le)
            (completedLevels_mono W (fromAnchor.trans (Nat.le_succ h)) root)
        exact ⟨e,done,fresh,retained_rank_attachment_weight_le_swallowed_port done fresh step
          (certified h fromAnchor hm e done fresh) (atNext.trans atH.symm)
          (oldSource.mono (completed_join_graph_mono W fromAnchor)) stillOutside afterJoin⟩
    · have hm : h ≤ m := by omega
      exact Or.inl ⟨h,later,hm,stillOutside,Or.inr afterJoin,pendingAt later hm stillOutside⟩
  · exact Or.inl ⟨m,cutoffBefore,le_rfl,recent,Or.inl rfl,pendingAt cutoffBefore le_rfl recent⟩

/-- Localize a lighter exit using the actual Report send of its side of
the old cut. A surviving old exit is pending at observation, or at the
last instant before entry. An earlier entry has a joining-edge witness. -/
theorem winning_searching_comparison_localizes_lighter_exit [DecidableEq Node]
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {p e q k a d m value t u labels}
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
      Nonempty (CountedDebitOrigin W.toLinks r actor j))
    (sameLevel : completedLevels W r m (W.source p) =
      completedLevels W r (min left.installation right.installation) (W.source p))
    (certified : ∀ h, min left.installation right.installation ≤ h → h < m →
      ∀ g, JoinCompletedAt W.toLinks r g h →
      ¬ (CompletedJoinGraph W r h).Adj (W.source g) (W.target g) →
      CompletedJoinCertificate W r h g)
    (sourceInside : (CompletedJoinGraph W r m).Reachable (W.source p) (W.source q))
    (targetOutside : ¬ (CompletedJoinGraph W r m).Reachable (W.source p) (W.target q))
    (lighter : W.weight q < W.weight e) :
    ∃ b < k, ∃ v state, r.events.get? b = some (.send p (.report v),state) ∧
    ∃ g, let anchor := min left.installation right.installation
    let cut := (CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}
    (CompletedJoinGraph W r anchor).Reachable (W.source p) (W.source g) ∧
    ¬ (CompletedJoinGraph W r anchor).Reachable (W.source p) (W.target g) ∧
    W.weight g < W.weight e ∧
    ((∃ h ≤ m, ((cut.Reachable (W.source p) (W.source g) ∧ b ≤ h) ∨
        (cut.Reachable (W.target p) (W.source g) ∧ a ≤ h)) ∧
        ¬ (CompletedJoinGraph W r h).Reachable (W.source p) (W.target g) ∧
        (h = m ∨ (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target g)) ∧
        PendingJoin W.toLinks (r.stateAt h) g) ∨
     ∃ h, anchor ≤ h ∧
        ((cut.Reachable (W.source p) (W.source g) ∧ h < b) ∨
         (cut.Reachable (W.target p) (W.source g) ∧ h < a)) ∧
        (∀ j, anchor ≤ j → j ≤ h →
          ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.target g)) ∧
        (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target g) ∧
        ∃ f, JoinCompletedAt W.toLinks r f h ∧
          ¬ (CompletedJoinGraph W r h).Adj (W.source f) (W.target f) ∧
          W.weight f ≤ W.weight g) := by
  classical
  obtain ⟨b,bk,v,state,sent,anchorB,ak,link,covered⟩ :=
    winning_searching_comparison_covers_common_completed_cut run distinct onePort
      comparison head parent ready wins peerSend matched left right leftSearching
      rightSearching candidate observed forest linked counts origins
  let anchor := min left.installation right.installation
  let cut := (CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}
  let cutoff := fun g => if cut.Reachable (W.source p) (W.source g) then b else a
  have anchorA : anchor ≤ a := (min_le_right ..).trans right.installedBeforeObservation.le
  have anchorM := anchorB.trans (bk.le.trans observed)
  have anchorForest := (forest.anti (branch_graph_mono W run.2 anchorM)).anti
    (completed_join_graph_le_branch W run anchor)
  have side {g} (inside : (CompletedJoinGraph W r anchor).Reachable (W.source p) (W.source g)) :
      cut.Reachable (W.source p) (W.source g) ∨ cut.Reachable (W.target p) (W.source g) :=
    completed_parent_cut_sides anchorForest link inside
  have range (g) : anchor ≤ cutoff g ∧ cutoff g ≤ m := by
    by_cases near : cut.Reachable (W.source p) (W.source g)
    · simp only [cutoff, ite_eq_left near]
      exact ⟨anchorB,bk.le.trans observed⟩
    · simp only [cutoff, ite_eq_right near]
      exact ⟨anchorA,ak.le.trans observed⟩
  have cover (g h) (after : cutoff g ≤ h) (hm : h ≤ m)
      (inside : (CompletedJoinGraph W r anchor).Reachable (W.source p) (W.source g))
      (crossing : ¬ (CompletedJoinGraph W r h).Reachable (W.source g) (W.target g)) :
      W.weight e ≤ W.weight g ∨ PendingJoin W.toLinks (r.stateAt h) g := by
    apply covered h hm g _ crossing
    by_cases near : cut.Reachable (W.source p) (W.source g)
    · exact Or.inl ⟨near,by simpa [cutoff,near] using after⟩
    · exact Or.inr ⟨(side inside).resolve_left near,by simpa [cutoff,near] using after⟩
  obtain ⟨g,inside,outside,light,localized⟩ :=
    later_lighter_exit_localizes_to_pending_or_earlier_completion anchorM
      (fun g _ => range g) sameLevel certified cover sourceInside targetOutside lighter
  refine ⟨b,bk,v,state,sent,g,inside,outside,light,?_⟩
  rcases localized with ⟨h,after,hm,stillOutside,observedOrEnters,pending⟩ |
    ⟨h,fromAnchor,early,first,entered,f,done,fresh,weight⟩
  · refine Or.inl ⟨h,hm,?_,stillOutside,observedOrEnters,pending⟩
    by_cases near : cut.Reachable (W.source p) (W.source g)
    · exact Or.inl ⟨near,by simpa [cutoff,near] using after⟩
    · exact Or.inr ⟨(side inside).resolve_left near,by simpa [cutoff,near] using after⟩
  · refine Or.inr ⟨h,fromAnchor,?_,first,entered,f,done,fresh,weight⟩
    by_cases near : cut.Reachable (W.source p) (W.source g)
    · exact Or.inl ⟨near,by simpa [cutoff,near] using early⟩
    · exact Or.inr ⟨(side inside).resolve_left near,by simpa [cutoff,near] using early⟩


end DistributedAlgorithms.GHS.Protocol


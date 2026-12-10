import DistributedAlgorithms.IOA.AsyncGHSPhysicalRankOrigin
import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchPaths

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Every physical successor announcement either handles the first Connect
completion on its link, or follows the first completion in the reciprocal
direction. That earlier service was a strict absorption or announced the
same rank, unless some earlier installed level decreased. -/
theorem CoreAnnouncementAt.fresh_or_reciprocal_rank_origin
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n j p level} (jn : j < n)
    (announcement : CoreAnnouncementAt W.toLinks r p j level)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) :
    (¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p)) ∨
    (∃ h < j, ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) ∧
      (CoreAnnouncementAt W.toLinks r (W.reverse p) h level ∨
        ∃ tag t tail, r.events.get? h = some (.internal (W.target p) (), t) ∧
          (r.stateAt h (.inl (W.target p))).inbox = (W.reverse p, .connect tag) :: tail ∧
          tag < (wake (W.incident (W.target p)) W.weight
            {r.stateAt h (.inl (W.target p)) with inbox := tail}).level)) ∨
    (∃ h < n, ∃ i, (r.stateAt (h+1) (.inl i)).level < (r.stateAt h (.inl i)).level) := by
  classical
  by_cases fresh : (CompletedJoinGraph W r j).Adj (W.source p) (W.target p)
  · obtain ⟨h, hj, first, earlier | earlier⟩ := completed_edge_has_first_service onePort fresh
    · obtain ⟨tag, t, tail, event, head, complete⟩ := earlier
      let woken := wake (W.incident (W.target p)) W.weight
        {r.stateAt h (.inl (W.target p)) with inbox := tail}
      by_cases lower : tag < woken.level
      · exact Or.inr (Or.inl ⟨h, hj, first, Or.inr ⟨tag, t, tail, event, head, lower⟩⟩)
      · have marked : woken.status (W.reverse p) ≠ .basic := complete.resolve_left lower
        have earlierAnnouncement :
            CoreAnnouncementAt W.toLinks r (W.reverse p) h (woken.level+1) := by
          have peer : W.toLinks.source (W.reverse p) = W.target p := W.source_reverse p
          have localEq : (r.stateAt h (.inl (W.toLinks.source (W.reverse p))) : State Port) =
              r.stateAt h (.inl (W.target p)) :=
            congrArg (fun i : Node => (r.stateAt h (.inl i) : State Port)) peer
          refine ⟨tag, tail, t, ?_, ?_, ?_⟩
          · rwa [peer]
          · rwa [localEq]
          · simp only [localEq, peer]
            exact ⟨marked, Nat.le_of_not_gt lower, rfl⟩
        by_cases same : level = woken.level+1
        · rw [← same] at earlierAnnouncement
          exact Or.inr (Or.inl ⟨h, hj, first, Or.inl earlierAnnouncement⟩)
        · exact Or.inr (Or.inr (unequal_reciprocal_announcements_require_level_drop W run distinct onePort
            announcement earlierAnnouncement jn (hj.trans jn) same forest linked))
    · obtain ⟨tag, t, tail, event, head, complete⟩ := earlier
      have old : ConnectCompletedAt W.toLinks r (W.source p) p tag h := by
        simpa only [W.toLinks.target_reverse, W.toLinks.reverse_reverse] using
          (show ConnectCompletedAt W.toLinks r (W.target (W.reverse p)) (W.reverse (W.reverse p)) tag h
            from ⟨t, tail, event, head, complete⟩)
      obtain ⟨u, rest, oldEvent, oldHead, oldDone⟩ := old
      obtain ⟨_, _, _, newEvent, newHead, marked, _, _⟩ := announcement
      exact (hj.ne (completed_connect_index_unique run oldEvent oldHead oldDone newEvent newHead
        (Or.inr marked))).elim
  · exact Or.inl fresh


end DistributedAlgorithms.GHS.Protocol


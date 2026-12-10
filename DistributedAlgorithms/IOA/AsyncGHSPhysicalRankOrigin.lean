import DistributedAlgorithms.IOA.AsyncGHSCompletedRankOrigin
import DistributedAlgorithms.IOA.AsyncGHSProbeOverlapRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- At a fresh physical successor announcement, the incoming certified
Connect either creates the announced logical rank, finds a receiver whose
installed level lags its logical rank, or has an over-high physical tag
whose earlier routing exposes a level drop or an inherited probe. -/
theorem CoreAnnouncementAt.fresh_rank_origin_or_lag_or_stale_probe
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n j p level} (jn : j < n)
    (announcement : CoreAnnouncementAt W.toLinks r p j level)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (counts : ∀ k ≤ j, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    ∃ cert : CertifiedOverlapConnect W r (W.reverse p) j,
      (CompletedRankOrigin W r (W.reverse p) j level) ∨
      ((r.stateAt j (.inl (W.source p))).level < completedLevels W r j (W.source p)) ∨
      (∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse p) cert.tag stage j) := by
  obtain ⟨tag, tail, t, event, head, marked, ready, announced⟩ := announcement
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.source p)) (w := W.weight)
    (s := {r.stateAt j (.inl (W.source p)) with inbox := tail})
    (fun asleep => coreless_level_invariant.stateAt run j _
      (sleeping_core_invariant.stateAt run j _ asleep))
  rw [wakeLevel] at ready announced
  let e := W.reverse p
  have receiver : W.target e = W.source p := W.target_reverse p
  have back : W.reverse e = p := W.reverse_reverse p
  have notCompleted : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) := by
    intro edge
    have reversed : (CompletedJoinGraph W r j).Adj (W.target p) (W.source p) := by
      simpa only [e, W.source_reverse, W.target_reverse] using edge
    exact fresh reversed.symm
  have done : JoinCompletedAt W.toLinks r e j := by
    refine ⟨tag, ?_⟩
    simpa only [e, W.toLinks.target_reverse, W.toLinks.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source p) p tag j from
        ⟨t, tail, event, head, Or.inr marked⟩)
  obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort jn done notCompleted forest earlier
  have certHead := cert.head
  change (r.stateAt j (.inl (W.target e))).inbox = (W.reverse e, .connect cert.tag) :: cert.tail at certHead
  rw [receiver, back] at certHead
  have sameTag : tag = cert.tag := Packet.connect.inj
    (Prod.mk.inj (List.cons.inj (head.symm.trans certHead)).1).2
  refine ⟨cert, ?_⟩
  by_cases high : (r.stateAt j (.inl (W.source p))).level < cert.tag
  · have tooHigh : (r.stateAt j (.inl (W.target e))).level < cert.tag := by
      rwa [receiver]
    obtain ⟨stage, before, _, _, _, _, obstruction⟩ :=
      cert.tag_exceeds_receiver_level_has_prior_obstruction run distinct onePort done notCompleted
        (forest.anti (branch_graph_mono W run.2 jn.le)) (fun k kj => (earlier k (kj.trans jn)).completedInitiate)
        counts tooHigh
    exact Or.inr (Or.inr ⟨stage, before, obstruction⟩)
  · rw [sameTag] at ready
    have installedTag := le_antisymm ready (Nat.le_of_not_gt high)
    have bound := (earlier j jn).upper (W.source p)
    rcases lt_or_eq_of_le bound with lag | exactRank
    · exact Or.inr (Or.inl lag)
    · have sides : completedLevels W r j (W.source e) = completedLevels W r j (W.target e) := by
        rw [← cert.serviceRank, receiver, ← exactRank, installedTag]
      have rankEq : level = completedLevels W r j (W.source e) + 1 :=
        announced.trans (congrArg (· + 1) (installedTag.trans cert.serviceRank))
      exact Or.inl ⟨done, notCompleted, sides, rankEq⟩

/-- If two physical announcements have certified equal-merge origins and
their component still has that rank, they name the same oriented port
and occur at the same receiver service. -/
theorem completed_rank_origin_preserves_unique_announcement
    (run : r.IsExecution (network W.toLinks)) {n i p q a b level}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (rank : completedLevels W r n i = level)
    (first : CompletedRankOrigin W r (W.reverse p) a level) (an : a < n)
    (second : CompletedRankOrigin W r (W.reverse q) b level) (bn : b < n)
    (onFirst : (CompletedJoinGraph W r n).Reachable i (W.source p))
    (onSecond : (CompletedJoinGraph W r n).Reachable i (W.source q)) :
    a = b ∧ p = q := by
  have attached (p : Port) (path : (CompletedJoinGraph W r n).Reachable i (W.source p))
      {a} (prior : a < n) (origin : CompletedRankOrigin W r (W.reverse p) a level) :
      (CompletedJoinGraph W r n).Reachable i (W.source (W.reverse p)) := by
    have edge := origin.edge_after prior
    rw [W.target_reverse] at edge
    exact path.trans edge.symm.reachable
  obtain ⟨time, port⟩ := completed_rank_origin_unique run forest rank first an second bn
    (attached p onFirst an first) (attached q onSecond bn second)
  exact ⟨time, by simpa only [W.reverse_reverse] using congrArg W.reverse port⟩

/-- Two distinct named fresh announcements at the same observed logical
rank force an exception at one of their actual receiver services. -/
theorem different_fresh_core_names_at_completed_rank_require_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p q a b level}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ j < n, BoundaryCertificate W r j)
    (rank : completedLevels W r n i = level)
    (an : a < n) (bn : b < n)
    (first : CoreAnnouncementAt W.toLinks r p a level)
    (second : CoreAnnouncementAt W.toLinks r q b level)
    (firstFresh : ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p))
    (secondFresh : ¬ (CompletedJoinGraph W r b).Adj (W.source q) (W.target q))
    (onFirst : (CompletedJoinGraph W r n).Reachable i (W.source p))
    (onSecond : (CompletedJoinGraph W r n).Reachable i (W.source q))
    (different : W.weight p ≠ W.weight q) :
    ∃ j e, ((j = a ∧ e = p) ∨ (j = b ∧ e = q)) ∧
      ((r.stateAt j (.inl (W.source e))).level < completedLevels W r j (W.source e) ∨
        ∃ cert : CertifiedOverlapConnect W r (W.reverse e) j, ∃ stage < cert.sendAt,
          JoinLevelObstruction W.toLinks r (W.reverse e) cert.tag stage j) := by
  obtain ⟨firstConnect, firstResult⟩ := CoreAnnouncementAt.fresh_rank_origin_or_lag_or_stale_probe
    run distinct onePort an first firstFresh forest earlier (fun k ka => (earlier k (ka.trans_lt an)).counts)
  obtain ⟨secondConnect, secondResult⟩ := CoreAnnouncementAt.fresh_rank_origin_or_lag_or_stale_probe
    run distinct onePort bn second secondFresh forest earlier (fun k kb => (earlier k (kb.trans_lt bn)).counts)
  rcases firstResult with firstOrigin | lag | stale
  · rcases secondResult with secondOrigin | lag | stale
    · have same := completed_rank_origin_preserves_unique_announcement run forest rank firstOrigin an
        secondOrigin bn onFirst onSecond
      exact (different (congrArg W.weight same.2)).elim
    · exact ⟨b, q, Or.inr ⟨rfl, rfl⟩, Or.inl lag⟩
    · exact ⟨b, q, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨secondConnect, stale⟩⟩
  · exact ⟨a, p, Or.inl ⟨rfl, rfl⟩, Or.inl lag⟩
  · exact ⟨a, p, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨firstConnect, stale⟩⟩


end DistributedAlgorithms.GHS.Protocol


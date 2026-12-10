import DistributedAlgorithms.IOA.AsyncGHSHighInitiateThreshold
import DistributedAlgorithms.IOA.AsyncGHSCurrentRankParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- After a strict completed join with unchanged recipient rank, the
old receiving component supplies the logical core for the donor endpoint.
The joining edge is the endpoint's canonical parent toward that core. -/
theorem retained_recipient_core_orients_donor_endpoint
    {e h b}
    (first : JoinCompletedAt W.toLinks r e h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (before : h < b)
    (strict : completedLevels W r h (W.source e) < completedLevels W r h (W.target e))
    (retained : completedLevels W r b (W.target e) = completedLevels W r h (W.target e))
    (forest : (CompletedJoinGraph W r b).IsAcyclic) :
    ∃ core born, LogicalParticipationCore W r h (W.target e) core born ∧
      LogicalParticipationCore W r b (W.source e) core born ∧
      logicalCoreChild (CompletedJoinGraph W r b) (W.source core) (W.target core) (W.target e) (W.source e) ∧
      W.source e ≠ W.source core ∧ W.source e ≠ W.target core := by
  classical
  obtain ⟨core,born,earlier⟩ := positive_rank_has_logical_participation_core (Nat.zero_lt_of_lt strict)
  let H := CompletedJoinGraph W r b
  let old := CompletedJoinGraph W r h
  have prior : old ≤ H := completed_join_graph_mono W before.le
  have attach : H.Adj (W.source e) (W.target e) := Or.inl ⟨e,rfl,rfl,h,before,first⟩
  have edge : old.Adj (W.source core) (W.target core) := earlier.origin.edge_after earlier.earlier
  have coreAndJoin : s(W.source core,W.target core) ≠ s(W.source e,W.target e) := by
    intro equal
    exact fresh (adj_congr_of_sym2 old equal |>.mp edge)
  have atDonor : LogicalParticipationCore W r b (W.source e) core born := by
    have same := (completedLevels_eq_of_reachable W attach.reachable).trans retained
    exact ⟨earlier.earlier.trans before,same.symm ▸ earlier.origin,
      attach.reachable.trans (earlier.attached.mono prior)⟩
  have lowerSource : W.source e ≠ W.source core := by
    intro equal
    exact strict.ne (completedLevels_eq_of_reachable W
      (show old.Reachable (W.source e) (W.target e) from equal.symm ▸ earlier.attached.symm))
  have lowerTarget : W.source e ≠ W.target core := by
    intro equal
    exact strict.ne (completedLevels_eq_of_reachable W
      (show old.Reachable (W.source e) (W.target e) from
        equal.symm ▸ (earlier.attached.trans edge.reachable).symm))
  refine ⟨core,born,earlier,atDonor,?_,lowerSource,lowerTarget⟩
  let cut := H.deleteEdges {s(W.source core,W.target core)}
  let oldCut := old.deleteEdges {s(W.source core,W.target core)}
  have stillAdjacent : cut.Adj (W.target e) (W.source e) := by
    refine deleteEdges_adj.mpr ⟨attach.symm,?_⟩
    simpa only [Set.mem_singleton_iff, Sym2.eq_swap] using coreAndJoin.symm
  have transfer : oldCut ≤ cut.deleteEdges {s(W.target e,W.source e)} := by
    intro u v adjacent
    obtain ⟨original,kept⟩ := deleteEdges_adj.mp adjacent
    refine deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨prior original,kept⟩,?_⟩
    intro removed
    have equal : s(u,v) = s(W.target e,W.source e) := removed
    exact fresh (adj_congr_of_sym2 old equal |>.mp original).symm
  have orient {root} (path : oldCut.Reachable root (W.target e)) :
      rootedChild cut root (W.target e) (W.source e) :=
    (rootedChild_iff_source_reachable_without_edge (forest.anti (deleteEdges_le _)) stillAdjacent).mpr
      (path.mono transfer)
  rcases (earlier.split_at_core (forest.anti prior)).1 with left | right
  · exact Or.inl (orient left)
  · exact Or.inr (orient right)

/-- In the strict-absorption branch of a high Initiate, the necessary
off-link threshold installation is incompatible with either normal
parent orientation. It exposes an earlier physical parent exception. -/
theorem high_initiate_requires_prior_drop_or_parent_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f m tail}
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k)
    (high : completedLevels W r n i < l) :
    (∃ z < n, ∃ x, (r.stateAt (z+1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
      ∃ b q core mode u rest,
        b < n ∧ q ≠ W.reverse p ∧
        r.events.get? b = some (.internal (W.target p) (),u) ∧
        (r.stateAt b (.inl (W.target p))).inbox =
          (q,.initiate (completedLevels W r n i) core mode) :: rest ∧
        (CoreRankOriginException W r (b+1) core (completedLevels W r n i) ∨
          ∃ root stage first, first < stage ∧ stage < b ∧ W.weight root ≠ core ∧
            JoinCompletedAt W.toLinks r root first ∧
            ¬ (CompletedJoinGraph W r first).Adj (W.source root) (W.target root) ∧
            ((mode = .settled ∧ Nonempty (SettledAbsorption W.toLinks r root stage (completedLevels W r n i) core)) ∨
              (mode = .searching ∧ ∃ last, stage < last ∧ last < b ∧
                SearchingWaveRoot W r root stage (completedLevels W r n i) core last)) ∧
            (completedLevels W r (first+1) (W.source root) < completedLevels W r b (W.source root) ∨
              ∃ cert : CertifiedOverlapConnect W r root first, ∃ z < cert.sendAt,
                JoinLevelObstruction W.toLinks r root cert.tag z first)) := by
  let e := W.reverse p
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have dst : W.target e = i := (W.target_reverse p).trans owner
  have src : W.source e = W.target p := W.source_reverse p
  obtain ⟨h,j,tag,hj,jn,_,retained,lowerRank,_,cert,_,lag | offLink⟩ :=
    high_initiate_requires_lag_and_drop_or_off_link_installation run distinct onePort head forest earlier high
  · exact Or.inl lag.2
  obtain ⟨_,_,b,q,core,mode,u,rest,strict,_,hb,bj,other,_,event,front,_,_⟩ := offLink
  have bn := bj.trans jn
  have tagNow : completedLevels W r n i = tag := retained n (hj.trans jn).le le_rfl
  have before : h < b := by
    refine lt_of_le_of_ne hb ?_
    intro equal
    subst b
    have same := congrArg Prod.fst (Option.some.inj (event.symm.trans cert.service))
    have endpoints := (PointToPoint.Action.internal.inj same).1
    have edge : W.graph.Adj (W.source e) (W.target e) :=
      (W.adjacent_iff _ _).mpr ⟨e,rfl,rfl⟩
    exact edge.ne endpoints
  have first : JoinCompletedAt W.toLinks r e h := by
    refine ⟨cert.tag,cert.serviceState,cert.tail,cert.service,cert.head,Or.inl ?_⟩
    have wakeLevel := wake_keeps_level_of_sleep_zero
      (s := {r.stateAt h (.inl (W.target e)) with inbox := cert.tail})
      (ports := W.incident (W.target e)) (w := W.weight)
      (fun asleep => coreless_level_invariant.stateAt run h _
        (sleeping_core_invariant.stateAt run h _ asleep))
    rw [wakeLevel]
    change cert.tag < (r.stateAt h (.inl (W.target e))).level
    rwa [dst]
  have atH : completedLevels W r h (W.target e) = tag := by rw [dst,retained h le_rfl (hj.trans jn).le]
  have fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) := by
    intro joined
    exact lowerRank.ne ((completedLevels_eq_of_reachable W joined.reachable).trans atH)
  have branchAtB := forest.anti (branch_graph_mono W run.2 bn.le)
  have forestAtB := branchAtB.anti (completed_join_graph_le_branch W run b)
  have equalRank : completedLevels W r b (W.target e) = completedLevels W r h (W.target e) := by
    exact (congrArg (completedLevels W r b) dst).trans ((retained b hb bn.le).trans atH.symm)
  obtain ⟨logicalEdge,birth,_,logical,correctParent,neSource,neTarget⟩ :=
    retained_recipient_core_orients_donor_endpoint first fresh before (atH.symm ▸ lowerRank) equalRank forestAtB
  have edgeAtB : (CompletedJoinGraph W r b).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,h,before,first⟩
  have incoming : tag = completedLevels W r b (W.source e) :=
    by rw [completedLevels_eq_of_reachable W edgeAtB.reachable,dst,retained b hb bn.le]
  have branchAfter := forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt bn))
  obtain ⟨_, child | peer | bad⟩ := current_rank_initiate_parent_or_protocol_history run distinct onePort
    event front logical incoming branchAfter (fun z zb => earlier z (zb.trans_le (Nat.succ_le_of_lt bn)))
  · have targetEqual := (logical.child_roots_and_unique_parent forestAtB).2 _ _ _ child correctParent
    have sourceEqual := (inbox_packet_has_receive run b (front ▸ List.mem_cons_self ..)).1
    exact (other (onePort sourceEqual targetEqual)).elim
  · rcases Sym2.eq_iff.mp peer with ⟨_,bad⟩ | ⟨_,bad⟩
    · exact (neTarget bad).elim
    · exact (neSource bad).elim
  · rw [src] at event front
    rw [← tagNow] at front bad
    exact Or.inr ⟨b,q,core,mode,u,rest,bn,other,event,front,bad⟩


end DistributedAlgorithms.GHS.Protocol


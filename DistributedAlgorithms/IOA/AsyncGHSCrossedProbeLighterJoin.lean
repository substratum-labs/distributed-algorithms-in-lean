import DistributedAlgorithms.IOA.AsyncGHSProbeFrontierMinimumOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- If the endpoints of an uncompleted link become connected, the
first connecting service is an actual Connect on a strictly lighter
edge. It was a minimum of one side of the joining cut while the
original link was still crossing that cut. -/
theorem first_connection_across_uncompleted_link_is_lighter
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n probe} (connected : (CompletedJoinGraph W r n).Reachable (W.source probe) (W.target probe))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source probe) (W.target probe))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ j < n, BoundaryCertificate W r j) :
    ∃ h < n, ∃ p, W.weight p < W.weight probe ∧
      (∀ j ≤ h, ¬ (CompletedJoinGraph W r j).Reachable (W.source probe) (W.target probe)) ∧
      (CompletedJoinGraph W r (h+1)).Reachable (W.source probe) (W.target probe) ∧
      JoinCompletedAt W.toLinks r p h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) ∧
      Nonempty (CertifiedOverlapConnect W r p h) := by
  classical
  let joined (h : Nat) := (CompletedJoinGraph W r h).Reachable (W.source probe) (W.target probe)
  have existsJoin : ∃ h, joined h := ⟨n,connected⟩
  have found := Nat.find_spec existsJoin
  have byN := Nat.find_min' existsJoin (show joined n from connected)
  have probeEdge : W.graph.Adj (W.source probe) (W.target probe) :=
    (W.adjacent_iff ..).mpr ⟨probe,rfl,rfl⟩
  have nonzero : Nat.find existsJoin ≠ 0 := by
    intro eq
    have atZero : (CompletedJoinGraph W r 0).Reachable (W.source probe) (W.target probe) := eq ▸ found
    have empty : CompletedJoinGraph W r 0 = ⊥ := by
      ext x y
      constructor
      · rintro (⟨_,_,_,h,prior,_⟩ | ⟨_,_,_,h,prior,_⟩) <;> exact (Nat.not_lt_zero h prior).elim
      · exact False.elim
    rw [empty] at atZero
    exact probeEdge.ne (reachable_bot.mp atZero)
  obtain ⟨h,next⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have before : h < n := by omega
  have old (j : Nat) (jh : j ≤ h) : ¬ joined j := Nat.find_min existsJoin (by omega)
  have together : (CompletedJoinGraph W r (h+1)).Reachable (W.source probe) (W.target probe) := by
    change joined h.succ
    exact next ▸ found
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨p,done,fresh,step⟩
  · rw [unchanged] at together
    exact (old h le_rfl together).elim
  · obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort before done fresh forest earlier
    let H := CompletedJoinGraph W r h
    have beforeSeparate := old h le_rfl
    have sides := across_single_edge (step ▸ together) beforeSeparate
    have compare {x y} (minimum : MinimumFragmentExit W.graph W.edgeWeight H x y)
        (attached : H.Reachable x (W.source probe) ∨ H.Reachable x (W.target probe)) :
        W.edgeWeight s(x,y) ≤ W.weight probe := by
      rw [W.correct_weight]
      rcases attached with left | right
      · exact minimum.2.2 _ _ left (fun path => beforeSeparate (left.symm.trans path)) probeEdge
      · rw [Sym2.eq_swap (a := W.source probe)]
        exact minimum.2.2 _ _ right (fun path => beforeSeparate (path.symm.trans right)) probeEdge.symm
    have weight : W.weight p ≤ W.weight probe := by
      rcases le_total (completedLevels W r h (W.source p)) (completedLevels W r h (W.target p)) with le | ge
      · rw [W.correct_weight]
        exact compare (cert.completedCut.1 le)
          (sides.elim (fun side => Or.inl side.1.symm) (fun side => Or.inr side.2))
      · rw [W.correct_weight,Sym2.eq_swap (a := W.source p)]
        exact compare (cert.completedCut.2 ge)
          (sides.elim (fun side => Or.inr side.2) (fun side => Or.inl side.1.symm))
    have unequal : W.weight p ≠ W.weight probe := by
      intro equal
      have pEdge : W.graph.Adj (W.source p) (W.target p) := (W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩
      have sameEdge : s(W.source p,W.target p) = s(W.source probe,W.target probe) := by
        apply distinct pEdge (SimpleGraph.mem_edgeSet _ |>.2 probeEdge)
        simpa only [← W.correct_weight] using equal
      have completed : (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) :=
        Or.inl ⟨p,rfl,rfl,h,before,done⟩
      exact uncompleted ((SimpleGraph.mem_edgeSet _).1 (sameEdge ▸ (SimpleGraph.mem_edgeSet _).2 completed))
    exact ⟨h,before,p,lt_of_le_of_ne weight unequal,old,together,done,fresh,⟨cert⟩⟩

/-- The actual matching-ready failure on two Basic ports has an
earlier certified Connect that first joined its two requesters on a
strictly lighter edge. -/
theorem matching_ready_probe_failure_has_lighter_first_connection
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ h < n, BoundaryCertificate W r h)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ h < n, ∃ q, W.weight q < W.weight p ∧
      (∀ j ≤ h, ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.target p)) ∧
      (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p) ∧
      JoinCompletedAt W.toLinks r q h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q) ∧
      Nonempty (CertifiedOverlapConnect W r q h) := by
  obtain ⟨owner,_,connected,_,_,_,_,_,_,_,_,_,foreign | matching⟩ :=
    ready_test_failure_has_rejection_or_old_accept run distinct event head awake ready counts linked failure
  · exact (foreign.1 same).elim
  · have openLink : ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) := by
      intro edge
      have marked := (completed_link_marks_both_ends run distinct onePort edge forest linked).1
      change (r.stateAt n (.inl (W.source p))).status p = .branch at marked
      rw [owner,matching.2.1] at marked
      cases marked
    exact first_connection_across_uncompleted_link_is_lighter run distinct onePort connected openLink forest earlier


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSEarliestUnsupportedStaging

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- With unique directed ports and distinct edge weights, two minimum
exits directed out of one completed component use the same port. -/
theorem minimum_exit_ports_agree
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n e q}
    (first : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n)
      (W.source e) (W.target e))
    (second : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n)
      (W.source q) (W.target q))
    (sameSource : (CompletedJoinGraph W r n).Reachable (W.source e) (W.source q)) : e = q := by
  have sameEdge := equal_minimum_exits_of_same_component distinct first second sameSource
  rcases Sym2.eq_iff.mp sameEdge with ⟨source,target⟩ | ⟨source,_⟩
  · exact onePort source target
  · rw [source] at sameSource
    exact (second.2.1 sameSource.symm).elim

omit [DecidableEq Node] in
/-- A completed component cannot have two distinct outgoing pending
ports when pending exits on the prefix have their certificates. -/
theorem PendingJoin.unique_outgoing_port_of_certified_exits
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p q} (first : PendingJoin W.toLinks (r.stateAt n) p)
    (second : PendingJoin W.toLinks (r.stateAt n) q)
    (sameSource : (CompletedJoinGraph W r n).Reachable (W.source p) (W.source q))
    (firstCrosses : ¬ (CompletedJoinGraph W r n).Reachable (W.source p) (W.target p))
    (secondCrosses : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q))
    (certified : ∀ e, PendingJoin W.toLinks (r.stateAt n) e →
      ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source e) (W.target e)) :
    p = q := by
  exact minimum_exit_ports_agree distinct onePort
    (certified p first (fun edge => firstCrosses edge.reachable))
    (certified q second (fun edge => secondCrosses edge.reachable)) sameSource

/-- A winner's actual Branch route either remains in the staging
component or crosses a certified pending edge. An outgoing pending
edge is strictly lighter than the newly staged choice. For an
incoming edge the minimum belongs to the other component. -/
theorem WinningConnectAt.route_stays_or_has_certified_pending_exit
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n e} (winner : WinningConnectAt W r e n)
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source e) (W.target e))
    (certified : ∀ p, PendingJoin W.toLinks (r.stateAt n) p →
      ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source p) (W.target p)) :
    ∃ root k, k ≤ n ∧ WinningParentReportAt r root k ∧
      (candidateWeight (r.stateAt n (.inl (W.source e))).bestWeight ≤
        candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
        ChangeRootWeightObstruction W.toLinks r n n) ∧
      ((CompletedJoinGraph W r n).Reachable (W.source e) root ∨
        ∃ p, PendingJoin W.toLinks (r.stateAt n) p ∧
          MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source p) (W.target p) ∧
          (((CompletedJoinGraph W r n).Reachable (W.source e) (W.source p) ∧
              ¬ (CompletedJoinGraph W r n).Reachable (W.source e) (W.target p) ∧ W.weight p < W.weight e) ∨
           ((CompletedJoinGraph W r n).Reachable (W.source e) (W.target p) ∧
              ¬ (CompletedJoinGraph W r n).Reachable (W.source e) (W.source p)))) := by
  obtain ⟨_,new,root,k,kn,comparison,route,bound⟩ := winner
  refine ⟨root,k,kn,comparison,bound,?_⟩
  by_cases same : (CompletedJoinGraph W r n).Reachable (W.source e) root
  · exact Or.inl same
  obtain ⟨p,pending,outgoing | incoming⟩ :=
    branch_path_across_completed_cut_has_pending_connect run (Reachable.refl _) same route.symm
  · obtain ⟨sourceInside,targetOutside⟩ := outgoing
    have missing : ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) :=
      fun edge => targetOutside (sourceInside.trans edge.reachable)
    have minimum := certified p pending missing
    have stagedEdge : W.graph.Adj (W.source e) (W.target e) := (W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩
    have comparison := minimum.2.2 (W.source e) (W.target e) sourceInside.symm
      (fun path => crossing (sourceInside.trans path)) stagedEdge
    have weight : W.weight p ≤ W.weight e := by rwa [W.correct_weight,W.correct_weight]
    have unequal : W.weight p ≠ W.weight e := by
      intro equal
      have sameEdge := distinct
        (SimpleGraph.mem_edgeSet _ |>.2 minimum.1)
        (SimpleGraph.mem_edgeSet _ |>.2 stagedEdge)
        (by simpa only [← W.correct_weight] using equal)
      rcases Sym2.eq_iff.mp sameEdge with ⟨src,dst⟩ | ⟨src,_⟩
      · have samePort := onePort src dst
        exact new (samePort ▸ pending.sender_branch run)
      · exact crossing (src ▸ sourceInside)
    exact Or.inr ⟨p,pending,minimum,Or.inl ⟨sourceInside,targetOutside,lt_of_le_of_ne weight unequal⟩⟩
  · obtain ⟨targetInside,sourceOutside⟩ := incoming
    have missing : ¬ (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) :=
      fun edge => sourceOutside (targetInside.trans edge.symm.reachable)
    exact Or.inr ⟨p,pending,certified p pending missing,Or.inr ⟨targetInside,sourceOutside⟩⟩


end DistributedAlgorithms.GHS.Protocol


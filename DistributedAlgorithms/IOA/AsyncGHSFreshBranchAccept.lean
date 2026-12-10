import DistributedAlgorithms.IOA.AsyncGHSBoundaryCoverageInterval
import DistributedAlgorithms.IOA.AsyncGHSReciprocalParentTags

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- A saved candidate on a link absent from the Branch graph must
come from a physical Accept on that very port, even if the endpoints
are already connected by other links. A reported candidate would
have an actual earlier Initiate on this link. -/
theorem fresh_best_hop_has_exact_accept
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e}
    (best : (r.stateAt n (.inl (W.source e))).bestHop = some e)
    (fresh : ¬ (BranchGraph W (r.stateAt n)).Adj (W.source e) (W.target e)) :
    ∃ b < n, Nonempty (AcceptExchange W.toLinks r b (W.source e) e) ∧
      (r.stateAt n (.inl (W.source e))).bestWeight = some (W.weight e) := by
  rcases best_hop_has_exact_probe_or_peer_snapshot run best with accepted |
    ⟨a,earlier,v,t,sent,_,_⟩
  · exact accepted
  · have parent := sent_report_uses_parent run sent
    obtain ⟨installed⟩ := latest_parent_has_precise_initiate run parent
    have sent' := installed.sent
    rw [W.reverse_reverse] at sent'
    have edge : InitiatedEdge W.toLinks r n (W.source e) (W.target e) :=
      ⟨e,rfl,rfl,installed.sentAt,
        (installed.sendBeforeInstallation.trans installed.installedBeforeObservation).trans earlier,
        _,_,_,_,sent'⟩
    exact (fresh (initiated_edge_in_branch_graph W run edge)).elim

/-- The first violation of a fixed minimum tree contains a concrete
Accept on the newly marked edge. This also identifies the case in
which the old Branch component already joins the two endpoints. -/
theorem branch_outside_mst_has_first_exact_accept [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n} (bad : ¬ BranchGraph W (r.stateAt n) ≤ T) :
    ∃ j < n, ∃ a t e, r.events.get? j = some (a,t) ∧
      BranchGraph W (r.stateAt j) ≤ T ∧
      ¬ (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e) ∧
      HasBranch t (W.source e) e ∧ ¬ T.Adj (W.source e) (W.target e) ∧
      WinningBranchPromotion W r j t e ∧
      ∃ b < j, Nonempty (AcceptExchange W.toLinks r b (W.source e) e) ∧
        (r.stateAt j (.inl (W.source e))).bestWeight = some (W.weight e) := by
  obtain ⟨j,before,a,t,e,event,prior,fresh,mark,outside,promotion⟩ :=
    branch_outside_mst_has_first_winning_promotion W run optimal distinct bad
  obtain ⟨l,absent,queued,winner⟩ := promotion
  have best : (r.stateAt j (.inl (W.source e))).bestHop = some e := winner.1
  exact ⟨j,before,a,t,e,event,prior,fresh,mark,outside,⟨l,absent,queued,winner⟩,
    fresh_best_hop_has_exact_accept W run best fresh⟩

/-- If vertices acquire Branch reachability during an interval, the
first connection is one actual new link joining their old components.
The witness is oriented by the actual local mark, in either direction. -/
theorem branch_first_connection_joins_old_components
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {m n : Nat} {x y : Node}
    (ordered : m ≤ n)
    (separate : ¬ (BranchGraph W (r.stateAt m)).Reachable x y)
    (connected : (BranchGraph W (r.stateAt n)).Reachable x y) :
    ∃ h, m ≤ h ∧ h < n ∧ ∃ a t p, r.events.get? h = some (a,t) ∧
      ¬ (BranchGraph W (r.stateAt h)).Reachable x y ∧
      HasBranch t (W.source p) p ∧
      BranchGraph W t = BranchGraph W (r.stateAt h) ⊔ edge (W.source p) (W.target p) ∧
      (((BranchGraph W (r.stateAt h)).Reachable x (W.source p) ∧
        (BranchGraph W (r.stateAt h)).Reachable y (W.target p)) ∨
       ((BranchGraph W (r.stateAt h)).Reachable x (W.target p) ∧
        (BranchGraph W (r.stateAt h)).Reachable y (W.source p))) := by
  induction ordered with
  | refl => exact (separate connected).elim
  | @step h earlier ih =>
    by_cases before : (BranchGraph W (r.stateAt h)).Reachable x y
    · obtain ⟨k,after,prior,witness⟩ := ih before
      exact ⟨k,after,prior.trans (Nat.lt_succ_self h),witness⟩
    · cases event : r.events.get? h with
      | none => exact (before (by simpa only [Path.stateAt,event] using connected)).elim
      | some next =>
        obtain ⟨a,t⟩ := next
        have post : r.stateAt (h+1) = t := by simp only [Path.stateAt,event]
        rw [post] at connected
        rcases branch_graph_step_eq_or_add_edge W run event with same | ⟨p,_,marked,add⟩
        · exact (before (same ▸ connected)).elim
        · refine ⟨h,earlier,Nat.lt_succ_self _,a,t,p,event,before,marked,add,?_⟩
          rw [add] at connected
          let old := BranchGraph W (r.stateAt h)
          change (old ⊔ edge (W.source p) (W.target p)).Reachable x y at connected
          by_cases reachesSource : old.Reachable x (W.source p)
          · by_cases reachesTarget : old.Reachable x (W.target p)
            · exact (before ((component_unchanged_by_internal_or_external_edge old
                ⟨fun _ => reachesTarget,fun _ => reachesSource⟩).mp connected)).elim
            · have joined := (component_after_one_edge old reachesSource reachesTarget).mp connected
              exact Or.inl ⟨reachesSource,(joined.resolve_left before).symm⟩
          · by_cases reachesTarget : old.Reachable x (W.target p)
            · rw [edge_comm] at connected
              have joined := (component_after_one_edge old reachesTarget reachesSource).mp connected
              exact Or.inr ⟨reachesTarget,(joined.resolve_left before).symm⟩
            · exact (before ((component_unchanged_by_internal_or_external_edge old
                ⟨fun start => (reachesSource start).elim,fun start => (reachesTarget start).elim⟩).mp connected)).elim

omit [DecidableEq Node] [DecidableEq Port] in
/-- A candidate excluded from the fixed MST which would close a
cycle already has a marked path consisting entirely of lighter edges.
Only the prestate Branch containment in the fixed MST is used. -/
theorem internal_non_mst_link_has_lighter_branch_path [Fintype Node]
    (W : WeightedLinks Node Port)
    {s : Config Node Port} {T : SimpleGraph Node}
    (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (prior : BranchGraph W s ≤ T) {p : Port}
    (missing : ¬ T.Adj (W.source p) (W.target p))
    (inside : (BranchGraph W s).Reachable (W.source p) (W.target p)) :
    ∃ path : (BranchGraph W s).Walk (W.source p) (W.target p), path.IsPath ∧
      ∀ e ∈ path.edges, W.edgeWeight e < W.weight p := by
  obtain ⟨path,simple⟩ := inside.exists_isPath
  refine ⟨path,simple,?_⟩
  intro e onPath
  have available : W.graph.Adj (W.source p) (W.target p) :=
    (W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩
  have lifted : e ∈ (path.mapLe prior).edges := by
    rwa [Walk.edges_mapLe_eq_edges]
  rw [W.correct_weight]
  exact minimum_tree_path_edges_lt_missing optimal distinct available missing
    ((Walk.isPath_mapLe prior).mpr simple) lifted

omit [DecidableEq Node] [DecidableEq Port] in
/-- Every historical cut that still separates the endpoints of a
cycle-closing non-MST candidate is crossed by a strictly lighter
edge already marked Branch at the promotion prestate. -/
theorem internal_non_mst_link_cut_has_lighter_branch [Fintype Node]
    (W : WeightedLinks Node Port)
    {s : Config Node Port} {T : SimpleGraph Node}
    (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (prior : BranchGraph W s ≤ T) {p : Port}
    (missing : ¬ T.Adj (W.source p) (W.target p))
    (inside : (BranchGraph W s).Reachable (W.source p) (W.target p))
    (cut : Set Node) (left : W.source p ∈ cut) (right : W.target p ∉ cut) :
    ∃ x y, x ∈ cut ∧ y ∉ cut ∧ (BranchGraph W s).Adj x y ∧ W.edgeWeight s(x, y) < W.weight p := by
  obtain ⟨path,_,lighter⟩ := internal_non_mst_link_has_lighter_branch_path W
    optimal distinct prior missing inside
  obtain ⟨d,onPath,inCut,outCut⟩ := path.exists_boundary_dart cut left right
  have used : d.edge ∈ path.edges := by
    rw [Walk.edges_eq_map_darts]
    exact List.mem_map_of_mem onPath
  exact ⟨d.fst,d.snd,inCut,outCut,d.adj,lighter d.edge used⟩

/-- If a proposed non-MST link is initially crossing and later internal,
the actual event joining its endpoints used a strictly lighter link.
The Branch graph is required to be contained in the fixed MST only at
the later prestate, which by persistence includes the joining event. -/
theorem non_mst_link_first_connection_uses_lighter_mark [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {m n : Nat} {p : Port}
    (times : m ≤ n)
    (prior : BranchGraph W (r.stateAt n) ≤ T)
    (missing : ¬ T.Adj (W.source p) (W.target p))
    (separate : ¬ (BranchGraph W (r.stateAt m)).Reachable (W.source p) (W.target p))
    (connected : (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p)) :
    ∃ h, m ≤ h ∧ h < n ∧ ∃ a t q, r.events.get? h = some (a,t) ∧
      ¬ (BranchGraph W (r.stateAt h)).Reachable (W.source p) (W.target p) ∧
      HasBranch t (W.source q) q ∧
      BranchGraph W t = BranchGraph W (r.stateAt h) ⊔ edge (W.source q) (W.target q) ∧
      W.weight q < W.weight p := by
  obtain ⟨h,after,before,a,t,q,event,splitBefore,marked,join,directions⟩ :=
    branch_first_connection_joins_old_components W run times separate connected
  have atNext : r.stateAt (h+1) = t := by simp only [Path.stateAt,event]
  have beforeTree : BranchGraph W t ≤ T := by
    rw [← atNext]
    exact (branch_graph_mono W run.2 before).trans prior
  have joined : (BranchGraph W t).Reachable (W.source p) (W.target p) := by
    have newEdge : (BranchGraph W t).Adj (W.source q) (W.target q) :=
      Or.inl ⟨q,rfl,rfl,marked⟩
    have embeds : BranchGraph W (r.stateAt h) ≤ BranchGraph W t := by
      rw [join]
      exact le_sup_left
    rcases directions with ⟨left,right⟩ | ⟨left,right⟩
    · exact (left.mono embeds).trans (newEdge.reachable.trans (right.mono embeds).symm)
    · exact (left.mono embeds).trans (newEdge.symm.reachable.trans (right.mono embeds).symm)
  let cut := {x | (BranchGraph W (r.stateAt h)).Reachable (W.source p) x}
  obtain ⟨x,y,left,right,edgeAtJoin,weight⟩ := internal_non_mst_link_cut_has_lighter_branch W
    optimal distinct beforeTree missing joined cut (Reachable.refl _) splitBefore
  rw [join] at edgeAtJoin
  have newEdge : (edge (W.source q) (W.target q)).Adj x y := by
    rcases edgeAtJoin with old | new
    · exact (right (left.trans old.reachable)).elim
    · exact new
  have endpoints := (edge_adj ..).mp newEdge
  have same : s(x,y) = s(W.source q,W.target q) := by
    rcases endpoints.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact Sym2.eq_swap
  refine ⟨h,after,before,a,t,q,event,splitBefore,marked,join,?_⟩
  rwa [same, ← W.correct_weight] at weight

/-- A cycle-closing candidate outside the fixed MST originated in an
exact Accept. Either the receiver accepted after its endpoints were
already connected by Branch marks, or a lighter link joined their
components between that reply service and the candidate's promotion. -/
theorem internal_non_mst_best_has_accept_or_later_lighter_join [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node} (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {n : Nat} {p : Port}
    (prior : BranchGraph W (r.stateAt n) ≤ T)
    (missing : ¬ T.Adj (W.source p) (W.target p))
    (best : (r.stateAt n (.inl (W.source p))).bestHop = some p)
    (inside : (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p)) :
    ∃ b < n, ∃ exchange : AcceptExchange W.toLinks r b (W.source p) p,
      ((BranchGraph W (r.stateAt exchange.replyService)).Reachable (W.source p) (W.target p) ∨
        ∃ h, exchange.replyService ≤ h ∧ h < n ∧
          ∃ a t q, r.events.get? h = some (a,t) ∧
            ¬ (BranchGraph W (r.stateAt h)).Reachable (W.source p) (W.target p) ∧
            HasBranch t (W.source q) q ∧
            BranchGraph W t = BranchGraph W (r.stateAt h) ⊔ edge (W.source q) (W.target q) ∧
            W.weight q < W.weight p) := by
  obtain ⟨b,before,⟨exchange⟩,_⟩ := fresh_best_hop_has_exact_accept W run best
    (fun edge => missing (prior edge))
  refine ⟨b,before,exchange,?_⟩
  by_cases already : (BranchGraph W (r.stateAt exchange.replyService)).Reachable
      (W.source p) (W.target p)
  · exact Or.inl already
  · have earlier := exchange.timeSend.trans (exchange.timeDelivery.trans
      (exchange.timeBuffered.trans before))
    exact Or.inr (non_mst_link_first_connection_uses_lighter_mark W run optimal distinct
      earlier.le prior missing already inside)


end DistributedAlgorithms.GHS.Protocol


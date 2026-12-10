import DistributedAlgorithms.IOA.AsyncGHSWinningReportProbeCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- If the winning route comes from the receiving fragment of the
first completion, the reverse Connect was already pending at the
outgoing stage. Its mark is forced by the bridge property of the
actual staged protocol's Branch forest. -/
theorem winning_route_from_receiving_side_has_reciprocal_pending
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q a h root} (before : a ≤ h)
    (unmarked : ¬ HasBranch (r.stateAt a) (W.source q) q)
    (route : (BranchGraph W (r.stateAt a)).Reachable root (W.source q))
    (fromReceiver : (CompletedJoinGraph W r h).Reachable (W.target q) root)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (done : JoinCompletedAt W.toLinks r q h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic) :
    PendingJoin W.toLinks (r.stateAt a) (W.reverse q) := by
  classical
  let H := BranchGraph W (r.stateAt h)
  let u := W.source q
  let v := W.target q
  let cut := H.deleteEdges {s(u,v)}
  have edge : H.Adj u v := Or.inl ⟨q,rfl,rfl,done.sender_branch run⟩
  have separates : ¬ cut.Reachable u v :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) edge)
  have intoCut {G : SimpleGraph Node} (subgraph : G ≤ H) (absent : ¬ G.Adj u v) : G ≤ cut := by
    intro x y adjacent
    refine deleteEdges_adj.mpr ⟨subgraph adjacent,?_⟩
    intro excluded
    have equal : s(x,y) = s(u,v) := Set.mem_singleton_iff.mp excluded
    rcases Sym2.eq_iff.mp equal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact absent adjacent
    · exact absent adjacent.symm
  have oldMark : HasBranch (r.stateAt a) (W.source (W.reverse q)) (W.reverse q) := by
    by_contra absent
    have noEdge : ¬ (BranchGraph W (r.stateAt a)).Adj u v := by
      rintro (⟨e,source,target,mark⟩ | ⟨e,source,target,mark⟩)
      · have same := onePort source target
        subst e
        exact unmarked mark
      · have same := onePort (source.trans (W.source_reverse q).symm) (target.trans (W.target_reverse q).symm)
        apply absent
        subst e
        rwa [W.source_reverse]
    have oldPath := route.mono (intoCut (branch_graph_mono W run.2 before) noEdge)
    have completed := fromReceiver.mono (intoCut (completed_join_graph_le_branch W run h) fresh)
    exact separates (completed.trans oldPath).symm
  rcases branch_has_pending_or_completed_join run oldMark with pending | ⟨j,ja,completed⟩ | ⟨j,ja,completed⟩
  · exact pending
  · exact (fresh (Or.inr ⟨W.reverse q,W.source_reverse q,W.target_reverse q,j,ja.trans_le before,completed⟩)).elim
  · rw [W.reverse_reverse] at completed
    exact (fresh (Or.inl ⟨q,rfl,rfl,j,ja.trans_le before,completed⟩)).elim

/-- Tracing a positive physical Connect backward gives the actual
winning Report. If its root is on the receiving side before the
completion, the opposite pending Connect already exists at the
exact outgoing staging boundary. -/
theorem CertifiedOverlapConnect.winning_root_on_receiving_side_forces_reciprocal
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q h} (join : CertifiedOverlapConnect W r q h)
    (positive : 0 < join.tag)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (done : JoinCompletedAt W.toLinks r q h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic) :
    ∃ a < join.sendAt, FreshConnectStaging W r q join.tag a ∧
      ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
        (BranchGraph W (r.stateAt a)).Reachable root (W.source q) ∧
        (candidateWeight (r.stateAt a (.inl (W.source q))).bestWeight ≤
          candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
          ChangeRootWeightObstruction W.toLinks r a a) ∧
        ((CompletedJoinGraph W r h).Reachable (W.target q) root →
          PendingJoin W.toLinks (r.stateAt a) (W.reverse q)) := by
  obtain ⟨a,before,action,state,event,old,window⟩ := sent_connect_has_staging_snapshot run join.sent
  have ah := before.trans (join.beforeDelivery.trans join.beforeService)
  have post : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
  have queued := post ▸ (window (a+1) (Nat.lt_succ_self a) before).1
  rcases staged_connect_has_wake_or_winning_component_bound W run event old queued with wake | winner
  · exact (Nat.ne_of_gt positive wake.2.2).elim
  · obtain ⟨_,unmarked,root,k,comparisonBefore,comparison,route,weight⟩ := winner
    have stage : FreshConnectStaging W r q join.tag a :=
      ⟨action,state,event,old,queued,fun edge => fresh (completed_join_graph_mono W ah.le edge)⟩
    exact ⟨a,before,stage,root,k,comparisonBefore,comparison,route,weight,fun fromReceiver =>
      winning_route_from_receiving_side_has_reciprocal_pending run onePort ah.le unmarked route
        fromReceiver fresh done forest⟩

/-- Certify the reciprocal request on the receiving side, including
its earlier staging and its retained level and minimum up to the
first completion of the forward Connect. -/
theorem receiving_side_pending_has_certified_staging
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q a h}
    (before : a < h)
    (pending : PendingJoin W.toLinks (r.stateAt a) (W.reverse q))
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h)
      (W.target q) (W.source q) ∧
      ∃ b < a, ∃ tag, tag = completedLevels W r h (W.target q) ∧
        FreshConnectStaging W r (W.reverse q) tag b := by
  have supported (k : Nat) (kh : k < h) (e : Port) (tag : Nat) (act : Action Node Port)
      (state : Config Node Port) (event : r.events.get? k = some (act,state))
      (old : (e,Packet.connect tag) ∉ (r.stateAt k (.inl (W.source e))).outbox)
      (queued : (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox)
      (missing : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)) :=
    (earlier k kh).staging e tag ⟨act,state,event,old,queued,missing⟩
  have previous := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun k kh => (earlier k kh).upper) forest linked supported
  have notDone (k : Nat) (kh : k ≤ h) :
      ¬ (CompletedJoinGraph W r k).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh (completed_join_graph_mono W kh edge.symm)
  obtain ⟨minimum,b,ba,tag,action,state,event,old,queued,rank⟩ :=
    pending.certified_from_earlier_staging run distinct (notDone a before.le)
      (fun k ka => supported k (ka.trans before) (W.reverse q)) (fun k ka => previous k (ka.trans before))
  obtain ⟨retained,same⟩ := pending_minimum_and_level_survive_certified_interval W distinct before.le
    minimum (notDone h le_rfl) (fun k _ kh => previous k kh)
  refine ⟨?_,b,ba,tag,?_,⟨action,state,event,old,queued,notDone b (ba.trans before).le⟩⟩
  · simpa only [W.source_reverse,W.target_reverse] using retained
  · simpa only [W.source_reverse] using rank.trans same.symm


end DistributedAlgorithms.GHS.Protocol


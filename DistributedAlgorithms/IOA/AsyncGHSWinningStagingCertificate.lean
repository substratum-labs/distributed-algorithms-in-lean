import DistributedAlgorithms.IOA.AsyncGHSFirstUnsupportedConnect
import DistributedAlgorithms.IOA.AsyncGHSChangeRootCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A positive-level Connect that first lacks a certificate already
lacks one at the actual handler that chose and staged it. The cut at
that handler either has a strictly lighter exit, or the staged tag is
already below the logical fragment level. -/
theorem unsupported_connect_has_uncertified_winning_staging
    (run : r.IsExecution (network W.toLinks)) {a e tag t}
    (sent : r.events.get? a = some (.send e (.connect tag),t))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (bounded : ∀ j ≤ a, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (forest : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (uncompleted : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e))
    (unsupported : ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
      (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e)))
    (previous : ∀ j < a, ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p) :
    ∃ j < a, ∃ action state,
      r.events.get? j = some (action,state) ∧
      (e,Packet.connect tag) ∉ (r.stateAt j (.inl (W.source e))).outbox ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox ∧
      (r.stateAt j (.inl (W.source e))).level = tag ∧ WinningConnectAt W r e j ∧
      (tag < completedLevels W r j (W.source e) ∨
        ∃ q, (CompletedJoinGraph W r j).Reachable (W.source e) (W.source q) ∧
          ¬ (CompletedJoinGraph W r j).Reachable (W.source e) (W.target q) ∧
          W.weight q < W.weight e) := by
  have nonzero : tag ≠ 0 := by
    intro zero
    subst tag
    exact unsupported (zero_connect_on_uncompleted_link_has_certificate run sent uncompleted)
  obtain ⟨j,ja,action,state,event,before,window⟩ := sent_connect_has_staging_snapshot run sent
  have post : r.stateAt (j+1) = state := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) ja).1
  have winner : WinningConnectAt W r e j := by
    rcases staged_connect_has_wake_or_winning_component_bound W run event before staged with woke | win
    · exact (nonzero woke.2.2).elim
    · exact win
  have level : (r.stateAt j (.inl (W.source e))).level = tag := by
    rcases actual_connect_generation run event before staged with ⟨_,woke⟩ |
      ⟨_,_,_,_,_,origin⟩
    · exact (nonzero woke.2.2).elim
    · cases origin with
      | wakingConnect woke | wakingTest woke => exact (nonzero woke.2.2).elim
      | parentReport route | changeRoot route => exact route.2.2.symm
  have missingAtStage : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) :=
    fun edge => uncompleted (completed_join_graph_mono W ja.le edge)
  refine ⟨j,ja,action,state,event,before,missingAtStage,staged,level,winner,?_⟩
  have atMost : tag ≤ completedLevels W r j (W.source e) :=
    level.symm.trans_le (bounded j ja.le _)
  rcases atMost.lt_or_eq with lower | same
  · exact Or.inl lower
  · apply Or.inr
    classical
    by_contra! noLighter
    have cutAtSend := uncompleted_sent_connect_crosses_completed_cut run sent uncompleted forest
    have cutAtStage : ¬ (CompletedJoinGraph W r j).Reachable (W.source e) (W.target e) :=
      fun reach => cutAtSend (reach.mono (completed_join_graph_mono W ja.le))
    have minimum : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j)
        (W.source e) (W.target e) := by
      refine ⟨(W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩,cutAtStage,?_⟩
      intro x y inside outside actual
      obtain ⟨q,src,dst⟩ := (W.adjacent_iff ..).1 actual
      have weight := noLighter q (src ▸ inside) (dst ▸ outside)
      rwa [W.correct_weight,W.correct_weight,src,dst] at weight
    have retained := pending_minimum_and_level_survive_certified_interval W distinct ja.le minimum
      uncompleted (fun k _ ka => previous k ka)
    exact unsupported ⟨retained.1,same.trans retained.2.symm⟩

/-- Certificates for the actual fresh outbox entries suffice to
certify each earlier physical first completion. -/
theorem completed_join_certificates_of_certified_connect_staging
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (staging : ∀ j < n, ∀ e tag action state, r.events.get? j = some (action,state) →
      (e,Packet.connect tag) ∉ (r.stateAt j (.inl (W.source e))).outbox →
      (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox →
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j) (W.source e) (W.target e) ∧
        tag = completedLevels W r j (W.source e)) :
    ∀ k < n, ∀ e, JoinCompletedAt W.toLinks r e k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r k e := by
  classical
  intro k kn e done fresh
  by_contra missing
  have failingSend := missing_join_certificate_requires_unsupported_connect run distinct onePort
    bounded forest linked ⟨k,kn,e,done,fresh,missing⟩
  obtain ⟨a,an,⟨p,tag,t,sent,uncompleted,unsupported⟩,_,previous,_⟩ :=
    earliest_unsupported_connect_has_certified_history run distinct onePort bounded forest linked failingSend
  obtain ⟨j,ja,action,state,event,old,missingAtStage,queued,_,_,lower |
      ⟨q,inside,outside,weight⟩⟩ :=
    unsupported_connect_has_uncertified_winning_staging run sent distinct
      (fun j before => bounded j (before.trans_lt an))
      (forest.anti (branch_graph_mono W run.2 an.le)) uncompleted unsupported previous
  · have exactTag := (staging j (ja.trans an) p tag action state event old queued missingAtStage).2
    exact (Nat.ne_of_lt lower) exactTag
  · have minimum := (staging j (ja.trans an) p tag action state event old queued missingAtStage).1
    have qEdge : W.graph.Adj (W.source q) (W.target q) := (W.adjacent_iff ..).2 ⟨q,rfl,rfl⟩
    have weightBound := minimum.2.2 (W.source q) (W.target q) inside outside qEdge
    rw [← W.correct_weight,← W.correct_weight] at weightBound
    exact (Nat.not_lt_of_ge weightBound) weight

/-- It suffices to certify actual new outbox staging events on links
not yet completed. Certified prior joins transport those certificates
to the physical sends and the first completions. -/
theorem completed_history_of_certified_connect_staging
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (staging : ∀ j < n, ∀ e tag action state, r.events.get? j = some (action,state) →
      (e,Packet.connect tag) ∉ (r.stateAt j (.inl (W.source e))).outbox →
      (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox →
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j) (W.source e) (W.target e) ∧
        tag = completedLevels W r j (W.source e)) :
    MergeAbsorbHistory W.graph W.edgeWeight (CompletedJoinGraph W r n) (completedLevels W r n) := by
  exact completed_joins_form_merge_absorb_history W n
    (completed_join_certificates_of_certified_connect_staging run distinct onePort
      bounded forest linked staging)

/-- A path in the Branch graph crossing a completed-fragment cut
needs a pending physical Connect across that cut. The pending request
can be oriented into or out of the completed fragment. -/
theorem branch_path_across_completed_cut_has_pending_connect
    (run : r.IsExecution (network W.toLinks)) {j root x y}
    (inside : (CompletedJoinGraph W r j).Reachable root x)
    (outside : ¬ (CompletedJoinGraph W r j).Reachable root y)
    (path : (BranchGraph W (r.stateAt j)).Reachable x y) :
    ∃ p, PendingJoin W.toLinks (r.stateAt j) p ∧
      (((CompletedJoinGraph W r j).Reachable root (W.source p) ∧
        ¬ (CompletedJoinGraph W r j).Reachable root (W.target p)) ∨
       ((CompletedJoinGraph W r j).Reachable root (W.target p) ∧
        ¬ (CompletedJoinGraph W r j).Reachable root (W.source p))) := by
  classical
  let C := CompletedJoinGraph W r j
  obtain ⟨walk⟩ := path
  have crosses {u v} (walk : (BranchGraph W (r.stateAt j)).Walk u v)
      (inU : C.Reachable root u) (outV : ¬ C.Reachable root v) :
      ∃ h k, C.Reachable root h ∧ ¬ C.Reachable root k ∧
        (BranchGraph W (r.stateAt j)).Adj h k := by
    induction walk with
    | nil => exact (outV inU).elim
    | @cons h k v next _ ih =>
      by_cases inK : C.Reachable root k
      · exact ih inK outV
      · exact ⟨h,k,inU,inK,next⟩
  obtain ⟨h,k,inH,outK,edge⟩ := crosses walk inside outside
  have pending {p} (mark : HasBranch (r.stateAt j) (W.source p) p)
      (missing : ¬ C.Adj (W.source p) (W.target p)) : PendingJoin W.toLinks (r.stateAt j) p := by
    rcases branch_has_pending_or_completed_join run mark with live | completed | reversed
    · exact live
    · exact (missing (Or.inl ⟨p,rfl,rfl,completed⟩)).elim
    · exact (missing (Or.inr ⟨W.reverse p,W.source_reverse p,W.target_reverse p,reversed⟩)).elim
  rcases edge with ⟨p,src,dst,mark⟩ | ⟨p,src,dst,mark⟩
  · subst h k
    exact ⟨p,pending mark (fun adj => outK (inH.trans adj.reachable)),Or.inl ⟨inH,outK⟩⟩
  · subst h k
    exact ⟨p,pending mark (fun adj => outK (inH.trans adj.symm.reachable)),Or.inr ⟨inH,outK⟩⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSPendingStagingCertificate
import DistributedAlgorithms.IOA.AsyncGHSStagingBranchForest

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- An actual fresh directed Connect outbox entry. -/
def FreshConnectStaging (W : WeightedLinks Node Port) (r : Path (Config Node Port) (Action Node Port))
    (e : Port) (tag a : Nat) : Prop :=
  ∃ action state, r.events.get? a = some (action,state) ∧
    (e,Packet.connect tag) ∉ (r.stateAt a (.inl (W.source e))).outbox ∧
    (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox ∧
    ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e)

/-- A real newly staged Connect has already marked the Branch edge.
If the edge is fresh and the poststate Branch graph is a forest,
the two endpoints had no completed path before the staging. -/
theorem FreshConnectStaging.crosses_completed_cut {e tag a}
    (staging : FreshConnectStaging W r e tag a)
    (run : r.IsExecution (network W.toLinks)) (forest : (BranchGraph W (r.stateAt (a+1))).IsAcyclic) :
    ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) := by
  obtain ⟨action,state,event,_,queued,missing⟩ := staging
  have next : r.stateAt (a+1) = state := by simp only [Path.stateAt,event]
  have marked : HasBranch (r.stateAt (a+1)) (W.source e) e :=
    network_connect_sound.stateAt run (a+1) (W.source e) e tag (next.symm ▸ queued)
  have edge : (BranchGraph W (r.stateAt (a+1))).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,marked⟩
  have enlarged : (CompletedJoinGraph W r a) ⊔ SimpleGraph.edge (W.source e) (W.target e) ≤
      BranchGraph W (r.stateAt (a+1)) :=
    sup_le ((completed_join_graph_le_branch W run a).trans (branch_graph_mono W run.2 (Nat.le_succ _)))
      ((edge_le_iff (G := BranchGraph W (r.stateAt (a+1)))).2 (Or.inr edge))
  intro together
  have safe := isAcyclic_sup_fromEdgeSet_iff.mp (forest.anti enlarged)
  exact (safe.2 together).elim edge.ne missing

/-- Unsupported staging comes from a winning Report. The actual
prestate exhibits a rank lag, a strictly lighter exit, or an
already-connected choice that closes a Branch cycle. -/
theorem FreshConnectStaging.unsupported_has_winner {e tag a}
    (staging : FreshConnectStaging W r e tag a)
    (run : r.IsExecution (network W.toLinks))
    (upper : (r.stateAt a (.inl (W.source e))).level ≤ completedLevels W r a (W.source e))
    (unsupported : ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
      (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))) :
    WinningConnectAt W r e a ∧ (r.stateAt a (.inl (W.source e))).level = tag ∧
      (tag < completedLevels W r a (W.source e) ∨
        (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e) (W.source q) ∧
          ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target q) ∧ W.weight q < W.weight e) ∨
        ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
          ¬ (BranchGraph W (r.stateAt (a+1))).IsAcyclic)) := by
  classical
  have witnessed := staging
  obtain ⟨_,_,event,old,queued,_⟩ := witnessed
  have winner : WinningConnectAt W r e a := by
    rcases staged_connect_has_wake_or_winning_component_bound W run event old queued with wake | win
    · exact (unsupported (wake_staging_has_cut_certificate run wake)).elim
    · exact win
  have level : (r.stateAt a (.inl (W.source e))).level = tag := by
    rcases actual_connect_generation run event old queued with ⟨_,wake⟩ |
      ⟨_,_,_,_,_,origin⟩
    · exact (unsupported (wake_staging_has_cut_certificate run wake)).elim
    · cases origin with
      | wakingConnect wake | wakingTest wake =>
        exact (unsupported (wake_staging_has_cut_certificate run wake)).elim
      | parentReport route | changeRoot route => exact route.2.2.symm
  refine ⟨winner,level,?_⟩
  rcases (level.symm.trans_le upper).lt_or_eq with lag | rank
  · exact Or.inl lag
  · by_cases crossing : ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e)
    · apply Or.inr
      apply Or.inl
      by_contra! noLighter
      have minimum : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
          (W.source e) (W.target e) := by
        refine ⟨(W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩,crossing,?_⟩
        intro x y inside outside edge
        obtain ⟨q,src,dst⟩ := (W.adjacent_iff ..).1 edge
        have weight := noLighter q (src ▸ inside) (dst ▸ outside)
        rwa [W.correct_weight, W.correct_weight, src, dst] at weight
      exact unsupported ⟨minimum,rank⟩
    · have connected := not_not.mp crossing
      exact Or.inr (Or.inr ⟨connected,fun forest => staging.crosses_completed_cut run forest connected⟩)

/-- Choosing the least unsupported staging event, rather than the
least unsupported physical send, certifies even unsent pending exits
at and before the failure boundary. -/
theorem earliest_unsupported_staging_has_certified_pending_exits [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n : Nat} {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ∃ a < n, ∃ e tag, FreshConnectStaging W r e tag a ∧
      ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))) :
    ∃ a < n, (∃ e tag, FreshConnectStaging W r e tag a ∧
      WinningConnectAt W r e a ∧ (r.stateAt a (.inl (W.source e))).level = tag ∧
      (tag < completedLevels W r a (W.source e) ∨
        (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e) (W.source q) ∧
          ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target q) ∧ W.weight q < W.weight e) ∨
        ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
          ¬ (BranchGraph W (r.stateAt (a+1))).IsAcyclic))) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      (∀ k < a, ∀ e, JoinCompletedAt W.toLinks r e k →
        ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
        CompletedJoinCertificate W r k e) ∧
      (∀ b ≤ a, ∀ p, PendingJoin W.toLinks (r.stateAt b) p →
        ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p)) ∧
      (∀ b ≤ a, ∀ p tag t, r.events.get? b = some (.send p (.connect tag),t) →
        ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p) ∧
          tag = completedLevels W r b (W.source p)) := by
  classical
  let bad := fun a => ∃ e tag, FreshConnectStaging W r e tag a ∧
    ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
      (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))
  obtain ⟨b,bn,fails⟩ := failure
  have existsBad : ∃ a, bad a := ⟨b,fails⟩
  let a := Nat.find existsBad
  have an := (Nat.find_min' existsBad fails).trans_lt bn
  have earlier {j e tag} (ja : j < a) (staged : FreshConnectStaging W r e tag j) :
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j) (W.source e) (W.target e) ∧
        tag = completedLevels W r j (W.source e) := by
    by_contra missing
    exact Nat.find_min existsBad ja ⟨e,tag,staged,missing⟩
  have insideTree := branch_graph_le_minimum_tree_of_certified_staging run minimum distinct
    (fun j ja e tag action state event absent queued fresh =>
      (earlier ja ⟨action,state,event,absent,queued,fresh⟩).1)
  have prefixForest := minimum.1.2.isAcyclic.anti insideTree
  have prefixLinked : InitiatesUseCompletedLinks W r a := fun j ja => linked j (ja.trans an)
  have previous := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun j ja => bounded j (ja.trans an)) prefixForest prefixLinked
    (fun j ja e tag action state event absent queued fresh =>
      earlier ja ⟨action,state,event,absent,queued,fresh⟩)
  obtain ⟨e,tag,staged,unsupported⟩ := Nat.find_spec existsBad
  have winner := staged.unsupported_has_winner run (bounded a an (W.source e)) unsupported
  refine ⟨a,an,⟨e,tag,staged,winner⟩,insideTree,previous,?_,?_⟩
  · intro j ja e pending fresh
    exact (pending.certified_from_earlier_staging run distinct fresh
      (fun k kj tag action state event absent queued openLink => earlier (kj.trans_le ja)
        ⟨action,state,event,absent,queued,openLink⟩)
      (fun k kj => previous k (kj.trans_le ja))).1
  · intro b ba e tag t sent fresh
    exact physical_connect_certified_from_earlier_staging run distinct sent fresh
      (fun j jb label action state event absent queued openLink =>
        earlier (jb.trans_le ba) ⟨action,state,event,absent,queued,openLink⟩)
      (fun k kb => previous k (kb.trans_le ba))


end DistributedAlgorithms.GHS.Protocol


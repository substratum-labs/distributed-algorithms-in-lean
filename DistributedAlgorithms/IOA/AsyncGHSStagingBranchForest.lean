import DistributedAlgorithms.IOA.AsyncGHSPendingStagingCertificate

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A new undirected Branch edge must be staged by a selecting
endpoint. An absorption already has the opposite Branch mark. -/
theorem fresh_branch_edge_has_connect_staging
    (run : r.IsExecution (network W.toLinks)) {a e action state}
    (event : r.events.get? a = some (action,state))
    (absent : ¬ (BranchGraph W (r.stateAt a)).Adj (W.source e) (W.target e))
    (marked : HasBranch state (W.source e) e) :
    ∃ tag, (e,Packet.connect tag) ∉ (r.stateAt a (.inl (W.source e))).outbox ∧
      (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox := by
  have noMark : ¬ HasBranch (r.stateAt a) (W.source e) e :=
    fun old => absent (Or.inl ⟨e,rfl,rfl,old⟩)
  rcases new_branch_stages_connect_or_absorbs run event noMark marked with
    ⟨tag,queued⟩ | ⟨tag,tail,level,core,mode,service,head,guard,reply⟩
  · exact ⟨tag,fun old => noMark (network_connect_sound.stateAt run a (W.source e) e tag old),queued⟩
  · have opposite := (inbox_connect_has_remote_branch run a (head ▸ List.mem_cons_self ..)).2
    have reverseMarked : HasBranch (r.stateAt a) (W.source (W.reverse e)) (W.reverse e) := by
      rw [W.source_reverse]
      exact opposite
    exact (absent (Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,(W.source_reverse e) ▸ reverseMarked⟩)).elim

/-- If all earlier fresh staging events select a minimum exit, all
actual Branch marks at the boundary lie in a fixed minimum tree.
The argument needs no separate Branch forest or join-certificate
premise. -/
theorem branch_graph_le_minimum_tree_of_certified_staging [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (staging : ∀ a < n, ∀ e tag action state, r.events.get? a = some (action,state) →
      (e,Packet.connect tag) ∉ (r.stateAt a (.inl (W.source e))).outbox →
      (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox →
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e)) :
    BranchGraph W (r.stateAt n) ≤ T := by
  induction n with
  | zero =>
    intro u v edge
    have noMark (e : Port) : ¬ HasBranch (r.stateAt 0) (W.source e) e := by
      have initialized : r.start (.inl (W.source e)) = initial := run.1 (.inl (W.source e))
      simp [Path.stateAt,HasBranch,initialized,initial]
    rcases edge with ⟨e,source,_,marked⟩ | ⟨e,source,_,marked⟩ <;> exact (noMark e (source.symm ▸ marked)).elim
  | succ a ih =>
    have earlier := ih (fun j ja => staging j (ja.trans (Nat.lt_succ_self a)))
    cases event : r.events.get? a with
    | none => simpa only [Path.stateAt,event] using earlier
    | some sent =>
      obtain ⟨action,state⟩ := sent
      simp only [Path.stateAt,event]
      rcases branch_graph_step_eq_or_add_edge W run event with same | ⟨e,absent,marked,expanded⟩
      · rwa [same]
      · obtain ⟨tag,old,queued⟩ := fresh_branch_edge_has_connect_staging run event absent marked
        have openLink : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) :=
          fun joined => absent (completed_join_graph_le_branch W run a joined)
        obtain ⟨available,crossing,lightest⟩ := staging a (Nat.lt_succ_self a) e tag action state
          event old queued openLink
        have belongs := lightest_cut_edge_mem minimum distinct
          {v | (CompletedJoinGraph W r a).Reachable (W.source e) v}
          (Reachable.refl _) crossing available lightest
        rw [expanded]
        exact sup_le earlier ((edge_le_iff (G := T)).2 (Or.inr belongs))


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSUpperDenialHistory
import DistributedAlgorithms.IOA.AsyncGHSExceptionNormalization
import DistributedAlgorithms.IOA.AsyncGHSProbeOverlapRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Unpacks any `JoinLevelObstruction W.toLinks r e l stage obs` into either
an earlier installed-level drop strictly before `obs` (from receiver
`LevelDropsBetween`), or an earlier `SettledAbsorption` strictly before
`stage` whose root lies in `W.source e`'s completed component at the
obstructing `.settled` installation `k < stage`. -/
theorem JoinLevelObstruction.drop_or_settled_absorption
    (run : r.IsExecution (network W.toLinks))
    {e l stage obs n}
    (stageLt : stage < obs)
    (obsLt : obs < n)
    (obstruction : JoinLevelObstruction W.toLinks r e l stage obs)
    (earlier : ∀ m < n, BoundaryCertificate W r m) :
    (∃ z < obs, ∃ x, (r.stateAt (z+1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
    (∃ k < stage, ∃ root absorbed tag core, absorbed < k ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed tag core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) (W.source e)) := by
  obtain ⟨j,jLt,x,drop | ⟨_,k,_,kj,u,p,tag,core,tail,ev,head,_⟩⟩ := obstruction
  · obtain ⟨z,_,zLt,dec⟩ := drop
    exact Or.inl ⟨z,zLt,W.target e,dec⟩
  · have kLtStage : k < stage := kj.trans jLt
    have kLtN : k < n := kLtStage.trans (stageLt.trans obsLt)
    have owner : W.source p = W.source e :=
      (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
    obtain ⟨d,dk,_,_,_,recv⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨s,sd,_,sent,_⟩ := receive_has_wire_occurrence run recv
    have sLtK : s < k := sd.trans dk
    have chain := sent_settled_initiate_has_chain run s sent rfl
    obtain ⟨root,absorbed,absLt,⟨abs⟩,path⟩ := chain.connected_root run sLtK
    have linked : InitiatesUseCompletedLinks W r k :=
      fun a ak => (earlier a (ak.trans kLtN)).completedInitiate
    have toTarget : (CompletedJoinGraph W r k).Reachable (W.source root) (W.target (W.reverse p)) :=
      linked.reachable le_rfl path
    rw [W.target_reverse,owner] at toTarget
    exact Or.inr ⟨k,kLtStage,root,absorbed,tag,core,absLt.trans sLtK,⟨abs⟩,toTarget⟩

/-- Shrinks `certified_prefix_rank_upper_failure_has_physical_history` by
discharging `JoinLevelObstruction` via `drop_or_settled_absorption` (retaining
the obstructing port `p` and component reachability at the `.settled`
installation `k`) and normalizing the off-core reciprocal rank-rise join `e`
at `j`: `e` lies on one side of `root`'s bridge cut and either reduces back to
an earlier drop or component-attached `SettledAbsorption` (when `W.source e`
is strictly higher-ranked than `W.target e`) or satisfies
`completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e)`. -/
theorem certified_prefix_rank_upper_failure_has_drop_settled_or_bounded_off_core
    [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (earlier : ∀ k < n+1, BoundaryCertificate W r k)
    (excess : completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level) :
    (∃ z < n, ∃ x, (r.stateAt (z+1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
    (∃ p k root absorbed tag core, absorbed < k ∧ k < n ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed tag core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) (W.source p)) ∨
    (∃ root h j b, h < j ∧ j < b ∧ b < n ∧
      JoinCompletedAt W.toLinks r root h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
      (∀ k, h+1 ≤ k → k ≤ j → completedLevels W r k (W.source root) =
        completedLevels W r (h+1) (W.source root)) ∧
      completedLevels W r (h+1) (W.source root) < completedLevels W r (j+1) (W.source root) ∧
      ∃ e, JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) ∧
        let cut := (CompletedJoinGraph W r (j+1)).deleteEdges {s(W.source root,W.target root)}
        (cut.Reachable (W.source root) (W.source e) ∧ cut.Reachable (W.source root) (W.target e)) ∨
        (cut.Reachable (W.target root) (W.source e) ∧ cut.Reachable (W.target root) (W.target e))) := by
  have staging k (kn : k < n) e tag action state atEvent absent queued missing :=
    ((earlier k (kn.trans (Nat.lt_succ_self _))).staging e tag
      ⟨action,state,atEvent,absent,queued,missing⟩).1
  have included : BranchGraph W (r.stateAt n) ≤ T :=
    branch_graph_le_minimum_tree_of_certified_staging run minimum distinct staging
  have forest : (BranchGraph W (r.stateAt n)).IsAcyclic := minimum.1.2.isAcyclic.anti included
  rcases certified_prefix_rank_upper_failure_has_physical_history
      run distinct onePort minimum earlier excess with
    drop | ⟨p,h,a,stage,tag,t,sa,ah,hn,_,obs⟩ |
    ⟨root,h,j,b,hj,jb,bn,first,fresh,stable,higher,e,done,missing,meets⟩
  · exact Or.inl drop
  · rcases obs.drop_or_settled_absorption run (sa.trans ah) (hn.trans (Nat.lt_succ_self n)) earlier with
      ⟨z,zh,x,dec⟩ | ⟨k,kLt,root,absorbed,tag',core,absLt,abs,reach⟩
    · exact Or.inl ⟨z,zh.trans hn,x,dec⟩
    · exact Or.inr (Or.inl ⟨p,k,root,absorbed,tag',core,absLt,
        (kLt.trans (sa.trans ah)).trans hn,abs,reach⟩)
  · have jn : j < n := jb.trans bn
    by_cases highSrc : completedLevels W r j (W.target e) < completedLevels W r j (W.source e)
    · obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort jn done missing
        forest (fun k kn => earlier k (kn.trans (Nat.lt_succ_self n)))
      have forestJ : (BranchGraph W (r.stateAt j)).IsAcyclic :=
        forest.anti (branch_graph_mono W run.2 jn.le)
      obtain ⟨_,stage,stageLt,_,_,_,_,obs⟩ :=
        cert.higher_rank_source_has_prior_obstruction run distinct onePort done missing forestJ
          (fun k kj => (earlier k ((kj.trans jn).trans (Nat.lt_succ_self n))).completedInitiate)
          (fun k kj => (earlier k ((kj.trans_lt jn).trans (Nat.lt_succ_self n))).counts)
          ((earlier j (jn.trans (Nat.lt_succ_self n))).upper (W.target e)) highSrc
      have stageLtJ : stage < j := stageLt.trans (cert.beforeDelivery.trans cert.beforeService)
      rcases obs.drop_or_settled_absorption run stageLtJ (jn.trans (Nat.lt_succ_self n)) earlier with
        ⟨z,zj,x,dec⟩ | ⟨k,kLt,root',absorbed,tag',core,absLt,abs,reach⟩
      · exact Or.inl ⟨z,zj.trans jn,x,dec⟩
      · exact Or.inr (Or.inl ⟨e,k,root',absorbed,tag',core,absLt,
          (kLt.trans stageLtJ).trans jn,abs,reach⟩)
    · have leSrc : completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) :=
        Nat.le_of_not_gt highSrc
      have old : (CompletedJoinGraph W r j).Adj (W.source root) (W.target root) :=
        Or.inl ⟨root,rfl,rfl,h,hj,first⟩
      have tree : (CompletedJoinGraph W r (j+1)).IsAcyclic :=
        (forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt jn))).anti
          (completed_join_graph_le_branch W run (j+1))
      exact Or.inr (Or.inr ⟨root,h,j,b,hj,jb,bn,first,fresh,stable,higher,e,done,missing,leSrc,
        fresh_join_after_old_edge_stays_on_one_side old done missing meets tree⟩)

/-- Eliminates `JoinLevelObstruction` from
`first_premature_initiate_reduces_to_physical_exception` via
`JoinLevelObstruction.drop_or_settled_absorption`, reducing Component 2
(`completedInitiate`) of `BoundaryCertificate` to an earlier installed-level
drop, lower-tag `Connect` handler, direct `SettledAbsorption` at `(l, f)`,
obstruction-discharged component-attached `SettledAbsorption` at its own
`(tag, core)`, or off-core searching wave with completed-rank rise. -/
theorem first_premature_initiate_reduces_to_drop_settled_or_off_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n e l f mode t}
    (sent : r.events.get? n = some (.send e (.initiate l f mode),t))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ m < n, BoundaryCertificate W r m)
    (upperN : (r.stateAt n (.inl (W.source e))).level ≤ completedLevels W r n (W.source e))
    (supported : ∀ b < n, ∀ p tag s, r.events.get? b = some (.send p (.connect tag),s) →
      ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p) ∧
        tag = completedLevels W r b (W.source p))
    (previous : ∀ j < n, ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p) :
    (∃ d < n, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ b < n, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ root absorbed, absorbed < n ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
    (∃ p k root absorbed tag core, absorbed < k ∧ k < n ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed tag core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) (W.source p)) ∨
    (∃ m < n, ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage l f last ∧
      completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root)) := by
  rcases first_premature_initiate_reduces_to_physical_exception
      run distinct onePort sent uncompleted forest earlier upperN supported previous with
    drop | ⟨p,h,a,stage,tag,s,sa,ah,hn,_,obs⟩ | lowConnect | settledDirect | offCore
  · exact Or.inl drop
  · rcases obs.drop_or_settled_absorption run (sa.trans ah) hn earlier with
      ⟨z,zh,x,dec⟩ | ⟨k,kLt,root,absorbed,tag',core,absLt,abs,reach⟩
    · exact Or.inl ⟨z,zh.trans hn,x,dec⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,k,root,absorbed,tag',core,absLt,
        (kLt.trans (sa.trans ah)).trans hn,abs,reach⟩)))
  · exact Or.inr (Or.inl lowConnect)
  · exact Or.inr (Or.inr (Or.inl settledDirect))
  · exact Or.inr (Or.inr (Or.inr (Or.inr offCore)))


end DistributedAlgorithms.GHS.Protocol


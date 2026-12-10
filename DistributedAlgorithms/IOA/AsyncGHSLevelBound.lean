import DistributedAlgorithms.IOA.AsyncGHSLeaderElection

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem two_pow_joinedLevel_le (a b : Nat) :
    2 ^ joinedLevel a b ≤ 2 ^ a + 2 ^ b := by
  unfold joinedLevel
  split
  · rename_i eq
    subst eq
    rw [Nat.pow_succ,Nat.mul_two]
  · by_cases hle : a ≤ b
    · rw [max_eq_right hle]
      exact Nat.le_add_left _ _
    · rw [max_eq_left (Nat.le_of_not_le hle)]
      exact Nat.le_add_right _ _

/-- Exact §15.5.6 exponential component-size invariant on actual GHS
executions: under Branch forestness, every completed component of logical
level `L = completedLevels W r n x` contains at least `2 ^ L` vertices. -/
theorem completedLevels_two_pow_le_component_card [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) (n : Nat)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (x : Node)
    [DecidablePred fun y => (CompletedJoinGraph W r n).Reachable x y] :
    2 ^ completedLevels W r n x ≤
      (Finset.univ.filter fun y => (CompletedJoinGraph W r n).Reachable x y).card := by
  classical
  convert_to 2 ^ completedLevels W r n x ≤
      (Finset.univ.filter fun y => (CompletedJoinGraph W r n).Reachable x y).card
  induction n generalizing x with
  | zero =>
      simp only [completedLevels,Nat.pow_zero]
      exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ x,Reachable.refl x⟩⟩
  | succ n ih =>
      have forestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
        forest.anti (branch_graph_mono W run.2 (Nat.le_succ n))
      rcases completed_join_graph_step W (r := r) (n := n) with unchanged | ⟨e,done,fresh,step⟩
      · have levEq : completedLevels W r (n+1) x = completedLevels W r n x :=
          congrFun (completedLevels_at_unchanged_graph W unchanged) x
        rw [levEq]
        refine (ih forestN x).trans (Finset.card_le_card fun y hy => ?_)
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ y,unchanged.symm ▸ hy.2⟩
      · have compForestSucc : (CompletedJoinGraph W r (n+1)).IsAcyclic :=
          forest.anti (completed_join_graph_le_branch W run (n+1))
        have adjSucc : (CompletedJoinGraph W r (n+1)).Adj (W.source e) (W.target e) :=
          Or.inl ⟨e,rfl,rfl,n,Nat.lt_succ_self n,done⟩
        have apart : ¬ (CompletedJoinGraph W r n).Reachable (W.source e) (W.target e) := by
          intro reach
          have bridge := isAcyclic_iff_forall_adj_isBridge.mp compForestSucc adjSucc
          have subDel : CompletedJoinGraph W r n ≤
              (CompletedJoinGraph W r (n+1)).deleteEdges {s(W.source e,W.target e)} := by
            intro u v huv
            refine ⟨by rw [step]; exact Or.inl huv,?_⟩
            intro mem
            have eqSym : s(u,v) = s(W.source e,W.target e) := mem.1
            rcases Sym2.eq_iff.mp eqSym with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact fresh huv
            · exact fresh huv.symm
          exact (isBridge_iff.mp bridge) (reach.mono subDel)
        rw [completedLevels_at_fresh_join W done fresh]
        unfold joinedLevels
        by_cases inComp : (CompletedJoinGraph W r n).Reachable (W.source e) x ∨
            (CompletedJoinGraph W r n).Reachable (W.target e) x
        · rw [ite_eq_left inComp]
          let Cu := Finset.univ.filter fun y => (CompletedJoinGraph W r n).Reachable (W.source e) y
          let Cv := Finset.univ.filter fun y => (CompletedJoinGraph W r n).Reachable (W.target e) y
          let Cx := Finset.univ.filter fun y => (CompletedJoinGraph W r (n+1)).Reachable x y
          have disj : Disjoint Cu Cv := by
            rw [Finset.disjoint_filter]
            intro y _ hyu hyv
            exact apart (hyu.trans hyv.symm)
          have subUnion : Cu ∪ Cv ⊆ Cx := by
            intro y hy
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ y,?_⟩
            have monoN : CompletedJoinGraph W r n ≤ CompletedJoinGraph W r (n+1) :=
              completed_join_graph_mono W (Nat.le_succ n)
            have xToU : (CompletedJoinGraph W r (n+1)).Reachable x (W.source e) := by
              rcases inComp with ux | vx
              · exact ux.symm.mono monoN
              · exact (vx.symm.mono monoN).trans adjSucc.symm.reachable
            rcases Finset.mem_union.mp hy with hyu | hyv
            · exact xToU.trans ((Finset.mem_filter.mp hyu).2.mono monoN)
            · exact xToU.trans (adjSucc.reachable.trans ((Finset.mem_filter.mp hyv).2.mono monoN))
          have hCard : Cu.card + Cv.card ≤ Cx.card := by
            rw [← Finset.card_union_of_disjoint disj]
            exact Finset.card_le_card subUnion
          have hu := ih forestN (W.source e)
          have hv := ih forestN (W.target e)
          have hpow := two_pow_joinedLevel_le
            (completedLevels W r n (W.source e)) (completedLevels W r n (W.target e))
          exact hpow.trans ((Nat.add_le_add hu hv).trans hCard)
        · rw [ite_eq_right inComp]
          have hSub : (Finset.univ.filter fun y => (CompletedJoinGraph W r n).Reachable x y) ⊆
              (Finset.univ.filter fun y => (CompletedJoinGraph W r (n+1)).Reachable x y) := by
            intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨Finset.mem_univ y,hy.2.mono (completed_join_graph_mono W (Nat.le_succ n))⟩
          exact (ih forestN x).trans (Finset.card_le_card hSub)

/-- Every logical level `completedLevels W r n x` satisfies
`2 ^ (completedLevels W r n x) ≤ Fintype.card Node`. -/
theorem completedLevels_two_pow_le_card [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) (n : Nat)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (x : Node) :
    2 ^ completedLevels W r n x ≤ Fintype.card Node := by
  classical
  exact (completedLevels_two_pow_le_component_card run n forest x).trans
    (Finset.card_filter_le (Finset.univ : Finset Node) _)

/-- Every logical level `completedLevels W r n x` is bounded by
`Nat.log 2 (Fintype.card Node)`. -/
theorem completedLevels_le_log2_card [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) (n : Nat)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (x : Node) :
    completedLevels W r n x ≤ Nat.log 2 (Fintype.card Node) :=
  Nat.le_log_of_pow_le (by decide) (completedLevels_two_pow_le_card run n forest x)

/-- Under `BoundaryCertificate.upper`, every node's actual installed
level at step `n` is bounded by `Nat.log 2 (Fintype.card Node)`. -/
theorem installed_level_le_log2_card [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) (n : Nat)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (upper : (r.stateAt n (.inl x)).level ≤ completedLevels W r n x) :
    (r.stateAt n (.inl x)).level ≤ Nat.log 2 (Fintype.card Node) :=
  upper.trans (completedLevels_le_log2_card run n forest x)


end DistributedAlgorithms.GHS.Protocol


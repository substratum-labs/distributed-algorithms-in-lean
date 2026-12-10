import DistributedAlgorithms.IOA.AsyncGHSHighInitiateCoreCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- With a valid prestate upper bound, a poststate excess identifies the
exact installation and its over-high inbox tag. A Connect completion
cannot occur in that same step. -/
theorem next_rank_upper_failure_has_high_initiate
    (run : r.IsExecution (network W.toLinks))
    {n i}
    (bounded : (r.stateAt n (.inl i)).level ≤ completedLevels W r n i)
    (excess : completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level) :
    ∃ p l f m tail t,
      r.events.get? n = some (.internal i (),t) ∧
      (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail ∧
      (r.stateAt (n+1) (.inl i)).level = l ∧
      completedLevels W r n i < l ∧
      CompletedJoinGraph W r (n+1) = CompletedJoinGraph W r n := by
  have threshold := bounded.trans (completedLevels_mono W (Nat.le_succ n) i)
  obtain ⟨j,fromN,toNext,_,t,p,l,f,m,tail,event,head,level,high⟩ :=
    level_threshold_crossing_has_initiate run (Nat.le_succ n)
      (Nat.lt_succ_of_le threshold) (Nat.succ_le_of_lt excess)
  have same : j = n := Nat.le_antisymm (Nat.le_of_lt_succ toNext) fromN
  subst j
  have after : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
  have unchanged := completed_graph_unchanged_at_initiate_installation (W := W) event head
  have atLeast := (completedLevels_mono W (Nat.le_succ n) i).trans_lt (Nat.lt_of_succ_le high)
  exact ⟨p,l,f,m,tail,t,event,head,after ▸ level,atLeast,unchanged⟩

/-- At an upper-bound failure over a certified prefix, the physical
handler and excess tag are explicit. The least-boundary induction
only needs to rule out the identified earlier drop and parent cases. -/
theorem certified_prefix_rank_upper_failure_has_prior_exception
    [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (earlier : ∀ k < n+1, BoundaryCertificate W r k)
    (excess : completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level) :
    ∃ p l f m tail t,
      r.events.get? n = some (.internal i (),t) ∧
      (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail ∧
      (r.stateAt (n+1) (.inl i)).level = l ∧
      completedLevels W r n i < l ∧
      CompletedJoinGraph W r (n+1) = CompletedJoinGraph W r n ∧
      ((∃ z < n, ∃ x, (r.stateAt (z+1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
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
                JoinLevelObstruction W.toLinks r root cert.tag z first))) := by
  obtain ⟨p,l,f,m,tail,t,event,head,installed,high,unchanged⟩ :=
    next_rank_upper_failure_has_high_initiate run ((earlier n (Nat.lt_succ_self _)).upper i) excess
  have staging k (kn : k < n) e tag action state atEvent absent queued missing :=
    ((earlier k (kn.trans (Nat.lt_succ_self _))).staging e tag
      ⟨action,state,atEvent,absent,queued,missing⟩).1
  have included : BranchGraph W (r.stateAt n) ≤ T :=
    branch_graph_le_minimum_tree_of_certified_staging run minimum distinct staging
  exact ⟨p,l,f,m,tail,t,event,head,installed,high,unchanged,
    high_initiate_requires_prior_drop_or_parent_exception run distinct onePort head
      (minimum.1.2.isAcyclic.anti included) (fun k kn => earlier k (kn.trans (Nat.lt_succ_self _))) high⟩


end DistributedAlgorithms.GHS.Protocol


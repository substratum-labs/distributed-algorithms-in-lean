import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapJoin
import DistributedAlgorithms.IOA.AsyncGHSCompletedLevels

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A positive logical rank is created by the first physical completion of
an edge between two components at the same preceding rank. -/
structure CompletedRankOrigin (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (stage rank : Nat) : Prop where
  completed : JoinCompletedAt W.toLinks r e stage
  fresh : ¬ (CompletedJoinGraph W r stage).Adj (W.source e) (W.target e)
  equalBelow : completedLevels W r stage (W.source e) = completedLevels W r stage (W.target e)
  successor : rank = completedLevels W r stage (W.source e) + 1

omit [DecidableEq Node] in
theorem CompletedRankOrigin.rank_at_source
    {e stage rank} (origin : CompletedRankOrigin W r e stage rank) :
    completedLevels W r (stage+1) (W.source e) = rank := by
  classical
  rw [completedLevels_at_fresh_join W origin.completed origin.fresh]
  unfold joinedLevels joinedLevel
  rw [ite_eq_left (Or.inl (Reachable.refl _)), ite_eq_left origin.equalBelow, origin.successor]

omit [DecidableEq Node] in
theorem CompletedRankOrigin.edge_after
    {e stage rank n} (origin : CompletedRankOrigin W r e stage rank) (prior : stage < n) :
    (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) :=
  Or.inl ⟨e, rfl, rfl, stage, prior, origin.completed⟩

omit [DecidableEq Node] in
theorem CompletedRankOrigin.stage_before_present
    {e stage rank n} (origin : CompletedRankOrigin W r e stage rank)
    (present : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e)) : stage < n := by
  by_contra! after
  exact origin.fresh (completed_join_graph_mono W after present)

omit [DecidableEq Node] in
/-- Every positive completed-component rank comes from an actual equal-rank
merge. An unequal merge retains the origin of the higher-ranked side. -/
theorem positive_completed_rank_has_origin
    (n : Nat) (x : Node) (positive : 0 < completedLevels W r n x) :
    ∃ e stage, stage < n ∧ CompletedRankOrigin W r e stage (completedLevels W r n x) ∧
      (CompletedJoinGraph W r n).Reachable x (W.source e) := by
  classical
  induction n generalizing x with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ n ih =>
    rcases completed_join_graph_step W (r := r) (n := n) with same |
      ⟨e, done, fresh, step⟩
    · rw [completedLevels_at_unchanged_graph W same] at positive ⊢
      obtain ⟨q, j, jn, origin, path⟩ := ih x positive
      exact ⟨q, j, jn.trans (Nat.lt_succ_self _), origin, same.symm ▸ path⟩
    · let H := CompletedJoinGraph W r n
      let left := completedLevels W r n (W.source e)
      let right := completedLevels W r n (W.target e)
      have levelEq : completedLevels W r (n+1) x =
          joinedLevels H (completedLevels W r n) (W.source e) (W.target e) (joinedLevel left right) x := by
        rw [completedLevels_at_fresh_join W done fresh]
      have oldToNew := completed_join_graph_mono W (r := r) (Nat.le_succ n)
      have edgeHere : (CompletedJoinGraph W r (n+1)).Adj (W.source e) (W.target e) :=
        Or.inl ⟨e, rfl, rfl, n, Nat.lt_succ_self n, done⟩
      by_cases attached : H.Reachable (W.source e) x ∨ H.Reachable (W.target e) x
      · have newLevel : completedLevels W r (n+1) x = joinedLevel left right :=
          by simpa only [joinedLevels, ite_eq_left attached] using levelEq
        have toLeft : (CompletedJoinGraph W r (n+1)).Reachable x (W.source e) := by
          rcases attached with l | q
          · exact (l.mono oldToNew).symm
          · exact (q.mono oldToNew).symm.trans edgeHere.symm.reachable
        by_cases balanced : left = right
        · have rankEq : completedLevels W r (n+1) x = left + 1 :=
            newLevel.trans (ite_eq_left balanced)
          exact ⟨e, n, Nat.lt_succ_self _, ⟨done, fresh, balanced, rankEq⟩, toLeft⟩
        · have rankEq : completedLevels W r (n+1) x = max left right :=
            newLevel.trans (ite_eq_right balanced)
          rcases le_total left right with higherRight | higherLeft
          · rw [max_eq_right higherRight] at rankEq
            change completedLevels W r (n+1) x = completedLevels W r n (W.target e) at rankEq
            obtain ⟨q, j, jn, origin, path⟩ := ih (W.target e) (rankEq ▸ positive)
            exact ⟨q, j, jn.trans (Nat.lt_succ_self _), rankEq.symm ▸ origin,
              (toLeft.trans edgeHere.reachable).trans (path.mono oldToNew)⟩
          · rw [max_eq_left higherLeft] at rankEq
            change completedLevels W r (n+1) x = completedLevels W r n (W.source e) at rankEq
            obtain ⟨q, j, jn, origin, path⟩ := ih (W.source e) (rankEq ▸ positive)
            exact ⟨q, j, jn.trans (Nat.lt_succ_self _), rankEq.symm ▸ origin,
              toLeft.trans (path.mono oldToNew)⟩
      · have unchanged : completedLevels W r (n+1) x = completedLevels W r n x :=
          by simpa only [joinedLevels, ite_eq_right attached] using levelEq
        obtain ⟨q, j, jn, origin, path⟩ := ih x (unchanged ▸ positive)
        exact ⟨q, j, jn.trans (Nat.lt_succ_self _), unchanged.symm ▸ origin, path.mono oldToNew⟩

omit [DecidableEq Node] in
/-- A component already at the new rank cannot be brought in as one side
of an equal merge creating that same rank. -/
private theorem CompletedRankOrigin.older_cannot_join_birth
    {e p a j rank} (earlier : CompletedRankOrigin W r e a rank)
    (birth : CompletedRankOrigin W r p j rank) (aj : a < j)
    (step : CompletedJoinGraph W r (j+1) =
      CompletedJoinGraph W r j ⊔ edge (W.source p) (W.target p))
    (meet : (CompletedJoinGraph W r (j+1)).Reachable (W.source e) (W.source p)) :
    False := by
  have rankBound := completedLevels_mono W (r := r) (show a+1 ≤ j from aj) (W.source e)
  rw [earlier.rank_at_source] at rankBound
  have cannotReach (left : (CompletedJoinGraph W r j).Reachable
      (W.source e) (W.source p)) : False := by
    have equal := completedLevels_eq_of_reachable W left
    have makes := birth.successor
    omega
  by_cases connected : (CompletedJoinGraph W r j).Reachable (W.source e) (W.source p)
  · exact cannotReach connected
  · rcases across_single_edge (step ▸ meet) connected with ⟨left, _⟩ | ⟨right, _⟩
    · exact cannotReach left
    · have equal := completedLevels_eq_of_reachable W right
      have pred := birth.equalBelow
      have makes := birth.successor
      omega

/-- Two equal-rank origins cannot coexist at that rank unless they are
the same physical completion. The first boundary joining two distinct
origins either contradicts one origin's equal merge or strictly raises rank. -/
theorem completed_rank_origin_unique
    (run : r.IsExecution (network W.toLinks)) {n x p q a b rank}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (observed : completedLevels W r n x = rank)
    (first : CompletedRankOrigin W r p a rank) (an : a < n)
    (second : CompletedRankOrigin W r q b rank) (bn : b < n)
    (onFirst : (CompletedJoinGraph W r n).Reachable x (W.source p))
    (onSecond : (CompletedJoinGraph W r n).Reachable x (W.source q)) :
    a = b ∧ p = q := by
  let H := CompletedJoinGraph W r n
  have together : CoreEdgesTogether W H p q :=
    ⟨first.edge_after an, second.edge_after bn, onFirst.symm.trans onSecond⟩
  obtain ⟨overlap⟩ := first_core_overlap_has_connect_completion W run forest together
  let j := overlap.service
  let e := overlap.port
  let old := CompletedJoinGraph W r j
  let new := CompletedJoinGraph W r (j+1)
  have pBy : a ≤ j := Nat.le_of_lt_succ (first.stage_before_present overlap.together.1)
  have qBy : b ≤ j := Nat.le_of_lt_succ (second.stage_before_present overlap.together.2.1)
  have sameEvent (eq : a = b) : a = b ∧ p = q := by
    subst b
    exact ⟨rfl, completed_join_event_unique first.completed second.completed⟩
  by_cases pNow : a = j
  · by_cases qNow : b = j
    · exact sameEvent (pNow.trans qNow.symm)
    · have done : JoinCompletedAt W.toLinks r p j := pNow ▸ first.completed
      have pPort : p = e := completed_join_event_unique done overlap.completed
      have step : CompletedJoinGraph W r (a+1) =
          CompletedJoinGraph W r a ⊔ edge (W.source p) (W.target p) := by
        simpa only [pNow, pPort] using overlap.step
      have meet : (CompletedJoinGraph W r (a+1)).Reachable (W.source q) (W.source p) := by
        rw [pNow]
        exact overlap.together.2.2.symm
      have before : b < a := by rw [pNow]; exact lt_of_le_of_ne qBy qNow
      exact (second.older_cannot_join_birth first before step meet).elim
  · by_cases qNow : b = j
    · have done : JoinCompletedAt W.toLinks r q j := qNow ▸ second.completed
      have qPort : q = e := completed_join_event_unique done overlap.completed
      have step : CompletedJoinGraph W r (b+1) =
          CompletedJoinGraph W r b ⊔ edge (W.source q) (W.target q) := by
        simpa only [qNow, qPort] using overlap.step
      have meet : (CompletedJoinGraph W r (b+1)).Reachable (W.source p) (W.source q) := by
        rw [qNow]
        exact overlap.together.2.2
      have before : a < b := by rw [qNow]; exact lt_of_le_of_ne pBy pNow
      exact (first.older_cannot_join_birth second before step meet).elim
    · have pa := lt_of_le_of_ne pBy pNow
      have qb := lt_of_le_of_ne qBy qNow
      have oldMissing : ¬ old.Reachable (W.source p) (W.source q) :=
        fun connected => overlap.first j le_rfl ⟨first.edge_after pa, second.edge_after qb, connected⟩
      have pRank := completedLevels_mono W (r := r) (show a+1 ≤ j from pa) (W.source p)
      have qRank := completedLevels_mono W (r := r) (show b+1 ≤ j from qb) (W.source q)
      rw [first.rank_at_source] at pRank
      rw [second.rank_at_source] at qRank
      have postPath := overlap.together.2.2
      rw [overlap.step] at postPath
      rcases across_single_edge postPath oldMissing with ⟨left, right⟩ | ⟨left, right⟩
      · have higher := successor_le_completedLevel_at_fresh_join W overlap.completed overlap.fresh
          ((completedLevels_eq_of_reachable W left) ▸ pRank)
          ((completedLevels_eq_of_reachable W right.symm) ▸ qRank)
        have grow := completedLevels_mono W (r := r) (show j+1 ≤ n from overlap.before) (W.target e)
        have towards := (right.mono (completed_join_graph_mono W (r := r) overlap.before.le)).trans onSecond.symm
        rw [completedLevels_eq_of_reachable W towards, observed] at grow
        change rank+1 ≤ completedLevels W r (j+1) (W.target e) at higher
        omega
      · have higher := successor_le_completedLevel_at_fresh_join W overlap.completed overlap.fresh
          ((completedLevels_eq_of_reachable W right.symm) ▸ qRank)
          ((completedLevels_eq_of_reachable W left) ▸ pRank)
        have grow := completedLevels_mono W (r := r) (show j+1 ≤ n from overlap.before) (W.target e)
        have towards := (left.mono (completed_join_graph_mono W (r := r) overlap.before.le)).symm.trans onFirst.symm
        rw [completedLevels_eq_of_reachable W towards, observed] at grow
        change rank+1 ≤ completedLevels W r (j+1) (W.target e) at higher
        omega


end DistributedAlgorithms.GHS.Protocol


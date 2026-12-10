import DistributedAlgorithms.IOA.AsyncGHSMergeAbsorb
import DistributedAlgorithms.IOA.AsyncGHSCompletedJoinGraph

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Port]

def joinedLevel (a b : Nat) : Nat :=
  if a = b then a+1 else max a b

private theorem left_le_joinedLevel (a b : Nat) : a ≤ joinedLevel a b := by
  unfold joinedLevel
  split
  · exact Nat.le_succ _
  · exact le_max_left ..

private theorem right_le_joinedLevel (a b : Nat) : b ≤ joinedLevel a b := by
  unfold joinedLevel
  split
  · rename_i same
    exact same.symm.le.trans (Nat.le_succ _)
  · exact le_max_right ..

private theorem succ_le_joinedLevel {a b k : Nat} (left : k ≤ a) (right : k ≤ b) :
    k+1 ≤ joinedLevel a b := by
  unfold joinedLevel
  split
  · omega
  · have lowerA := le_max_left a b
    have lowerB := le_max_right a b
    omega

/-- Apply the abstract level update at each first physical Connect
completion. This defines the logical levels of the observed completed
graph independently of whether those choices have least-exit certificates. -/
noncomputable def completedLevels (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) : Nat → Node → Nat
  | 0 => fun _ => 0
  | n+1 => by
    classical
    exact if fresh : ∃ e, JoinCompletedAt W.toLinks r e n ∧
        ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) then
      let e := Classical.choose fresh
      let H := CompletedJoinGraph W r n
      let levels := completedLevels W r n
      joinedLevels H levels (W.source e) (W.target e)
        (joinedLevel (levels (W.source e)) (levels (W.target e)))
    else completedLevels W r n

theorem completedLevels_at_fresh_join (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {n e}
    (completed : JoinCompletedAt W.toLinks r e n)
    (missing : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e)) :
    let levels := completedLevels W r n
    completedLevels W r (n+1) = joinedLevels (CompletedJoinGraph W r n)
      levels (W.source e) (W.target e) (joinedLevel (levels (W.source e)) (levels (W.target e))) := by
  classical
  have fresh : ∃ e, JoinCompletedAt W.toLinks r e n ∧
      ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) :=
    ⟨e,completed,missing⟩
  rw [completedLevels, dite_eq_left fresh]
  have equal := completed_join_event_unique (Classical.choose_spec fresh).1 completed
  simp only [equal]

theorem completedLevels_at_unchanged_graph (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {n}
    (unchanged : CompletedJoinGraph W r (n+1) = CompletedJoinGraph W r n) :
    completedLevels W r (n+1) = completedLevels W r n := by
  classical
  rw [completedLevels]
  split
  · rename_i fresh
    exfalso
    obtain ⟨e,completed,missing⟩ := fresh
    have edge : (CompletedJoinGraph W r (n+1)).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,n,Nat.lt_succ_self n,completed⟩
    exact missing (unchanged ▸ edge)
  · rfl

theorem completedLevels_eq_of_reachable (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {n x y}
    (connected : (CompletedJoinGraph W r n).Reachable x y) :
    completedLevels W r n x = completedLevels W r n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n earlier =>
    rcases completed_join_graph_step W (r := r) (n := n) with same | ⟨e,complete,fresh,step⟩
    · rw [completedLevels_at_unchanged_graph W same]
      exact earlier (same ▸ connected)
    · rw [completedLevels_at_fresh_join W complete fresh]
      exact join_preserves_component_levels (fun x y => earlier (x := x) (y := y))
        x y (step ▸ connected)

theorem completedLevels_mono (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {a b} (ordered : a ≤ b) (i : Node) :
    completedLevels W r a i ≤ completedLevels W r b i := by
  classical
  induction ordered with
  | refl => exact le_rfl
  | @step n earlier ih =>
    refine ih.trans ?_
    rcases completed_join_graph_step W (r := r) (n := n) with same | ⟨e,complete,fresh,step⟩
    · rw [completedLevels_at_unchanged_graph W same]
    · rw [completedLevels_at_fresh_join W complete fresh]
      unfold joinedLevels
      split
      · rename_i attached
        rcases attached with left | right
        · rw [← completedLevels_eq_of_reachable W left]
          exact left_le_joinedLevel ..
        · rw [← completedLevels_eq_of_reachable W right]
          exact right_le_joinedLevel ..
      · exact le_rfl

/-- At a fresh physical Connect completion, if both endpoints' previous
logical levels bound the advertised base level, the new logical level
bounds its successor at the receiving endpoint. -/
theorem successor_le_completedLevel_at_fresh_join (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {n e k}
    (completed : JoinCompletedAt W.toLinks r e n)
    (missing : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (sentBound : k ≤ completedLevels W r n (W.source e))
    (receiverBound : k ≤ completedLevels W r n (W.target e)) :
    k+1 ≤ completedLevels W r (n+1) (W.target e) := by
  classical
  rw [completedLevels_at_fresh_join W completed missing]
  unfold joinedLevels
  rw [ite_eq_left (Or.inr (Reachable.refl _))]
  exact succ_le_joinedLevel sentBound receiverBound

/-- A forest prefix supplies the component-size lower bound for the logical
level independently of the weights and least-exit certificates. -/
theorem pow_completedLevels_le_card [Finite Node] [DecidableEq Node]
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (x : Node) :
    2 ^ completedLevels W r n x ≤ {y | (CompletedJoinGraph W r n).Reachable x y}.ncard := by
  induction n generalizing x with
  | zero =>
    have empty : CompletedJoinGraph W r 0 = ⊥ := by
      ext u v
      constructor
      · rintro (⟨_,_,_,j,before,_⟩ | ⟨_,_,_,j,before,_⟩) <;>
          exact (Nat.not_lt_zero j before).elim
      · exact False.elim
    have singleton : {y | (CompletedJoinGraph W r 0).Reachable x y} = {x} := by
      ext y
      simp [empty,SimpleGraph.reachable_bot,eq_comm]
    rw [singleton,Set.ncard_singleton]
    exact le_rfl
  | succ n earlier =>
    have previous := forest.anti (branch_graph_mono W run.2 (Nat.le_succ n))
    rcases completed_join_graph_step W (r := r) (n := n) with same | ⟨e,complete,fresh,step⟩
    · rw [completedLevels_at_unchanged_graph W same,same]
      exact earlier previous x
    · rw [completedLevels_at_fresh_join W complete fresh,step]
      have separate := first_completed_join_connects_distinct_components W run complete fresh previous
      apply level_bound_after_join separate (earlier previous)
      unfold joinedLevel
      split
      · rename_i same
        rw [← same,pow_succ,Nat.mul_two]
      · rw [max_def]
        split
        · exact Nat.le_add_left ..
        · exact Nat.le_add_right ..


end DistributedAlgorithms.GHS.Protocol


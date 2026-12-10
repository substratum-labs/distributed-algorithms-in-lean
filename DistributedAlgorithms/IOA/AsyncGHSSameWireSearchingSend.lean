import DistributedAlgorithms.IOA.AsyncGHSHaltStaleSameLevelOrigin
import DistributedAlgorithms.IOA.AsyncGHSInitiateStagingCount
import DistributedAlgorithms.IOA.AsyncGHSCoreSeedOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem level_descent_between {i : Node} {a b : Nat} (ordered : a ≤ b)
    (drop : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level) :
    ∃ d, a ≤ d ∧ d < b ∧
      (r.stateAt (d+1) (.inl i)).level < (r.stateAt d (.inl i)).level := by
  induction b with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero ordered
      subst this
      exact (lt_irrefl _ drop).elim
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le ordered with rfl | lt
      · exact (lt_irrefl _ drop).elim
      · have le : a ≤ b := Nat.lt_succ_iff.mp lt
        by_cases step : (r.stateAt (b+1) (.inl i)).level < (r.stateAt b (.inl i)).level
        · exact ⟨b,le,Nat.lt_succ_self b,step⟩
        · have lower : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level :=
            lt_of_le_of_lt (Nat.le_of_not_lt step) drop
          obtain ⟨d,ad,db,desc⟩ := ih le lower
          exact ⟨d,ad,db.trans (Nat.lt_succ_self b),desc⟩

/-- Two strictly ordered physical sends `a1 < a2` of the same searching
`Initiate(hi, f, .searching)` on the same port `e` (under certified
upper bounds and `completedLevels W r a2 (W.source e) = hi`) cannot
share a staging window because `initiate_send_drains_its_port` empties
port `e` at `a1`. The later staging handler `j2` (`a1 < j2 < a2`)
therefore forces either:
1. a strict installed-level drop at `W.source e` before `a2`,
2. a Connect handler on `e` at `j2` (`a1 < j2 < a2`) with `tag < woken.level`,
3. a strictly earlier same-level `.searching` reinstallation at `j2 < a2`
   on `W.source e` from some port `q ≠ e`, or
4. a pre-`a1` `CoreAnnouncementAt` on `e` followed by an off-port
   `Initiate(hi, f, .searching)` on `q ≠ e` at `j2`. -/
theorem two_same_wire_searching_sends_descend_or_expose_exception
    (run : r.IsExecution (network W.toLinks))
    {e a1 a2 hi f v1 v2}
    (ordered : a1 < a2)
    (sent1 : r.events.get? a1 = some (.send e (.initiate hi f .searching),v1))
    (sent2 : r.events.get? a2 = some (.send e (.initiate hi f .searching),v2))
    (rankAt2 : completedLevels W r a2 (W.source e) = hi)
    (earlier : ∀ k < a2, BoundaryCertificate W r k) :
    (∃ d < a2, (r.stateAt (d+1) (.inl (W.source e))).level <
      (r.stateAt d (.inl (W.source e))).level) ∨
    (∃ j2, a1 < j2 ∧ j2 < a2 ∧ ∃ tag u tail,
      r.events.get? j2 = some (.internal (W.source e) (),u) ∧
      (r.stateAt j2 (.inl (W.source e))).inbox = (e,.connect tag) :: tail ∧
      tag < (wake (W.incident (W.source e)) W.weight
        {r.stateAt j2 (.inl (W.source e)) with inbox := tail}).level) ∨
    (∃ j2, a1 < j2 ∧ j2 < a2 ∧ ∃ q u tail, q ≠ e ∧
      r.events.get? j2 = some (.internal (W.source e) (),u) ∧
      (r.stateAt j2 (.inl (W.source e))).inbox = (q,.initiate hi f .searching) :: tail ∧
      (r.stateAt j2 (.inl (W.source e))).level = hi) ∨
    (∃ j1 < a1, CoreAnnouncementAt W.toLinks r e j1 hi ∧
      ∃ j2, a1 < j2 ∧ j2 < a2 ∧ ∃ q u tail, q ≠ e ∧
        r.events.get? j2 = some (.internal (W.source e) (),u) ∧
        (r.stateAt j2 (.inl (W.source e))).inbox = (q,.initiate hi f .searching) :: tail) := by
  obtain ⟨j2,j2LtA2,u2,j2Ev,win2,cases2⟩ := sent_initiate_handler_cases_with_branch run sent2
  have a1LtJ2 : a1 < j2 := by
    by_contra! j2LeA1
    have queued := win2 (a1+1) (Nat.lt_succ_of_le j2LeA1) (Nat.succ_le_of_lt ordered)
    have next1 : r.stateAt (a1+1) = v1 := by simp only [Path.stateAt,sent1]
    rw [next1] at queued
    exact initiate_send_drains_its_port run sent1 hi f .searching queued
  have upperA1 : (r.stateAt a1 (.inl (W.source e))).level ≤ hi := by
    have u1 := (earlier a1 ordered).upper (W.source e)
    have u2 := completedLevels_mono W (r := r) ordered.le (W.source e)
    omega
  have upperJ2 : (r.stateAt j2 (.inl (W.source e))).level ≤ hi := by
    have u1 := (earlier j2 j2LtA2).upper (W.source e)
    have u2 := completedLevels_mono W (r := r) j2LtA2.le (W.source e)
    omega
  rcases cases2 with ⟨_,_,q,tail,qNeE,j2Head⟩ | ⟨tag,tail,j2Head,comp2,⟨strict,_⟩ | ⟨ready,succEq,_,_⟩⟩
  · rcases Nat.lt_or_eq_of_le upperA1 with a1Below | a1Eq
    · obtain ⟨j1,j1LtA1,ann1,_,_⟩ := physical_higher_initiate_has_successor_handler run sent1 a1Below
      exact Or.inr (Or.inr (Or.inr ⟨j1,j1LtA1,ann1,j2,a1LtJ2,j2LtA2,q,u2,tail,qNeE,j2Ev,j2Head⟩))
    · by_cases j2Below : (r.stateAt j2 (.inl (W.source e))).level < hi
      · have drop : (r.stateAt j2 (.inl (W.source e))).level < (r.stateAt a1 (.inl (W.source e))).level :=
          a1Eq.symm ▸ j2Below
        obtain ⟨d,_,dLtJ2,desc⟩ := level_descent_between a1LtJ2.le drop
        exact Or.inl ⟨d,dLtJ2.trans j2LtA2,desc⟩
      · exact Or.inr (Or.inr (Or.inl ⟨j2,a1LtJ2,j2LtA2,q,u2,tail,qNeE,j2Ev,j2Head,by omega⟩))
  · exact Or.inr (Or.inl ⟨j2,a1LtJ2,j2LtA2,tag,u2,tail,j2Ev,j2Head,strict⟩)
  · rcases Nat.lt_or_eq_of_le upperA1 with a1Below | a1Eq
    · obtain ⟨j1,j1LtA1,ann1,_,_⟩ := physical_higher_initiate_has_successor_handler run sent1 a1Below
      obtain ⟨tag1,tail1,u1,j1Ev,j1Head,marked1,_,_⟩ := ann1
      have eqJ : j1 = j2 :=
        completed_connect_index_unique run j1Ev j1Head (Or.inr marked1) j2Ev j2Head comp2
      omega
    · have a2Below : (r.stateAt a2 (.inl (W.source e))).level < (r.stateAt a1 (.inl (W.source e))).level := by omega
      obtain ⟨d,_,dLtA2,desc⟩ := level_descent_between ordered.le a2Below
      exact Or.inl ⟨d,dLtA2,desc⟩


/-- Combines `two_same_wire_searching_sends_descend_or_expose_exception`
with normalization of its fourth (`CoreAnnouncementAt` on `e` at `j1 < a1`
followed by an off-port `Initiate(hi, f, .searching)` on `q ≠ e` at
`j2 < a2`) branch under Branch forestness and distinct weights:
normalizing the core announcement places `W.source e` as a core endpoint
of the active `LogicalParticipationCore` at `j2`, so
`current_rank_initiate_parent_or_protocol_history` contradicts `q ≠ e`
unless a prior `CoreRankOriginException`, off-core reciprocal wave, level
drop, overlap obstruction, or lower-tag Connect handler occurred before `a2`.
Widens the level drop to any node `< a2` and the lower-tag Connect handler
to `e` or `W.reverse e`, and re-exports the same-level `q ≠ e`
reinstallation at `j2 < a2`. -/
theorem two_same_wire_searching_sends_reduces_to_earlier_reinstall_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a1 a2 hi f v1 v2}
    (ordered : a1 < a2)
    (sent1 : r.events.get? a1 = some (.send e (.initiate hi f .searching),v1))
    (sent2 : r.events.get? a2 = some (.send e (.initiate hi f .searching),v2))
    (rankAt2 : completedLevels W r a2 (W.source e) = hi)
    (forest : (BranchGraph W (r.stateAt a2)).IsAcyclic)
    (earlier : ∀ k < a2, BoundaryCertificate W r k) :
    (∃ d < a2, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q0 birth, (q0 = e ∨ q0 = W.reverse e) ∧ birth < a2 ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q0) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q0) cert.tag stage birth) ∨
    (∃ b < a2, ∃ q0, (q0 = e ∨ q0 = W.reverse e) ∧ ∃ tag u tail,
      r.events.get? b = some (.internal (W.source q0) (),u) ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail}).level) ∨
    (∃ j2 < a2, CoreRankOriginException W r (j2+1) f hi) ∨
    (∃ j2 < a2, ∃ root stage r0, r0 < stage ∧ stage < j2 ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < j2 ∧
        SearchingWaveRoot W r root stage hi f last ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r j2 (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) ∨
    (∃ j2, a1 < j2 ∧ j2 < a2 ∧ ∃ q u tail, q ≠ e ∧
      r.events.get? j2 = some (.internal (W.source e) (),u) ∧
      (r.stateAt j2 (.inl (W.source e))).inbox = (q,.initiate hi f .searching) :: tail ∧
      (r.stateAt j2 (.inl (W.source e))).level = hi) := by
  rcases two_same_wire_searching_sends_descend_or_expose_exception
      run ordered sent1 sent2 rankAt2 earlier with
    ⟨d,dLt,desc⟩ | ⟨j2,_,j2Lt,tag,u,tail,j2Ev,j2Head,strict⟩ | sameLev |
    ⟨j1,j1LtA1,ann1,j2,a1LtJ2,j2LtA2,q,u2,tail,qNeE,j2Ev,j2Head⟩
  · exact Or.inl ⟨d,dLt,W.source e,desc⟩
  · exact Or.inr (Or.inr (Or.inl ⟨j2,j2Lt,e,Or.inl rfl,tag,u,tail,j2Ev,j2Head,strict⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr sameLev))))
  · have j1LtA2 : j1 < a2 := j1LtA1.trans ordered
    rcases ann1.certified_rank_origin_or_prior_exception run distinct onePort j1LtA2 forest earlier with
        ⟨q0,birth,q0Dir,birthLeJ1,annBirth,origin | ⟨fresh,lag⟩ | ⟨cert,stage,stageLt,obs⟩⟩ |
        ⟨b,bLtJ1,tag,u,tail',bEv,bHead,bStrict⟩ |
        drop
    · have birthLtJ2 : birth < j2 := birthLeJ1.trans_lt (j1LtA1.trans a1LtJ2)
      have srcReach : (CompletedJoinGraph W r j2).Reachable (W.source e) (W.source (W.reverse q0)) := by
        have adj := origin.edge_after birthLtJ2
        rcases q0Dir with rfl | rfl
        · rw [W.target_reverse] at adj
          exact adj.symm.reachable
        · rw [W.toLinks.reverse_reverse]
      have rankJ2 : completedLevels W r j2 (W.source e) = hi := by
        have h1 : completedLevels W r (birth+1) (W.source (W.reverse q0)) = hi := origin.rank_at_source
        have h2 : completedLevels W r (birth+1) (W.source (W.reverse q0)) ≤
            completedLevels W r j2 (W.source (W.reverse q0)) :=
          completedLevels_mono W (Nat.succ_le_of_lt birthLtJ2) (W.source (W.reverse q0))
        have h3 : completedLevels W r j2 (W.source e) =
            completedLevels W r j2 (W.source (W.reverse q0)) :=
          completedLevels_eq_of_reachable W srcReach
        have h4 : completedLevels W r j2 (W.source e) ≤ completedLevels W r a2 (W.source e) :=
          completedLevels_mono W j2LtA2.le (W.source e)
        omega
      have logical : LogicalParticipationCore W r j2 (W.source e) (W.reverse q0) birth :=
        ⟨birthLtJ2,rankJ2.symm ▸ origin,srcReach⟩
      have forestJ2Succ : (BranchGraph W (r.stateAt (j2+1))).IsAcyclic :=
        forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt j2LtA2))
      have earlierJ2Succ : ∀ m < j2+1, BoundaryCertificate W r m :=
        fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt j2LtA2))
      obtain ⟨_,classified⟩ := current_rank_initiate_parent_or_protocol_history run distinct onePort
        j2Ev j2Head logical rankJ2.symm forestJ2Succ earlierJ2Succ
      rcases classified with child | corePeer | exc | ⟨root,stage,r0,r0LtS,sLtJ2,wNe,jca,notAdj,wave,rankOrObs⟩
      · have compForestJ2 : (CompletedJoinGraph W r j2).IsAcyclic :=
          (forest.anti (branch_graph_mono W run.2 j2LtA2.le)).anti
            (completed_join_graph_le_branch W run j2)
        have noRoot := (logical.child_roots_and_unique_parent compForestJ2).1 (W.target q)
        rcases q0Dir with rfl | rfl
        · rw [W.target_reverse] at noRoot child
          exact (noRoot.2 child).elim
        · rw [W.toLinks.reverse_reverse] at noRoot child
          exact (noRoot.1 child).elim
      · have symEq : s(W.target q,W.source e) = s(W.source e,W.target e) := by
          rcases q0Dir with rfl | rfl
          · rw [W.source_reverse,W.target_reverse,Sym2.eq_swap] at corePeer
            simpa [Sym2.eq_swap] using corePeer
          · rw [W.toLinks.reverse_reverse] at corePeer
            exact corePeer
        have targetEq : W.target q = W.target e := by
          rcases Sym2.eq_iff.mp symEq with ⟨h1,h2⟩ | ⟨h1,_⟩
          · exact h1.trans h2
          · exact h1
        have sourceEq : W.source q = W.source e :=
          (inbox_packet_has_receive run j2 (j2Head ▸ List.mem_cons_self ..)).1
        exact (qNeE (onePort sourceEq targetEq)).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j2,j2LtA2,exc⟩)))
      · rcases wave with ⟨bad,_⟩ | ⟨_,last,sLtL,lLtJ2,swr⟩
        · cases bad
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨j2,j2LtA2,root,stage,r0,r0LtS,sLtJ2,wNe,jca,notAdj,last,sLtL,lLtJ2,swr,rankOrObs⟩))))
    · obtain ⟨_,_,_,_,_,_,z,_,zLtBirth,desc⟩ :=
        annBirth.fresh_receiver_lag_requires_prior_drop run distinct onePort
          (birthLeJ1.trans_lt j1LtA2) lag fresh forest earlier
      exact Or.inl ⟨z,zLtBirth.trans (birthLeJ1.trans_lt j1LtA2),W.source q0,desc⟩
    · exact Or.inr (Or.inl ⟨q0,birth,q0Dir,birthLeJ1.trans_lt j1LtA2,cert,stage,stageLt,obs⟩)
    · rw [← W.source_reverse e] at bEv bHead bStrict
      exact Or.inr (Or.inr (Or.inl
        ⟨b,bLtJ1.trans j1LtA2,W.reverse e,Or.inr rfl,tag,u,tail',bEv,bHead,bStrict⟩))
    · exact Or.inl drop


end DistributedAlgorithms.GHS.Protocol


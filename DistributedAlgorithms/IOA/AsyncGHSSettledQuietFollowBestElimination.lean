import DistributedAlgorithms.IOA.AsyncGHSSettledQuietConnectCompletion
import DistributedAlgorithms.IOA.AsyncGHSPostBirthFreshJoinAbsorption

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Composing `quiet_changeRoot_from_component_reaches_post_join_or_obstruction`
with `post_birth_fresh_join_has_strict_rank_absorption`: any physically sent
`.changeRoot` at `s` strictly after a `LogicalParticipationCore` birth
(`birth < s < n`) from inside `i`'s `CompletedJoinGraph W r n` component in a
quiet execution (`noSend`, `noRecv`, `live`, `deferred`, `unmarked`, `forest`,
`onePort`) produces before `n` one of three sharp witnesses:
1. a **strictly unequal-rank fresh `JoinCompletedAt`** at `r1` (`s < r1 < n`)
   inside `i`'s component (one endpoint at `completedLevels W r n i`, the other
   strictly below `completedLevels W r n i`),
2. a `.changeRoot` service inside `i`'s component with `bestHop = none`, or
3. a `.changeRoot` service inside `i`'s component with
   `bestHop = some q ∧ status q = .rejected`. -/
theorem quiet_post_birth_changeRoot_has_strict_rank_join_or_obstruction
    (fair : r.IsFairExecution (tasks W.toLinks))
    (onePort : ∀ {a b}, W.source a = W.source b → W.target a = W.target b → a = b)
    {n i core birth s p tx}
    (cw : LogicalParticipationCore W r n i core birth)
    (noSend : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.send e m,t))
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m,t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (deferred : ∀ x e m, (e,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (unmarked : ¬ ∃ q, (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) ∧
      HasBranch (r.stateAt n) (W.source q) q)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (insideSrc : (CompletedJoinGraph W r n).Reachable i (W.source p))
    (afterBirth : birth < s) (sn : s < n)
    (sent : r.events.get? s = some (.send p .changeRoot,tx)) :
    (∃ r1 e', s < r1 ∧ r1 < n ∧
      JoinCompletedAt W.toLinks r e' r1 ∧
      ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.source e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.target e') ∧
      ((completedLevels W r r1 (W.source e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.target e') < completedLevels W r n i) ∨
       (completedLevels W r r1 (W.target e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.source e') < completedLevels W r n i))) ∨
    (∃ p' j u tail, s < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p') (),u) ∧
      (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
      (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
      (CompletedJoinGraph W r n).Reachable i (W.target p')) ∨
    (∃ p' j q u tail, s < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p') (),u) ∧
      (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
      (r.stateAt j (.inl (W.target p'))).bestHop = some q ∧
      (r.stateAt j (.inl (W.target p'))).status q = .rejected ∧
      (CompletedJoinGraph W r n).Reachable i (W.target p')) := by
  classical
  rcases quiet_changeRoot_from_component_reaches_post_join_or_obstruction fair onePort
      noSend noRecv live deferred unmarked forest insideSrc sn sent with
    ⟨j_last,r0,q,sj,jr0,r0n,inS,inT,noAdjJ,done0⟩ | emptyHop | rejHop
  · have exAdj : ∃ m, (CompletedJoinGraph W r (m + 1)).Adj (W.source q) (W.target q) := by
      refine ⟨r0, ?_⟩
      rcases done0 with dF | dR
      · exact Or.inl ⟨q,rfl,rfl,r0,Nat.lt_succ_self r0,dF⟩
      · exact Or.inr ⟨W.reverse q,W.source_reverse q,W.target_reverse q,r0,Nat.lt_succ_self r0,dR⟩
    let r0' := Nat.find exAdj
    have adjSucc : (CompletedJoinGraph W r (r0' + 1)).Adj (W.source q) (W.target q) :=
      Nat.find_spec exAdj
    have r0'Le : r0' ≤ r0 := Nat.find_min' exAdj (by
      rcases done0 with dF | dR
      · exact Or.inl ⟨q,rfl,rfl,r0,Nat.lt_succ_self r0,dF⟩
      · exact Or.inr ⟨W.reverse q,W.source_reverse q,W.target_reverse q,r0,Nat.lt_succ_self r0,dR⟩)
    have notAdjR0' : ¬ (CompletedJoinGraph W r r0').Adj (W.source q) (W.target q) := by
      cases hr : r0' with
      | zero =>
        intro adj0
        rcases adj0 with ⟨_,_,_,_,h,_⟩ | ⟨_,_,_,_,h,_⟩ <;> omega
      | succ m =>
        have hlt : m < r0' := by omega
        exact Nat.find_min exAdj hlt
    have jr0' : j_last ≤ r0' := by
      by_contra hlt
      have leJ : r0' + 1 ≤ j_last := Nat.lt_of_not_ge hlt
      exact noAdjJ (completed_join_graph_mono W leJ adjSucc)
    have r0'n : r0' < n := lt_of_le_of_lt r0'Le r0n
    have afterB : birth < r0' := afterBirth.trans (sj.trans_le jr0')
    rcases adjSucc with ⟨e,src,dst,k,kLt,doneK⟩ | ⟨e,src,dst,k,kLt,doneK⟩
    · have keq : k = r0' := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ kLt) with lt | eq
        · exact (notAdjR0' (Or.inl ⟨e,src,dst,k,lt,doneK⟩)).elim
        · exact eq
      subst keq
      have freshE : ¬ (CompletedJoinGraph W r r0').Adj (W.source e) (W.target e) := by
        rw [src,dst]; exact notAdjR0'
      have inSE : (CompletedJoinGraph W r n).Reachable i (W.source e) := src.symm ▸ inS
      obtain ⟨r1,e',kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩ :=
        post_birth_fresh_join_has_strict_rank_absorption cw afterB r0'n doneK freshE inSE
      exact Or.inl ⟨r1,e',(sj.trans_le jr0').trans_le kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩
    · have keq : k = r0' := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ kLt) with lt | eq
        · exact (notAdjR0' (Or.inr ⟨e,src,dst,k,lt,doneK⟩)).elim
        · exact eq
      subst keq
      have freshE : ¬ (CompletedJoinGraph W r r0').Adj (W.source e) (W.target e) := by
        intro h
        exact notAdjR0' (src ▸ dst ▸ h.symm)
      have inSE : (CompletedJoinGraph W r n).Reachable i (W.source e) := src.symm ▸ inT
      obtain ⟨r1,e',kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩ :=
        post_birth_fresh_join_has_strict_rank_absorption cw afterB r0'n doneK freshE inSE
      exact Or.inl ⟨r1,e',(sj.trans_le jr0').trans_le kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩
  · exact Or.inr (Or.inl emptyHop)
  · exact Or.inr (Or.inr rejHop)


end DistributedAlgorithms.GHS.Protocol


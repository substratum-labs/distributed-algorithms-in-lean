import DistributedAlgorithms.IOA.AsyncGHSLogicalParticipationCore

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- After a `LogicalParticipationCore` birth at `birth < n`, the completed rank
of `W.source core` is locked at `completedLevels W r n i` for every `k` in
`[birth + 1, n]`. -/
theorem LogicalParticipationCore.source_rank_locked
    {n i core birth} (cw : LogicalParticipationCore W r n i core birth)
    {k} (lo : birth + 1 ≤ k) (hi : k ≤ n) :
    completedLevels W r k (W.source core) = completedLevels W r n i := by
  have atBirth : completedLevels W r (birth + 1) (W.source core) = completedLevels W r n i :=
    cw.origin.rank_at_source
  have atN : completedLevels W r n (W.source core) = completedLevels W r n i :=
    completedLevels_eq_of_reachable W cw.attached.symm
  have h1 : completedLevels W r (birth + 1) (W.source core) ≤ completedLevels W r k (W.source core) :=
    completedLevels_mono W lo (W.source core)
  have h2 : completedLevels W r k (W.source core) ≤ completedLevels W r n (W.source core) :=
    completedLevels_mono W hi (W.source core)
  omega

/-- If `x` is not yet reachable from `u` in `CompletedJoinGraph W r k` (`k ≤ n`)
but is reachable from `u` at `n`, then there is a fresh `JoinCompletedAt` edge
`e'` at some `r1` (`k ≤ r1 < n`) crossing out of `u`'s `r1`-component (with
both endpoints reachable from `u` at `r1 + 1`, hence at `n`). -/
theorem first_fresh_join_connecting_to_component
    {n k u x} (kn : k ≤ n)
    (notYet : ¬ (CompletedJoinGraph W r k).Reachable u x)
    (byN : (CompletedJoinGraph W r n).Reachable u x) :
    ∃ r1 e', k ≤ r1 ∧ r1 < n ∧
      JoinCompletedAt W.toLinks r e' r1 ∧
      ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e') ∧
      (((CompletedJoinGraph W r r1).Reachable u (W.source e') ∧
        ¬ (CompletedJoinGraph W r r1).Reachable u (W.target e')) ∨
       ((CompletedJoinGraph W r r1).Reachable u (W.target e') ∧
        ¬ (CompletedJoinGraph W r r1).Reachable u (W.source e'))) := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero kn
    subst hk
    exact (notYet byN).elim
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le kn with rfl | km
    · exact (notYet byN).elim
    · have kLeM : k ≤ m := Nat.le_of_lt_succ km
      by_cases byM : (CompletedJoinGraph W r m).Reachable u x
      · obtain ⟨r1,e',kr1,r1m,done,fresh,cross⟩ := ih kLeM byM
        exact ⟨r1,e',kr1,r1m.trans (Nat.lt_succ_self m),done,fresh,cross⟩
      · rcases completed_join_graph_step W (r := r) (n := m) with same | ⟨e',done,fresh,added⟩
        · rw [same] at byN
          exact (byM byN).elim
        · have reachSup : (CompletedJoinGraph W r m ⊔ edge (W.source e') (W.target e')).Reachable u x :=
            added ▸ byN
          obtain ⟨w⟩ := reachSup
          have crosses :
              ((CompletedJoinGraph W r m).Reachable u (W.source e') ∧
                ¬ (CompletedJoinGraph W r m).Reachable u (W.target e')) ∨
              ((CompletedJoinGraph W r m).Reachable u (W.target e') ∧
                ¬ (CompletedJoinGraph W r m).Reachable u (W.source e')) := by
            have hstep : ∀ {a b} (p : (CompletedJoinGraph W r m ⊔ edge (W.source e') (W.target e')).Walk a b),
                (CompletedJoinGraph W r m).Reachable u a →
                ¬ (CompletedJoinGraph W r m).Reachable u b →
                ((CompletedJoinGraph W r m).Reachable u (W.source e') ∧
                  ¬ (CompletedJoinGraph W r m).Reachable u (W.target e')) ∨
                ((CompletedJoinGraph W r m).Reachable u (W.target e') ∧
                  ¬ (CompletedJoinGraph W r m).Reachable u (W.source e')) := by
              intro a b p
              induction p with
              | nil => intro ha hnb; exact (hnb ha).elim
              | @cons a c b hadj rest ihp =>
                intro ha hnb
                by_cases hc : (CompletedJoinGraph W r m).Reachable u c
                · exact ihp hc hnb
                · rcases hadj with oldAdj | newAdj
                  · exact (hc (ha.trans oldAdj.reachable)).elim
                  · simp only [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
                      Sym2.eq_iff] at newAdj
                    rcases newAdj.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact Or.inl ⟨ha,hc⟩
                    · exact Or.inr ⟨ha,hc⟩
            exact hstep w (SimpleGraph.Reachable.refl u) byM
          exact ⟨m,e',kLeM,Nat.lt_succ_self m,done,fresh,crosses⟩

private theorem unequal_rank_of_locked_endpoint
    {n i r1 e'} (r1n : r1 < n)
    (done : JoinCompletedAt W.toLinks r e' r1)
    (fresh : ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e'))
    (inSrc : (CompletedJoinGraph W r n).Reachable i (W.source e'))
    (inTgt : (CompletedJoinGraph W r n).Reachable i (W.target e'))
    (oneLocked : completedLevels W r r1 (W.source e') = completedLevels W r n i ∨
      completedLevels W r r1 (W.target e') = completedLevels W r n i) :
    (completedLevels W r r1 (W.source e') = completedLevels W r n i ∧
      completedLevels W r r1 (W.target e') < completedLevels W r n i) ∨
    (completedLevels W r r1 (W.target e') = completedLevels W r n i ∧
      completedLevels W r r1 (W.source e') < completedLevels W r n i) := by
  have stepEq := completedLevels_at_fresh_join W done fresh
  have atSrcN : completedLevels W r n (W.source e') = completedLevels W r n i :=
    completedLevels_eq_of_reachable W inSrc.symm
  have atTgtN : completedLevels W r n (W.target e') = completedLevels W r n i :=
    completedLevels_eq_of_reachable W inTgt.symm
  have srcLe : completedLevels W r (r1 + 1) (W.source e') ≤ completedLevels W r n i := by
    rw [← atSrcN]; exact completedLevels_mono W (Nat.succ_le_of_lt r1n) (W.source e')
  have srcVal : completedLevels W r (r1 + 1) (W.source e') =
      joinedLevel (completedLevels W r r1 (W.source e')) (completedLevels W r r1 (W.target e')) := by
    rw [stepEq]
    simp [joinedLevels]
  rw [srcVal] at srcLe
  rcases oneLocked with hS | hT
  · left
    refine ⟨hS, ?_⟩
    rw [hS] at srcLe
    by_contra hge
    have hle : completedLevels W r n i ≤ completedLevels W r r1 (W.target e') := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at srcLe
      simp [joinedLevel] at srcLe
    · have hne : completedLevels W r n i ≠ completedLevels W r r1 (W.target e') := Nat.ne_of_lt hlt
      simp [joinedLevel, hne] at srcLe
      omega
  · right
    refine ⟨hT, ?_⟩
    rw [hT] at srcLe
    by_contra hge
    have hle : completedLevels W r n i ≤ completedLevels W r r1 (W.source e') := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at srcLe
      simp [joinedLevel] at srcLe
    · have hne : completedLevels W r r1 (W.source e') ≠ completedLevels W r n i := Nat.ne_of_gt hlt
      simp [joinedLevel, hne] at srcLe
      omega

/-- Any fresh `JoinCompletedAt` at `r0` strictly after a
`LogicalParticipationCore` birth (`birth < r0 < n`) inside `i`'s
`CompletedJoinGraph W r n` component unconditionally produces a strictly
unequal-rank fresh `JoinCompletedAt` at some `r1` (`r0 ≤ r1 < n`) inside `i`'s
component, where one endpoint already has rank `completedLevels W r n i` and
the other has strictly lower rank `< completedLevels W r n i`. -/
theorem post_birth_fresh_join_has_strict_rank_absorption
    {n i core birth r0 e}
    (cw : LogicalParticipationCore W r n i core birth)
    (afterBirth : birth < r0) (r0n : r0 < n)
    (done : JoinCompletedAt W.toLinks r e r0)
    (fresh : ¬ (CompletedJoinGraph W r r0).Adj (W.source e) (W.target e))
    (inSrc : (CompletedJoinGraph W r n).Reachable i (W.source e)) :
    ∃ r1 e', r0 ≤ r1 ∧ r1 < n ∧
      JoinCompletedAt W.toLinks r e' r1 ∧
      ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.source e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.target e') ∧
      ((completedLevels W r r1 (W.source e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.target e') < completedLevels W r n i) ∨
       (completedLevels W r r1 (W.target e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.source e') < completedLevels W r n i)) := by
  have adjE : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,r0,r0n,done⟩
  have inTgt : (CompletedJoinGraph W r n).Reachable i (W.target e) :=
    inSrc.trans adjE.reachable
  by_cases connR0 : (CompletedJoinGraph W r r0).Reachable (W.source core) (W.source e)
  · have rankS : completedLevels W r r0 (W.source e) = completedLevels W r n i := by
      rw [completedLevels_eq_of_reachable W connR0.symm]
      exact cw.source_rank_locked (Nat.succ_le_of_lt afterBirth) r0n.le
    exact ⟨r0,e,le_rfl,r0n,done,fresh,inSrc,inTgt,
      unequal_rank_of_locked_endpoint r0n done fresh inSrc inTgt (Or.inl rankS)⟩
  · have byN : (CompletedJoinGraph W r n).Reachable (W.source core) (W.source e) :=
      cw.attached.symm.trans inSrc
    obtain ⟨r1,e',r0r1,r1n,done1,fresh1,cross1⟩ :=
      first_fresh_join_connecting_to_component r0n.le connR0 byN
    have adj1N : (CompletedJoinGraph W r n).Adj (W.source e') (W.target e') :=
      Or.inl ⟨e',rfl,rfl,r1,r1n,done1⟩
    have locked1 : completedLevels W r r1 (W.source core) = completedLevels W r n i :=
      cw.source_rank_locked ((Nat.succ_le_of_lt afterBirth).trans r0r1) r1n.le
    rcases cross1 with ⟨reachS,_⟩ | ⟨reachT,_⟩
    · have inS1 : (CompletedJoinGraph W r n).Reachable i (W.source e') :=
        cw.attached.trans (reachS.mono (completed_join_graph_mono W r1n.le))
      have inT1 : (CompletedJoinGraph W r n).Reachable i (W.target e') :=
        inS1.trans adj1N.reachable
      have rankS1 : completedLevels W r r1 (W.source e') = completedLevels W r n i := by
        rw [completedLevels_eq_of_reachable W reachS.symm, locked1]
      exact ⟨r1,e',r0r1,r1n,done1,fresh1,inS1,inT1,
        unequal_rank_of_locked_endpoint r1n done1 fresh1 inS1 inT1 (Or.inl rankS1)⟩
    · have inT1 : (CompletedJoinGraph W r n).Reachable i (W.target e') :=
        cw.attached.trans (reachT.mono (completed_join_graph_mono W r1n.le))
      have inS1 : (CompletedJoinGraph W r n).Reachable i (W.source e') :=
        inT1.trans adj1N.symm.reachable
      have rankT1 : completedLevels W r r1 (W.target e') = completedLevels W r n i := by
        rw [completedLevels_eq_of_reachable W reachT.symm, locked1]
      exact ⟨r1,e',r0r1,r1n,done1,fresh1,inS1,inT1,
        unequal_rank_of_locked_endpoint r1n done1 fresh1 inS1 inT1 (Or.inr rankT1)⟩


end DistributedAlgorithms.GHS.Protocol


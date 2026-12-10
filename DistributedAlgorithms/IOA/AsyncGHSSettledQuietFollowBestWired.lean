import DistributedAlgorithms.IOA.AsyncGHSSettledQuietFollowBestElimination

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A winning non-deferring parent `Report` service at `j'` strictly after a
`LogicalParticipationCore` birth (`birth < j' < n`) on a node `v` inside `i`'s
`CompletedJoinGraph W r n` component (in a quiet execution with `noSend`,
`noRecv`, `live`, `deferred`, `unmarked`, `forest`, `onePort`) collapses both
arms of `followBest` (`.changeRoot` chain AND direct `.connect`) into three
sharp witnesses before `n`:
1. a **strictly unequal-rank fresh `JoinCompletedAt`** at `r1` (`j' ≤ r1 < n`)
   inside `i`'s component (one endpoint at `completedLevels W r n i`, the other
   strictly below `completedLevels W r n i`),
2. a `.changeRoot` service inside `i`'s component with `bestHop = none`, or
3. an internal service (`j' ≤ j < n`) inside `i`'s component with
   `bestHop = some q ∧ status q = .rejected`. -/
theorem quiet_post_birth_winning_parent_report_has_strict_rank_join_or_obstruction
    (fair : r.IsFairExecution (tasks W.toLinks))
    (onePort : ∀ {a b}, W.source a = W.source b → W.target a = W.target b → a = b)
    {n i core birth j' v p w u tail}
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
    (insideV : (CompletedJoinGraph W r n).Reachable i v)
    (afterBirth : birth < j') (j'n : j' < n)
    (ev : r.events.get? j' = some (.internal v (),u))
    (head : (r.stateAt j' (.inl v)).inbox = (p,.report w) :: tail)
    (par : (r.stateAt j' (.inl v)).parent = some p)
    (notSearch : (r.stateAt j' (.inl v)).phase ≠ .searching)
    (wins : improves (r.stateAt j' (.inl v)).bestWeight w = true) :
    (∃ r1 e', j' ≤ r1 ∧ r1 < n ∧
      JoinCompletedAt W.toLinks r e' r1 ∧
      ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.source e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.target e') ∧
      ((completedLevels W r r1 (W.source e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.target e') < completedLevels W r n i) ∨
       (completedLevels W r r1 (W.target e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.source e') < completedLevels W r n i))) ∨
    (∃ p' j u' tail', j' < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p') (),u') ∧
      (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail' ∧
      (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
      (CompletedJoinGraph W r n).Reachable i (W.target p')) ∨
    (∃ x j q u', j' ≤ j ∧ j < n ∧
      r.events.get? j = some (.internal x (),u') ∧
      (r.stateAt j (.inl x)).bestHop = some q ∧
      (r.stateAt j (.inl x)).status q = .rejected ∧
      (CompletedJoinGraph W r n).Reachable i x) := by
  classical
  have bwNe : (r.stateAt j' (.inl v)).bestWeight ≠ none := by
    intro hnone; rw [hnone] at wins; cases w <;> simp [improves] at wins
  have hopNe : (r.stateAt j' (.inl v)).bestHop ≠ none :=
    bestWeight_some_has_bestHop_invariant W.toLinks |>.stateAt fair.1 j' v bwNe
  have stEq : r.stateAt (j' + 1) = u := by simp only [Path.stateAt,ev]
  have effFollow : r.stateAt (j' + 1) (.inl v) =
      followBest {r.stateAt j' (.inl v) with inbox := tail} := by
    rw [stEq, service_head_effect fair.1.2 ev head]
    unfold dispatch receiveReport
    simp only [par, ne_eq, not_true_eq_false, ↓reduceIte, notSearch, wins]
    rfl
  cases hbh : (r.stateAt j' (.inl v)).bestHop with
  | none => exact (hopNe hbh).elim
  | some q =>
    cases hst : (r.stateAt j' (.inl v)).status q with
    | branch =>
      have memOut : (q,.changeRoot) ∈ (r.stateAt (j' + 1) (.inl v)).outbox := by
        rw [effFollow]
        simp [followBest,hbh,hst,emit]
      have ownerQ : W.source q = v := outbox_packet_at_source fair.1 memOut
      obtain ⟨finish,drains⟩ := fair_live_outbox_flush fair (i := v) (first := j' + 1)
        (fun h _ => live h v)
      obtain ⟨s',j's',z',sentCR,_⟩ := drains.member_sent_and_received memOut
      have s'n : s' < n := Nat.lt_of_not_ge (fun ge => noSend s' ge q .changeRoot z' sentCR)
      have j'LtS' : j' < s' := Nat.lt_of_succ_le j's'
      rcases quiet_post_birth_changeRoot_has_strict_rank_join_or_obstruction fair onePort cw
          noSend noRecv live deferred unmarked forest (ownerQ.symm ▸ insideV)
          (afterBirth.trans j'LtS') s'n sentCR with
        ⟨r1,e',s'r1,r1n,done1,fresh1,inS1,inT1,unseq⟩ |
        ⟨p',j,u',tail',s'j,jn,evJ,headJ,bhJ,inT⟩ |
        ⟨p',j,q',u',tail',s'j,jn,evJ,headJ,bhJ,rejJ,inT⟩
      · exact Or.inl ⟨r1,e',(j'LtS'.trans s'r1).le,r1n,done1,fresh1,inS1,inT1,unseq⟩
      · exact Or.inr (Or.inl ⟨p',j,u',tail',j'LtS'.trans s'j,jn,evJ,headJ,bhJ,inT⟩)
      · exact Or.inr (Or.inr ⟨W.target p',j,q',u',(j'LtS'.trans s'j).le,jn,evJ,bhJ,rejJ,inT⟩)
    | basic =>
      have memOut : (q,.connect (r.stateAt j' (.inl v)).level) ∈
          (r.stateAt (j' + 1) (.inl v)).outbox := by
        rw [effFollow]
        simp [followBest,hbh,hst,emit,select]
      have ownerQ : W.source q = v := outbox_packet_at_source fair.1 memOut
      obtain ⟨finish,drains⟩ := fair_live_outbox_flush fair (i := v) (first := j' + 1)
        (fun h _ => live h v)
      obtain ⟨s',j's',z',sentC,_⟩ := drains.member_sent_and_received memOut
      have s'n : s' < n := Nat.lt_of_not_ge (fun ge => noSend s' ge q _ z' sentC)
      have brQ' : HasBranch (r.stateAt n) (W.source q) q :=
        branch_persists fair.1.2 s'n.le (sent_connect_has_branch fair.1 sentC)
      have inSrcQ : (CompletedJoinGraph W r n).Reachable i (W.source q) := ownerQ.symm ▸ insideV
      have inTgtQ : (CompletedJoinGraph W r n).Reachable i (W.target q) := by
        by_contra outTgtQ
        exact unmarked ⟨q,inSrcQ,outTgtQ,brQ'⟩
      have adjN : (CompletedJoinGraph W r n).Adj (W.source q) (W.target q) :=
        hasBranch_reachable_completed_adj fair.1 forest brQ' (inSrcQ.symm.trans inTgtQ)
      have isBasicJ : (r.stateAt j' (.inl (W.source q))).status q = .basic := by
        rw [ownerQ]; exact hst
      have notAdjJ : ¬ (CompletedJoinGraph W r j').Adj (W.source q) (W.target q) :=
        basic_not_completed_adj fair.1 onePort isBasicJ
      have exAdj : ∃ m, (CompletedJoinGraph W r (m + 1)).Adj (W.source q) (W.target q) := by
        rcases adjN with ⟨e,src,dst,r0,_,done⟩ | ⟨e,src,dst,r0,_,done⟩
        · exact ⟨r0, Or.inl ⟨e,src,dst,r0,Nat.lt_succ_self r0,done⟩⟩
        · exact ⟨r0, Or.inr ⟨e,src,dst,r0,Nat.lt_succ_self r0,done⟩⟩
      let r0' := Nat.find exAdj
      have adjSucc : (CompletedJoinGraph W r (r0' + 1)).Adj (W.source q) (W.target q) :=
        Nat.find_spec exAdj
      have r0'n : r0' < n := by
        rcases adjN with ⟨e,src,dst,r0,r0n,done⟩ | ⟨e,src,dst,r0,r0n,done⟩
        · exact lt_of_le_of_lt (Nat.find_min' exAdj (Or.inl ⟨e,src,dst,r0,Nat.lt_succ_self r0,done⟩)) r0n
        · exact lt_of_le_of_lt (Nat.find_min' exAdj (Or.inr ⟨e,src,dst,r0,Nat.lt_succ_self r0,done⟩)) r0n
      have notAdjR0' : ¬ (CompletedJoinGraph W r r0').Adj (W.source q) (W.target q) := by
        cases hr : r0' with
        | zero =>
          intro adj0
          rcases adj0 with ⟨_,_,_,_,h,_⟩ | ⟨_,_,_,_,h,_⟩ <;> omega
        | succ m =>
          have hlt : m < r0' := by omega
          exact Nat.find_min exAdj hlt
      have j'r0' : j' ≤ r0' := by
        by_contra hlt
        have leJ : r0' + 1 ≤ j' := Nat.lt_of_not_ge hlt
        exact notAdjJ (completed_join_graph_mono W leJ adjSucc)
      have afterB : birth < r0' := afterBirth.trans_le j'r0'
      rcases adjSucc with ⟨e,src,dst,k,kLt,doneK⟩ | ⟨e,src,dst,k,kLt,doneK⟩
      · have keq : k = r0' := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ kLt) with lt | eq
          · exact (notAdjR0' (Or.inl ⟨e,src,dst,k,lt,doneK⟩)).elim
          · exact eq
        subst keq
        have freshE : ¬ (CompletedJoinGraph W r r0').Adj (W.source e) (W.target e) := by
          rw [src,dst]; exact notAdjR0'
        have inSE : (CompletedJoinGraph W r n).Reachable i (W.source e) := src.symm ▸ inSrcQ
        obtain ⟨r1,e',kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩ :=
          post_birth_fresh_join_has_strict_rank_absorption cw afterB r0'n doneK freshE inSE
        exact Or.inl ⟨r1,e',j'r0'.trans kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩
      · have keq : k = r0' := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ kLt) with lt | eq
          · exact (notAdjR0' (Or.inr ⟨e,src,dst,k,lt,doneK⟩)).elim
          · exact eq
        subst keq
        have freshE : ¬ (CompletedJoinGraph W r r0').Adj (W.source e) (W.target e) := by
          intro h
          exact notAdjR0' (src ▸ dst ▸ h.symm)
        have inSE : (CompletedJoinGraph W r n).Reachable i (W.source e) := src.symm ▸ inTgtQ
        obtain ⟨r1,e',kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩ :=
          post_birth_fresh_join_has_strict_rank_absorption cw afterB r0'n doneK freshE inSE
        exact Or.inl ⟨r1,e',j'r0'.trans kr1,r1n,done1,fresh1,inS1,inT1,unseq⟩
    | rejected =>
      exact Or.inr (Or.inr ⟨v,j',q,u,le_rfl,j'n,ev,hbh,hst,insideV⟩)


end DistributedAlgorithms.GHS.Protocol


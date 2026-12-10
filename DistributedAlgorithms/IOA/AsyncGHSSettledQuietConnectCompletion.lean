import DistributedAlgorithms.IOA.AsyncGHSSettledQuietConnectContainment

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- In a forest `BranchGraph W (r.stateAt n)`, a marked port `q` whose endpoints
are already reachable in `CompletedJoinGraph W r n` must itself be an edge of
`CompletedJoinGraph W r n`. -/
theorem hasBranch_reachable_completed_adj
    (run : r.IsExecution (network W.toLinks)) {n q}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (br : HasBranch (r.stateAt n) (W.source q) q)
    (reach : (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    (CompletedJoinGraph W r n).Adj (W.source q) (W.target q) := by
  let B := BranchGraph W (r.stateAt n)
  let H := CompletedJoinGraph W r n
  have branch : B.Adj (W.source q) (W.target q) := Or.inl ⟨q,rfl,rfl,br⟩
  have extended : H ⊔ edge (W.source q) (W.target q) ≤ B :=
    sup_le (completed_join_graph_le_branch W run n) ((edge_le_iff (G := B)).2 (Or.inr branch))
  have acyclic := forest.anti extended
  rcases (isAcyclic_sup_fromEdgeSet_iff.mp acyclic).2 reach with same | adj
  · exact (branch.ne same).elim
  · exact adj

private theorem receiveConnect_nonbasic (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l : Nat) (cond : CompletedConnect ports w s p l) :
    (receiveConnect ports w s p l).status p ≠ .basic := by
  unfold receiveConnect
  dsimp only
  set sw : State Port := wake ports w s
  rcases cond with lt | nonBasic
  · rw [ite_eq_left lt]
    cases hcore : sw.core with
    | none => simp [select]
    | some c =>
      cases hph : sw.phase <;> simp [emit,select]
  · by_cases hlt : l < sw.level
    · rw [ite_eq_left hlt]
      cases hcore : sw.core with
      | none => simp [select]
      | some c =>
        cases hph : sw.phase <;> simp [emit,select]
    · rw [ite_eq_right hlt, ite_eq_right nonBasic]
      simpa [emit] using nonBasic

/-- Completing a `Connect` on directed port `e` at step `r0` leaves the reverse
port `W.reverse e` non-`.basic` at `r0 + 1` (either `receiveConnect` marks it
`.branch` on strict absorption, or `CompletedConnect` already required it to be
non-`.basic`). -/
theorem JoinCompletedAt.receiver_nonbasic_after
    (run : r.IsExecution (network W.toLinks)) {e r0}
    (done : JoinCompletedAt W.toLinks r e r0) :
    (r.stateAt (r0 + 1) (.inl (W.target e))).status (W.reverse e) ≠ .basic := by
  obtain ⟨l,t,tail,ev,head,cond⟩ := done
  have post : r.stateAt (r0 + 1) = t := by simp only [Path.stateAt,ev]
  have eff := service_head_effect run.2 ev head
  rw [post,eff]
  exact receiveConnect_nonbasic (W.incident (W.target e)) W.weight _ (W.reverse e) l cond

/-- With unique ports between ordered node pairs (`onePort`), a `.basic` port
`q` at step `k` cannot yet be an edge of `CompletedJoinGraph W r k`. -/
theorem basic_not_completed_adj
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {a b}, W.source a = W.source b → W.target a = W.target b → a = b)
    {k q} (isBasic : (r.stateAt k (.inl (W.source q))).status q = .basic) :
    ¬ (CompletedJoinGraph W r k).Adj (W.source q) (W.target q) := by
  intro adj
  rcases adj with ⟨e,src,dst,r0,r0k,done⟩ | ⟨e,src,dst,r0,r0k,done⟩
  · have eqE : e = q := onePort src dst
    rw [eqE] at done
    have br := branch_persists run.2 r0k.le (done.sender_branch run)
    rw [HasBranch,isBasic] at br
    contradiction
  · have eqE : e = W.reverse q := onePort (by rw [src,W.source_reverse]) (by rw [dst,W.target_reverse])
    rw [eqE] at done
    have nb := done.receiver_nonbasic_after run
    rw [W.target_reverse,W.reverse_reverse] at nb
    exact nonbasic_persists run.2 (Nat.succ_le_of_lt r0k) nb isBasic

variable [Countable Node] [Countable Port]

/-- In a quiet execution with `unmarked`, `forest`, and `onePort`, following a
physically sent `.changeRoot` at `s < n` from inside `i`'s
`CompletedJoinGraph W r n` component reaches before `n` one of three outcomes:
1. a **strictly post-`s` fresh `JoinCompletedAt`** inside `i`'s component (a
   port `q` that was `.basic` at `j_last > s` and completed a join at `r0` with
   `j_last ≤ r0 < n`),
2. a `.changeRoot` service `j < n` inside `i`'s component with `bestHop = none`, or
3. a `.changeRoot` service `j < n` inside `i`'s component whose `bestHop = some q`
   has `status q = .rejected` (`¬ BestHopUnrejected`). -/
theorem quiet_changeRoot_from_component_reaches_post_join_or_obstruction
    (fair : r.IsFairExecution (tasks W.toLinks))
    (onePort : ∀ {a b}, W.source a = W.source b → W.target a = W.target b → a = b)
    {n i s p tx}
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
    (sn : s < n)
    (sent : r.events.get? s = some (.send p .changeRoot,tx)) :
    (∃ j_last r0 q, s < j_last ∧ j_last ≤ r0 ∧ r0 < n ∧
      (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      (CompletedJoinGraph W r n).Reachable i (W.target q) ∧
      ¬ (CompletedJoinGraph W r j_last).Adj (W.source q) (W.target q) ∧
      (JoinCompletedAt W.toLinks r q r0 ∨ JoinCompletedAt W.toLinks r (W.reverse q) r0)) ∨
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
  suffices h : ∀ dist, ∀ s p tx, dist = n - s → s < n →
      (CompletedJoinGraph W r n).Reachable i (W.source p) →
      r.events.get? s = some (.send p .changeRoot,tx) →
      (∃ j_last r0 q, s < j_last ∧ j_last ≤ r0 ∧ r0 < n ∧
        (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
        (CompletedJoinGraph W r n).Reachable i (W.target q) ∧
        ¬ (CompletedJoinGraph W r j_last).Adj (W.source q) (W.target q) ∧
        (JoinCompletedAt W.toLinks r q r0 ∨ JoinCompletedAt W.toLinks r (W.reverse q) r0)) ∨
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
        (CompletedJoinGraph W r n).Reachable i (W.target p')) from
    h (n - s) s p tx rfl sn insideSrc sent
  intro dist
  induction dist using Nat.strong_induction_on with
  | ind dist ih =>
    intro s p tx hdist sn insideP sent
    obtain ⟨d,j,rx,u,tail,sd,dj,jn,_,evJ,headJ⟩ :=
      quiet_changeRoot_serviced fair noRecv deferred sent
    have brP : HasBranch (r.stateAt n) (W.source p) p :=
      branch_persists fair.1.2 sn.le (sent_changeRoot_uses_current_best fair.1 sent).2
    have insideTgt : (CompletedJoinGraph W r n).Reachable i (W.target p) := by
      by_contra outTgt
      exact unmarked ⟨p,insideP,outTgt,brP⟩
    have postJ : r.stateAt (j + 1) (.inl (W.target p)) =
        followBest {r.stateAt j (.inl (W.target p)) with inbox := tail} := by
      have post : r.stateAt (j + 1) = u := by simp only [Path.stateAt,evJ]
      rw [post, service_head_effect fair.1.2 evJ headJ]
      rfl
    cases hbh : (r.stateAt j (.inl (W.target p))).bestHop with
    | none =>
      exact Or.inr (Or.inl ⟨p,j,u,tail,sd.trans dj,jn,evJ,headJ,hbh,insideTgt⟩)
    | some q =>
      cases hst : (r.stateAt j (.inl (W.target p))).status q with
      | branch =>
        obtain ⟨finish,drains⟩ := fair_live_outbox_flush fair (i := W.target p) (first := j + 1)
          (fun h _ => live h (W.target p))
        have memOut : (q,.changeRoot) ∈ (r.stateAt (j + 1) (.inl (W.target p))).outbox := by
          rw [postJ]
          simp [followBest,hbh,hst,emit]
        have ownerQ : W.source q = W.target p := outbox_packet_at_source fair.1 memOut
        obtain ⟨s',js',z',sentCR,_⟩ := drains.member_sent_and_received memOut
        have s'n : s' < n := Nat.lt_of_not_ge (fun ge => noSend s' ge q .changeRoot z' sentCR)
        have ss' : s < s' := (sd.trans dj).trans (Nat.lt_of_succ_le js')
        have distLt : n - s' < dist := by omega
        rcases ih (n - s') distLt s' q z' rfl s'n (ownerQ.symm ▸ insideTgt) sentCR with
          ⟨j_last,r0,q',s'j,jr0,r0n,inS,inT,noAdj,done⟩ |
          ⟨p',j',u',tail',s'j',j'n,evJ',headJ',bhJ',inT⟩ |
          ⟨p',j',q',u',tail',s'j',j'n,evJ',headJ',bhJ',rejJ',inT⟩
        · exact Or.inl ⟨j_last,r0,q',ss'.trans s'j,jr0,r0n,inS,inT,noAdj,done⟩
        · exact Or.inr (Or.inl ⟨p',j',u',tail',ss'.trans s'j',j'n,evJ',headJ',bhJ',inT⟩)
        · exact Or.inr (Or.inr ⟨p',j',q',u',tail',ss'.trans s'j',j'n,evJ',headJ',bhJ',rejJ',inT⟩)
      | basic =>
        obtain ⟨finish,drains⟩ := fair_live_outbox_flush fair (i := W.target p) (first := j + 1)
          (fun h _ => live h (W.target p))
        have memOut : (q,.connect (r.stateAt j (.inl (W.target p))).level) ∈
            (r.stateAt (j + 1) (.inl (W.target p))).outbox := by
          rw [postJ]
          simp [followBest,hbh,hst,emit,select]
        have ownerQ : W.source q = W.target p := outbox_packet_at_source fair.1 memOut
        obtain ⟨s',js',z',sentC,_⟩ := drains.member_sent_and_received memOut
        have s'n : s' < n := Nat.lt_of_not_ge (fun ge => noSend s' ge q _ z' sentC)
        have brQ' : HasBranch (r.stateAt n) (W.source q) q :=
          branch_persists fair.1.2 s'n.le (sent_connect_has_branch fair.1 sentC)
        have inSrcQ : (CompletedJoinGraph W r n).Reachable i (W.source q) := ownerQ.symm ▸ insideTgt
        have inTgtQ : (CompletedJoinGraph W r n).Reachable i (W.target q) := by
          by_contra outTgtQ
          exact unmarked ⟨q,inSrcQ,outTgtQ,brQ'⟩
        have adjN : (CompletedJoinGraph W r n).Adj (W.source q) (W.target q) :=
          hasBranch_reachable_completed_adj fair.1 forest brQ' (inSrcQ.symm.trans inTgtQ)
        have isBasicJ : (r.stateAt j (.inl (W.source q))).status q = .basic := by
          rw [ownerQ]; exact hst
        have notAdjJ : ¬ (CompletedJoinGraph W r j).Adj (W.source q) (W.target q) :=
          basic_not_completed_adj fair.1 onePort isBasicJ
        rcases adjN with ⟨e,src,dst,r0,r0n,done⟩ | ⟨e,src,dst,r0,r0n,done⟩
        · have eqE : e = q := onePort src dst
          rw [eqE] at done
          have jr0 : j ≤ r0 := by
            by_contra lt
            exact notAdjJ (Or.inl ⟨q,rfl,rfl,r0,Nat.lt_of_not_ge lt,done⟩)
          exact Or.inl ⟨j,r0,q,sd.trans dj,jr0,r0n,inSrcQ,inTgtQ,notAdjJ,Or.inl done⟩
        · have eqE : e = W.reverse q :=
            onePort (by rw [src,W.source_reverse]) (by rw [dst,W.target_reverse])
          rw [eqE] at done
          have jr0 : j ≤ r0 := by
            by_contra lt
            exact notAdjJ (Or.inr ⟨W.reverse q,W.source_reverse q,W.target_reverse q,r0,
              Nat.lt_of_not_ge lt,done⟩)
          exact Or.inl ⟨j,r0,q,sd.trans dj,jr0,r0n,inSrcQ,inTgtQ,notAdjJ,Or.inr done⟩
      | rejected =>
        exact Or.inr (Or.inr ⟨p,j,q,u,tail,sd.trans dj,jn,evJ,headJ,hbh,hst,insideTgt⟩)


end DistributedAlgorithms.GHS.Protocol


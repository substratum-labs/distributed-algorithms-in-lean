import DistributedAlgorithms.IOA.AsyncGHSQuietChangeRootTermination

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `unmarked` (no port with `HasBranch` crosses out of `i`'s
`CompletedJoinGraph W r n` component), following a physically sent `.changeRoot`
from inside `i`'s component stays strictly inside `i`'s component along directed
`HasBranch` hops, and terminates before `n` at either:
1. a physical `.connect l` send `s'` (`s < s' < n`) on a port `q` whose **both**
   endpoints `W.source q` and `W.target q` lie in `i`'s `CompletedJoinGraph W r n`
   component and `HasBranch (r.stateAt n) (W.source q) q`, or
2. a `.changeRoot` service `j < n` at `W.target p'` inside `i`'s component with
   `(r.stateAt j (.inl (W.target p'))).bestHop = none`. -/
theorem quiet_changeRoot_from_component_stays_inside
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n i s p tx}
    (noSend : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.send e m,t))
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m,t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (deferred : ∀ x e m, (e,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (unmarked : ¬ ∃ q, (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) ∧
      HasBranch (r.stateAt n) (W.source q) q)
    (insideSrc : (CompletedJoinGraph W r n).Reachable i (W.source p))
    (sn : s < n)
    (sent : r.events.get? s = some (.send p .changeRoot,tx)) :
    (∃ s' q l z, s < s' ∧ s' < n ∧
      r.events.get? s' = some (.send q (.connect l),z) ∧
      HasBranch (r.stateAt n) (W.source q) q ∧
      (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      (CompletedJoinGraph W r n).Reachable i (W.target q)) ∨
    (∃ p' j u tail, s < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p') (),u) ∧
      (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
      (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
      (CompletedJoinGraph W r n).Reachable i (W.target p')) := by
  suffices h : ∀ dist, ∀ s p tx, dist = n - s → s < n →
      (CompletedJoinGraph W r n).Reachable i (W.source p) →
      r.events.get? s = some (.send p .changeRoot,tx) →
      (∃ s' q l z, s < s' ∧ s' < n ∧
        r.events.get? s' = some (.send q (.connect l),z) ∧
        HasBranch (r.stateAt n) (W.source q) q ∧
        (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
        (CompletedJoinGraph W r n).Reachable i (W.target q)) ∨
      (∃ p' j u tail, s < j ∧ j < n ∧
        r.events.get? j = some (.internal (W.target p') (),u) ∧
        (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
        (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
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
      exact Or.inr ⟨p,j,u,tail,sd.trans dj,jn,evJ,headJ,hbh,insideTgt⟩
    | some q =>
      obtain ⟨finish,drains⟩ := fair_live_outbox_flush fair (i := W.target p) (first := j + 1)
        (fun h _ => live h (W.target p))
      by_cases brQ : (r.stateAt j (.inl (W.target p))).status q = .branch
      · have memOut : (q,.changeRoot) ∈ (r.stateAt (j + 1) (.inl (W.target p))).outbox := by
          rw [postJ]
          simp [followBest,hbh,brQ,emit]
        have ownerQ : W.source q = W.target p := outbox_packet_at_source fair.1 memOut
        obtain ⟨s',js',z',sentCR,_⟩ := drains.member_sent_and_received memOut
        have s'n : s' < n := Nat.lt_of_not_ge (fun ge => noSend s' ge q .changeRoot z' sentCR)
        have ss' : s < s' := (sd.trans dj).trans (Nat.lt_of_succ_le js')
        have distLt : n - s' < dist := by omega
        rcases ih (n - s') distLt s' q z' rfl s'n (ownerQ.symm ▸ insideTgt) sentCR with
          ⟨s'',q',l',z'',s's'',s''n,sentC,brQ',inSrc,inTgt⟩ |
          ⟨p',j',u',tail',s'j',j'n,evJ',headJ',bhJ',inTgt⟩
        · exact Or.inl ⟨s'',q',l',z'',ss'.trans s's'',s''n,sentC,brQ',inSrc,inTgt⟩
        · exact Or.inr ⟨p',j',u',tail',ss'.trans s'j',j'n,evJ',headJ',bhJ',inTgt⟩
      · have memOut : (q,.connect (r.stateAt j (.inl (W.target p))).level) ∈
            (r.stateAt (j + 1) (.inl (W.target p))).outbox := by
          rw [postJ]
          simp [followBest,hbh,brQ,emit,select]
        have ownerQ : W.source q = W.target p := outbox_packet_at_source fair.1 memOut
        obtain ⟨s',js',z',sentC,_⟩ := drains.member_sent_and_received memOut
        have s'n : s' < n := Nat.lt_of_not_ge (fun ge => noSend s' ge q _ z' sentC)
        have ss' : s < s' := (sd.trans dj).trans (Nat.lt_of_succ_le js')
        have brQ' : HasBranch (r.stateAt n) (W.source q) q :=
          branch_persists fair.1.2 s'n.le (sent_connect_has_branch fair.1 sentC)
        have inSrcQ : (CompletedJoinGraph W r n).Reachable i (W.source q) := ownerQ.symm ▸ insideTgt
        have inTgtQ : (CompletedJoinGraph W r n).Reachable i (W.target q) := by
          by_contra outTgtQ
          exact unmarked ⟨q,inSrcQ,outTgtQ,brQ'⟩
        exact Or.inl ⟨s',q,(r.stateAt j (.inl (W.target p))).level,z',ss',s'n,sentC,brQ',inSrcQ,inTgtQ⟩

/-- Wrapper for either `.changeRoot` or `.connect l` sent from inside `i`'s
component under `unmarked`. -/
theorem quiet_followBest_from_component_stays_inside
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n i s p z}
    (noSend : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.send e m,t))
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m,t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (deferred : ∀ x e m, (e,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (unmarked : ¬ ∃ q, (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) ∧
      HasBranch (r.stateAt n) (W.source q) q)
    (insideSrc : (CompletedJoinGraph W r n).Reachable i (W.source p))
    (sn : s < n)
    (sent : r.events.get? s = some (.send p .changeRoot,z) ∨
      ∃ l, r.events.get? s = some (.send p (.connect l),z)) :
    (∃ s' q l z', s ≤ s' ∧ s' < n ∧
      r.events.get? s' = some (.send q (.connect l),z') ∧
      HasBranch (r.stateAt n) (W.source q) q ∧
      (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      (CompletedJoinGraph W r n).Reachable i (W.target q)) ∨
    (∃ p' j u tail, s < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p') (),u) ∧
      (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
      (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
      (CompletedJoinGraph W r n).Reachable i (W.target p')) := by
  rcases sent with sentCR | ⟨l,sentC⟩
  · rcases quiet_changeRoot_from_component_stays_inside fair noSend noRecv live deferred
        unmarked insideSrc sn sentCR with
      ⟨s',q,l',z',ss',s'n,hC,hB,inS,inT⟩ | hEmpty
    · exact Or.inl ⟨s',q,l',z',ss'.le,s'n,hC,hB,inS,inT⟩
    · exact Or.inr hEmpty
  · have brP : HasBranch (r.stateAt n) (W.source p) p :=
      branch_persists fair.1.2 sn.le (sent_connect_has_branch fair.1 sentC)
    have inTgtP : (CompletedJoinGraph W r n).Reachable i (W.target p) := by
      by_contra outTgtP
      exact unmarked ⟨p,insideSrc,outTgtP,brP⟩
    exact Or.inl ⟨s,p,l,z,le_rfl,sn,sentC,brP,insideSrc,inTgtP⟩


end DistributedAlgorithms.GHS.Protocol


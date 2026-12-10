import DistributedAlgorithms.IOA.AsyncGHSCoreReportOutcome

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Any physically sent `.changeRoot` at `s < n` in a quiet execution
(`noRecv ≥ n`, `deferred`) is delivered at `d` and serviced at `j` strictly
before `n`, because `DeferredAt` is `False` on `.changeRoot`. -/
theorem quiet_changeRoot_serviced
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n s p tx}
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m,t))
    (deferred : ∀ x e m, (e,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (sent : r.events.get? s = some (.send p .changeRoot,tx)) :
    ∃ d j rx u tail, s < d ∧ d < j ∧ j < n ∧
      r.events.get? d = some (.receive p .changeRoot,rx) ∧
      r.events.get? j = some (.internal (W.target p) (),u) ∧
      (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p,.changeRoot) :: tail := by
  obtain ⟨d,sd,rx,recEv,_⟩ :=
    PointToPoint.network_send_eventually_received (endpoints W.toLinks) (processTasks W.toLinks) r p fair sent
  have dn : d < n := Nat.lt_of_not_ge (fun ge => noRecv d ge p .changeRoot rx recEv)
  have labelIn : d ∈ inboxDeliveryLabels W.toLinks r (W.target p) (d + 1) := by
    have hocc : inboxOccurrences W.toLinks r (W.target p) (d + 1) =
        inboxOccurrences W.toLinks r (W.target p) d ++ [(d,W.reverse p,.changeRoot)] := by
      simp [inboxOccurrences,recEv]
    simp [inboxDeliveryLabels,hocc]
  rcases label_waits_or_serviced W.toLinks (Nat.succ_le_of_lt dn) labelIn with
    waits | ⟨j,dj1,jn,u,rest,evJ,headLbl⟩
  · exfalso
    obtain ⟨⟨lbl,q,m⟩,memOcc,hd⟩ := List.mem_map.mp waits
    dsimp only at hd
    obtain ⟨t,hrec⟩ := inbox_occurrence_label_is_delivery W.toLinks memOcc
    rw [hd,recEv] at hrec
    have ⟨⟨hp,hm⟩,_⟩ : (p = W.reverse q ∧ Packet.changeRoot = m) ∧ W.target (W.reverse q) = W.target p := by
      simpa using hrec
    have hq : q = W.reverse p := by rw [hp, W.reverse_reverse]
    have memInb : (W.reverse p,.changeRoot) ∈ (r.stateAt n (.inl (W.target p))).inbox := by
      rw [← inbox_occurrences_erase W.toLinks fair.1 (W.target p) n]
      exact List.mem_map.mpr ⟨(lbl,q,m),memOcc,by simp [hq,hm.symm]⟩
    exact deferred (W.target p) (W.reverse p) .changeRoot memInb
  · cases hocc : inboxOccurrences W.toLinks r (W.target p) j with
    | nil => simp [inboxDeliveryLabels,hocc] at headLbl
    | cons entry entries =>
      rcases entry with ⟨lbl,q,m⟩
      simp only [inboxDeliveryLabels,hocc,List.map_cons,List.cons.injEq] at headLbl
      obtain ⟨t,hrec⟩ := inbox_occurrence_label_is_delivery W.toLinks (hocc ▸ List.mem_cons_self ..)
      rw [headLbl.1,recEv] at hrec
      have ⟨⟨hp,hm⟩,_⟩ : (p = W.reverse q ∧ Packet.changeRoot = m) ∧ W.target (W.reverse q) = W.target p := by
        simpa using hrec
      have hq : q = W.reverse p := by rw [hp, W.reverse_reverse]
      have head : (r.stateAt j (.inl (W.target p))).inbox =
          (W.reverse p,.changeRoot) :: entries.map Prod.snd := by
        have h := (inbox_occurrences_erase W.toLinks fair.1 (W.target p) j).symm
        rw [hocc,List.map_cons] at h
        simpa [hq,hm.symm] using h
      exact ⟨d,j,rx,u,entries.map Prod.snd,sd,Nat.lt_of_succ_le dj1,jn,recEv,evJ,head⟩

/-- In a quiet execution (`noSend ≥ n`, `noRecv ≥ n`, `live`, `deferred`),
following a physically sent `.changeRoot` at `s < n` along `followBest` steps
strictly advances the event index (`s < s' < n`) and therefore terminates
before `n` at either:
1. a physical `.connect l` send `s'` (`s < s' < n`) on a port `q` with
   `HasBranch (r.stateAt n) (W.source q) q` and `(BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.source q)`, or
2. a `.changeRoot` service `j < n` on some port `p'` with
   `(BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p')` and
   `(r.stateAt j (.inl (W.target p'))).bestHop = none`. -/
theorem quiet_changeRoot_reaches_connect_or_empty_bestHop
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n s p tx}
    (noSend : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.send e m,t))
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m,t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (deferred : ∀ x e m, (e,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (sn : s < n)
    (sent : r.events.get? s = some (.send p .changeRoot,tx)) :
    (∃ s' q l z, s < s' ∧ s' < n ∧
      r.events.get? s' = some (.send q (.connect l),z) ∧
      HasBranch (r.stateAt n) (W.source q) q ∧
      (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.source q)) ∨
    (∃ p' j u tail, s < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p') (),u) ∧
      (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
      (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
      (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p')) := by
  suffices h : ∀ dist, ∀ s p tx, dist = n - s → s < n →
      r.events.get? s = some (.send p .changeRoot,tx) →
      (∃ s' q l z, s < s' ∧ s' < n ∧
        r.events.get? s' = some (.send q (.connect l),z) ∧
        HasBranch (r.stateAt n) (W.source q) q ∧
        (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.source q)) ∨
      (∃ p' j u tail, s < j ∧ j < n ∧
        r.events.get? j = some (.internal (W.target p') (),u) ∧
        (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
        (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
        (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p')) from
    h (n - s) s p tx rfl sn sent
  intro dist
  induction dist using Nat.strong_induction_on with
  | ind dist ih =>
    intro s p tx hdist sn sent
    obtain ⟨d,j,rx,u,tail,sd,dj,jn,_,evJ,headJ⟩ :=
      quiet_changeRoot_serviced fair noRecv deferred sent
    have brP : HasBranch (r.stateAt n) (W.source p) p :=
      branch_persists fair.1.2 sn.le (sent_changeRoot_uses_current_best fair.1 sent).2
    have adjP : (BranchGraph W (r.stateAt n)).Adj (W.source p) (W.target p) :=
      Or.inl ⟨p,rfl,rfl,brP⟩
    have postJ : r.stateAt (j + 1) (.inl (W.target p)) =
        followBest {r.stateAt j (.inl (W.target p)) with inbox := tail} := by
      have post : r.stateAt (j + 1) = u := by simp only [Path.stateAt,evJ]
      rw [post, service_head_effect fair.1.2 evJ headJ]
      rfl
    cases hbh : (r.stateAt j (.inl (W.target p))).bestHop with
    | none =>
      exact Or.inr ⟨p,j,u,tail,sd.trans dj,jn,evJ,headJ,hbh,adjP.reachable⟩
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
        rcases ih (n - s') distLt s' q z' rfl s'n sentCR with
          ⟨s'',q',l',z'',s's'',s''n,sentC,brQ',reachQ⟩ |
          ⟨p',j',u',tail',s'j',j'n,evJ',headJ',bhJ',reachT⟩
        · exact Or.inl ⟨s'',q',l',z'',ss'.trans s's'',s''n,sentC,brQ',
            adjP.reachable.trans (ownerQ ▸ reachQ)⟩
        · exact Or.inr ⟨p',j',u',tail',ss'.trans s'j',j'n,evJ',headJ',bhJ',
            adjP.reachable.trans (ownerQ ▸ reachT)⟩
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
        exact Or.inl ⟨s',q,(r.stateAt j (.inl (W.target p))).level,z',ss',s'n,sentC,brQ',
          ownerQ.symm ▸ adjP.reachable⟩

/-- Convenience wrapper for either `.changeRoot` or `.connect l` sent at `s < n`
(matching the output of `parent_report_service_halts_or_sends_followBest`). -/
theorem quiet_followBest_send_reaches_connect_or_empty_bestHop
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n s p z}
    (noSend : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.send e m,t))
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m,t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (deferred : ∀ x e m, (e,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (sn : s < n)
    (sent : r.events.get? s = some (.send p .changeRoot,z) ∨
      ∃ l, r.events.get? s = some (.send p (.connect l),z)) :
    (∃ s' q l z', s ≤ s' ∧ s' < n ∧
      r.events.get? s' = some (.send q (.connect l),z') ∧
      HasBranch (r.stateAt n) (W.source q) q ∧
      (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.source q)) ∨
    (∃ p' j u tail, s < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p') (),u) ∧
      (r.stateAt j (.inl (W.target p'))).inbox = (W.reverse p',.changeRoot) :: tail ∧
      (r.stateAt j (.inl (W.target p'))).bestHop = none ∧
      (BranchGraph W (r.stateAt n)).Reachable (W.source p) (W.target p')) := by
  rcases sent with sentCR | ⟨l,sentC⟩
  · rcases quiet_changeRoot_reaches_connect_or_empty_bestHop fair noSend noRecv live deferred sn sentCR with
      ⟨s',q,l',z',ss',s'n,hC,hB,hR⟩ | hEmpty
    · exact Or.inl ⟨s',q,l',z',ss'.le,s'n,hC,hB,hR⟩
    · exact Or.inr hEmpty
  · have brP : HasBranch (r.stateAt n) (W.source p) p :=
      branch_persists fair.1.2 sn.le (sent_connect_has_branch fair.1 sentC)
    exact Or.inl ⟨s,p,l,z,le_rfl,sn,sentC,brP,SimpleGraph.Reachable.refl (W.source p)⟩


end DistributedAlgorithms.GHS.Protocol


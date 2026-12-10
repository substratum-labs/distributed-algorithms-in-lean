import DistributedAlgorithms.IOA.AsyncGHSQuietMinimumProbe

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem marked_completed_exit_is_pending
    (run : r.IsExecution (network W.toLinks))
    {n e}
    (mark : HasBranch (r.stateAt n) (W.source e) e)
    (crosses : ¬ (CompletedJoinGraph W r n).Reachable (W.source e) (W.target e)) :
    PendingJoin W.toLinks (r.stateAt n) e := by
  rcases branch_has_pending_or_completed_join run mark with pending | forward | backward
  · exact pending
  · exact (crosses (show (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) from
      Or.inl ⟨e,rfl,rfl,forward⟩).reachable).elim
  · exact (crosses (show (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) from
      Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,backward⟩).reachable).elim

section Fair

variable [Countable Node] [Countable Port]

/-- In a physically quiet, aligned state, a marked port crossing a
completed cut has a pending Connect at its exact certified source rank.
The destination is still Basic and cannot be above the source rank. -/
theorem quiet_marked_exit_has_basic_target_at_most_source_level
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n e}
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k < n, BoundaryCertificate W r k)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (aligned : ∀ i, (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (awake : (r.stateAt n (.inl (W.target e))).phase ≠ .asleep)
    (deferred : ∀ p m, (p,m) ∈ (r.stateAt n (.inl (W.target e))).inbox →
      DeferredAt (W.incident (W.target e)) W.weight (r.stateAt n (.inl (W.target e))) p m)
    (mark : HasBranch (r.stateAt n) (W.source e) e)
    (crosses : ¬ (CompletedJoinGraph W r n).Reachable (W.source e) (W.target e)) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source e) (W.target e) ∧
      (r.stateAt n (.inl (W.target e))).status (W.reverse e) = .basic ∧
      (r.stateAt n (.inl (W.target e))).level ≤ (r.stateAt n (.inl (W.source e))).level := by
  obtain ⟨tag,queued | wire | buffered⟩ := marked_completed_exit_is_pending fair.1 mark crosses
  next queued =>
    have empty := (fair_physically_quiet_wire_and_outbox_empty fair noReceive noSend live).2
    exact (List.not_mem_nil ((empty (W.source e)) ▸ queued)).elim
  next wire =>
    have empty := (fair_physically_quiet_wire_and_outbox_empty fair noReceive noSend live).1
    exact (List.not_mem_nil ((empty e) ▸ wire)).elim
  next buffered =>
    obtain ⟨_,basic,_⟩ := deferred_connect_exposes_unilateral_branch fair.1 awake buffered
      (deferred _ _ buffered)
    obtain ⟨a,an,t,sent,receiverLe,_⟩ :=
      deferred_connect_has_at_least_sender_or_level_drop fair.1 buffered (deferred _ _ buffered)
    rw [W.reverse_reverse] at sent
    have staged k (kn : k < n) p label action state event absent queued missing :=
      (certified k kn).staging p label ⟨action,state,event,absent,queued,missing⟩
    have linked : InitiatesUseCompletedLinks W r n := fun k kn => (certified k kn).completedInitiate
    have earlierJoins := completed_join_certificates_of_certified_connect_staging fair.1 distinct onePort
      (fun k kn => (certified k kn).upper) forest linked staged
    have absent : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) :=
      fun edge => crosses edge.reachable
    have absentAtSend := fun edge => absent (completed_join_graph_mono W an.le edge)
    obtain ⟨selected,tagAtSend⟩ := physical_connect_certified_from_earlier_staging fair.1 distinct sent
      absentAtSend (fun k ka => staged k (ka.trans an) e) (fun k ka => earlierJoins k (ka.trans an))
    obtain ⟨minimum,sameRank⟩ := pending_minimum_and_level_survive_certified_interval W distinct an.le
      selected absent (fun k _ kn => earlierJoins k kn)
    have tagAtObservation := tagAtSend.trans sameRank.symm
    exact ⟨minimum,basic,receiverLe.trans_eq (tagAtObservation.trans (aligned (W.source e)).symm)⟩

/-- At least one minimum component in a quiet, aligned state has no
outgoing Branch port. Otherwise the lightest cut edge incident to a
minimum component is selected in both directions, contradicting the
Basic mark forced at its quiet receiver. -/
theorem quiet_has_minimum_component_without_marked_exit
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n level}
    (nonemptyMinimum : ∃ i, (r.stateAt n (.inl i)).level = level)
    (minimumLevel : ∀ i, level ≤ (r.stateAt n (.inl i)).level)
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k < n, BoundaryCertificate W r k)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (aligned : ∀ i, (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (awake : ∀ i, (r.stateAt n (.inl i)).phase ≠ .asleep)
    (deferred : ∀ i p m, (p,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (W.incident i) W.weight (r.stateAt n (.inl i)) p m) :
    ∃ i, (r.stateAt n (.inl i)).level = level ∧
      ¬ ∃ e, (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
        HasBranch (r.stateAt n) (W.source e) e := by
  classical
  let H := CompletedJoinGraph W r n
  let mark := fun e => HasBranch (r.stateAt n) (W.source e) e
  let localLevel := fun x => (r.stateAt n (.inl x)).level
  have sameLevel {u v} (path : H.Reachable u v) : localLevel u = localLevel v := by
    change (r.stateAt n (.inl u)).level = (r.stateAt n (.inl v)).level
    rw [aligned,aligned]
    exact completedLevels_eq_of_reachable W path
  by_contra! every
  let qualifies := fun e => localLevel (W.source e) = level ∧ ¬ H.Reachable (W.source e) (W.target e)
  have available : ∃ w, ∃ e, qualifies e ∧ W.weight e = w := by
    obtain ⟨i,least⟩ := nonemptyMinimum
    obtain ⟨e,fromSource,notToTarget,_⟩ := every i least
    exact ⟨W.weight e,e,⟨(sameLevel fromSource).symm.trans least,
      fun connected => notToTarget (fromSource.trans connected)⟩,rfl⟩
  obtain ⟨e,eligible,lightest⟩ := Nat.find_spec available
  have light {q} (qEligible : qualifies q) : W.weight e ≤ W.weight q :=
    lightest.trans_le (Nat.find_min' available ⟨q,qEligible,rfl⟩)
  have certifiedMarked {q} (marked : mark q) (across : ¬ H.Reachable (W.source q) (W.target q)) :=
    quiet_marked_exit_has_basic_target_at_most_source_level fair distinct onePort
      noReceive noSend live certified forest aligned (awake _) (deferred _) marked across
  have edgeWeight {p q} (same : W.weight p = W.weight q) :
      s(W.source p,W.target p) = s(W.source q,W.target q) := by
    apply distinct ((W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩) ((W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩)
    simpa only [W.correct_weight] using same
  have chosen {p} (eligiblePort : qualifies p) (weight : W.weight p = W.weight e) : mark p := by
    obtain ⟨q,fromSource,notToTarget,marked⟩ := every (W.source p) eligiblePort.1
    have exit : ¬ H.Reachable (W.source q) (W.target q) :=
      fun path => notToTarget (fromSource.trans path)
    obtain ⟨selected,_,_⟩ := certifiedMarked marked exit
    have le : W.weight q ≤ W.weight p := by
      simpa only [W.correct_weight] using selected.2.2 (W.source p) (W.target p)
        fromSource.symm (fun path => eligiblePort.2 (fromSource.trans path))
        ((W.adjacent_iff ..).mpr ⟨p,rfl,rfl⟩)
    have qEligible : qualifies q := ⟨(sameLevel fromSource).symm.trans eligiblePort.1,exit⟩
    have same := edgeWeight (le_antisymm le (weight.trans_le (light qEligible)))
    rcases Sym2.eq_iff.mp same with ⟨source,target⟩ | ⟨source,_⟩
    · exact onePort source target ▸ marked
    · exact (eligiblePort.2 (source ▸ fromSource)).elim
  have markE := chosen eligible rfl
  obtain ⟨_,basic,targetLe⟩ := certifiedMarked markE eligible.2
  have targetMin : localLevel (W.target e) = level :=
    le_antisymm (targetLe.trans_eq eligible.1) (minimumLevel _)
  have reverseEligible : qualifies (W.reverse e) := by
    dsimp only [qualifies]
    rw [W.source_reverse,W.target_reverse]
    exact ⟨targetMin,fun path => eligible.2 path.symm⟩
  have markedBack := chosen reverseEligible (W.toLinks.weight_reverse e)
  unfold mark HasBranch at markedBack
  rw [W.source_reverse,basic] at markedBack
  cases markedBack

/-- If an aligned quiet execution is still disconnected, a
minimum-level component without outgoing Branch marks has an actual
Basic exit in the underlying connected graph. -/
theorem quiet_incomplete_has_minimum_component_with_basic_exit
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n}
    (incomplete : ¬ (CompletedJoinGraph W r n).Preconnected)
    (noReceive : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.receive p m,t))
    (noSend : ∀ j ≥ n, ∀ p m t, r.events.get? j ≠ some (.send p m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k < n, BoundaryCertificate W r k)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (aligned : ∀ i, (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (awake : ∀ i, (r.stateAt n (.inl i)).phase ≠ .asleep)
    (deferred : ∀ i p m, (p,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (W.incident i) W.weight (r.stateAt n (.inl i)) p m) :
    ∃ i, (∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level) ∧
      (¬ ∃ e, (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
        HasBranch (r.stateAt n) (W.source e) e) ∧
      ∃ e, (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
        (r.stateAt n (.inl (W.source e))).status e = .basic := by
  classical
  have rankExists : ∃ level, ∃ i, (r.stateAt n (.inl i)).level = level := by
    obtain ⟨u,_⟩ := not_forall.mp incomplete
    exact ⟨_,u,rfl⟩
  let level := Nat.find rankExists
  have minimum x : level ≤ (r.stateAt n (.inl x)).level := Nat.find_min' rankExists ⟨x,rfl⟩
  obtain ⟨i,least,unmarked⟩ := quiet_has_minimum_component_without_marked_exit fair distinct onePort
    (Nat.find_spec rankExists) minimum noReceive noSend live certified forest aligned awake deferred
  have proper : ∃ j, ¬ (CompletedJoinGraph W r n).Reachable i j := by
    by_contra! all
    exact incomplete (fun x y => (all x).symm.trans (all y))
  obtain ⟨j,outside⟩ := proper
  let cut := {v | (CompletedJoinGraph W r n).Reachable i v}
  obtain ⟨x,y,fromSource,notToTarget,adj,_⟩ := GHS.exists_lightest_outgoing networkConnected W.edgeWeight cut
    (show i ∈ cut from Reachable.refl _) (show j ∉ cut from outside)
  obtain ⟨e,source,target⟩ := (W.adjacent_iff x y).mp adj
  have sourcePath : (CompletedJoinGraph W r n).Reachable i (W.source e) := by rwa [source]
  have outsideTarget : ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) := by rwa [target]
  refine ⟨i,fun x => least.trans_le (minimum x),unmarked,e,sourcePath,outsideTarget,?_⟩
  cases mark : (r.stateAt n (.inl (W.source e))).status e with
  | basic => rfl
  | branch => exact (unmarked ⟨e,sourcePath,outsideTarget,mark⟩).elim
  | rejected =>
    have linked : InitiatesUseCompletedLinks W r n := fun k kn => (certified k kn).completedInitiate
    exact (outsideTarget (sourcePath.trans
      (rejected_port_endpoints_completed_connected fair.1 distinct linked mark))).elim

end Fair


end DistributedAlgorithms.GHS.Protocol


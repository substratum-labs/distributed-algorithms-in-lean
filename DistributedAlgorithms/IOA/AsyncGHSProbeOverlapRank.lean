import DistributedAlgorithms.IOA.AsyncGHSProbeCoreJoinOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A certified Connect whose physical tag exceeds the receiver's installed
level has an earlier routing obstruction: a receiver level drop or a stale
probe inherited through a settled installation at the sender. -/
theorem CertifiedOverlapConnect.tag_exceeds_receiver_level_has_prior_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e j} (cert : CertifiedOverlapConnect W r e j)
    (done : JoinCompletedAt W.toLinks r e j)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt j)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r j)
    (counts : ∀ k ≤ j, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (tooHigh : (r.stateAt j (.inl (W.target e))).level < cert.tag) :
    ∃ stage < cert.sendAt, ∃ action state,
      r.events.get? stage = some (action, state) ∧
      (e, Packet.connect cert.tag) ∈ (state (.inl (W.source e))).outbox ∧
      JoinLevelObstruction W.toLinks r e cert.tag stage j := by
  obtain ⟨l, q, a, t, x, u, tail, qa, aj, stage, queued, sent, head, result⟩ :=
    first_completed_join_tag_or_stale_probe W run distinct onePort done fresh forest linked counts
  have eq : l = cert.tag := Packet.connect.inj
    (Prod.mk.inj (List.cons.inj (head.symm.trans cert.head)).1).2
  rcases result with fits | obstruction
  · exact (Nat.not_lt_of_ge (eq ▸ fits) tooHigh).elim
  · have sameSend := connect_send_index_unique run sent cert.sent
    exact ⟨q, sameSend ▸ qa, x, u, stage, eq ▸ queued, eq ▸ obstruction⟩

/-- At an overlap completed from its higher-ranked side, the lower-ranked
receiver supplies a minimum exit, and the exact Connect has an earlier
routing obstruction. -/
theorem CertifiedOverlapConnect.higher_rank_source_has_prior_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e j} (cert : CertifiedOverlapConnect W r e j)
    (done : JoinCompletedAt W.toLinks r e j)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt j)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r j)
    (counts : ∀ k ≤ j, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (bounded : (r.stateAt j (.inl (W.target e))).level ≤ completedLevels W r j (W.target e))
    (higher : completedLevels W r j (W.target e) < completedLevels W r j (W.source e)) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j) (W.target e) (W.source e) ∧
    ∃ stage < cert.sendAt, ∃ action state,
      r.events.get? stage = some (action, state) ∧
      (e, Packet.connect cert.tag) ∈ (state (.inl (W.source e))).outbox ∧
      JoinLevelObstruction W.toLinks r e cert.tag stage j := by
  have tooHigh : (r.stateAt j (.inl (W.target e))).level < cert.tag := by
    rw [cert.serviceRank]
    exact bounded.trans_lt higher
  exact ⟨cert.completedCut.2 higher.le,
    cert.tag_exceeds_receiver_level_has_prior_obstruction run distinct onePort done fresh forest linked counts
      tooHigh⟩


end DistributedAlgorithms.GHS.Protocol


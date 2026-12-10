import DistributedAlgorithms.IOA.AsyncGHSHaltUnifiedPeerSpanning

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A stale peer Report ordered before a higher local parent
announcement cannot arise from a fresh core birth on the halt edge.
Under certified prefix accounting and Branch forestness, normalizing
its non-fresh core announcement discharges the reverse-orientation
fresh birth and fresh receiver lag into actual level drops before halt,
leaving only a level drop, a core-overlap routing obstruction, or an
earlier strict absorption on the halt edge. -/
theorem HaltReportTrace.stale_report_higher_successor_reduces_to_drop_obstruction_or_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (older : trace.sendAt < trace.localInstall.sentAt)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (higher : (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ a < h, ∃ cert : CertifiedOverlapConnect W r (W.reverse trace.parent) a,
      ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse trace.parent) cert.tag stage a) ∨
    (∃ a < h, ∃ tag t tail,
      r.events.get? a = some (.internal i (),t) ∧
      (r.stateAt a (.inl i)).inbox = (trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident i) W.weight
        {r.stateAt a (.inl i) with inbox := tail}).level) := by
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  have higherNorm : (r.stateAt trace.localInstall.sentAt (.inl (W.source (W.reverse trace.parent)))).level <
      (r.stateAt h (.inl (W.source trace.parent))).level := by
    rw [W.source_reverse,trace.owner]
    exact higher
  obtain ⟨j,jLtSent,ann,_,already⟩ :=
    trace.stale_peer_report_precludes_fresh_successor run older higherNorm linked
  rw [trace.owner] at ann
  have jh : j < h := jLtSent.trans
    (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
  rcases ann.fresh_or_reciprocal_rank_origin run distinct onePort jh forest linked with
      notAdj | ⟨a,aLtJ,freshA,revAnn | ⟨tag,t,tail,aEvent,aHead,aStrict⟩⟩ | drop
  · have adjRev : (CompletedJoinGraph W r j).Adj
        (W.source (W.reverse trace.parent)) (W.target (W.reverse trace.parent)) := by
      rw [W.source_reverse,W.target_reverse]
      exact already.symm
    exact (notAdj adjRev).elim
  · rw [W.toLinks.reverse_reverse] at revAnn
    have freshRev : ¬ (CompletedJoinGraph W r a).Adj (W.source trace.parent) (W.target trace.parent) := by
      intro adj
      apply freshA
      rw [W.source_reverse,W.target_reverse]
      exact adj.symm
    have ah : a < h := aLtJ.trans jh
    have countsA : ∀ m ≤ a, ProbeMessageInvariant W.toLinks (r.stateAt m) :=
      fun m ma => (earlier m (ma.trans_lt ah)).counts
    obtain ⟨cert,origin | lag | ⟨stage,stageLt,obs⟩⟩ :=
      revAnn.fresh_rank_origin_or_lag_or_stale_probe run distinct onePort ah freshRev forest earlier countsA
    · obtain ⟨d,dLtH,desc⟩ :=
        trace.reverse_birth_lagged_peer_forces_drop run origin revAnn lower linked
      exact Or.inl ⟨d,dLtH,W.target trace.parent,desc⟩
    · obtain ⟨_,_,_,_,_,_,z,_,zLtA,desc⟩ :=
        revAnn.fresh_receiver_lag_requires_prior_drop run distinct onePort ah lag freshRev forest earlier
      exact Or.inl ⟨z,zLtA.trans ah,W.source trace.parent,desc⟩
    · exact Or.inr (Or.inl ⟨a,ah,cert,stage,stageLt,obs⟩)
  · rw [W.target_reverse,trace.owner] at aEvent aHead aStrict
    rw [W.toLinks.reverse_reverse] at aHead
    exact Or.inr (Or.inr ⟨a,aLtJ.trans jh,tag,t,tail,aEvent,aHead,aStrict⟩)
  · exact Or.inl drop

/-- Any stale lagged peer Report either exposes a level drop, a
core-overlap routing obstruction, or an earlier strict absorption on
the halt edge, or forces the peer's installed level to have already
reached at least the halted node's level by the time it sent
`trace.localInstall`. -/
theorem HaltReportTrace.stale_report_reduces_to_peer_rise_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (older : trace.sendAt < trace.localInstall.sentAt)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (r.stateAt h (.inl i)).level ≤
      (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level ∨
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ a < h, ∃ cert : CertifiedOverlapConnect W r (W.reverse trace.parent) a,
      ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse trace.parent) cert.tag stage a) ∨
    (∃ a < h, ∃ tag t tail,
      r.events.get? a = some (.internal i (),t) ∧
      (r.stateAt a (.inl i)).inbox = (trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident i) W.weight
        {r.stateAt a (.inl i) with inbox := tail}).level) := by
  by_cases higher : (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level
  · exact Or.inr (trace.stale_report_higher_successor_reduces_to_drop_obstruction_or_absorption
      run distinct onePort older lower higher forest earlier)
  · exact Or.inl (Nat.le_of_not_lt higher)


end DistributedAlgorithms.GHS.Protocol


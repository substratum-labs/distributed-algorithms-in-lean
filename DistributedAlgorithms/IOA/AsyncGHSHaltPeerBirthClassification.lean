import DistributedAlgorithms.IOA.AsyncGHSHaltOldCoreSide
import DistributedAlgorithms.IOA.AsyncGHSHaltReverseBirthDrop
import DistributedAlgorithms.IOA.AsyncGHSFreshCoreLagDrop

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Normalizing the searching-successor branch of a lagged peer Report
under certified prefix accounting and Branch forestness eliminates both
the reverse-orientation fresh core birth and any fresh receiver lag by
reducing them to an actual installed-level decrease before halt. The
remaining alternatives are an earlier routing obstruction at a core
overlap, an earlier strict absorption on the halt edge, a core-origin
exception, a post-birth off-port relay leaving strict installed lag, or
a pre-birth off-port relay whose older logical core lies strictly on
the halted endpoint's side of the birth cut. -/
theorem HaltReportTrace.lagged_peer_successor_classified
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h j} (trace : HaltReportTrace W r i h)
    (successor : (r.stateAt h (.inl i)).level =
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level + 1)
    (jBefore : j < trace.localInstall.sentAt)
    (announcement : CoreAnnouncementAt W.toLinks r (W.reverse trace.parent) j
      (r.stateAt h (.inl i)).level)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q birth, (q = W.reverse trace.parent ∨ q = trace.parent) ∧ birth ≤ j ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage birth) ∨
    (∃ a < j, ∃ tag t tail,
      r.events.get? a = some (.internal i (),t) ∧
      (r.stateAt a (.inl i)).inbox = (trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident i) W.weight
        {r.stateAt a (.inl i) with inbox := tail}).level) ∨
    (∃ k < trace.peerInstall.sentAt,
      CoreRankOriginException W r (k+1) trace.peerInstall.core
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∨
    (∃ k < trace.peerInstall.sentAt, ∃ q u tail, q ≠ trace.parent ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      (u (.inl i)).level < completedLevels W r (k+1) i) ∨
    (∃ birth ≤ j, ∃ k < birth, ∃ q u tail, q ≠ trace.parent ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      ∃ core oldBirth, LogicalParticipationCore W r k i core oldBirth ∧
        W.weight core = trace.peerInstall.core ∧
        W.weight core ≠ W.weight trace.parent ∧
        (CompletedJoinGraph W r birth).Reachable i (W.source core) ∧
        (CompletedJoinGraph W r birth).Reachable i (W.target core) ∧
        ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.source core) ∧
        ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target core)) := by
  have jh : j < h := jBefore.trans
    (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  rcases announcement.certified_rank_origin_or_prior_exception run distinct onePort jh forest earlier with
      ⟨q,birth,qDir,birthLeJ,annBirth,origin | ⟨fresh,lag⟩ | ⟨cert,stage,stageBefore,obs⟩⟩ |
      ⟨a,aLtJ,tag,t,tail,aEvent,aHead,aStrict⟩ |
      ⟨d,dLtH,x,drop⟩
  · rcases qDir with rfl | rfl
    · rw [W.toLinks.reverse_reverse] at origin
      rcases trace.fresh_birth_lagged_peer_uses_off_port_relay_or_drop run distinct onePort
          origin annBirth successor forest earlier with
        drop | ⟨k,kBeforeSend,q',u,tail,otherPort,kEvent,kHead,kBeforeBirth | postLag⟩
      · exact Or.inl drop
      · rcases trace.prebirth_peer_relay_names_older_core_or_exception run distinct onePort
            origin (birthLeJ.trans_lt jh) successor kBeforeBirth kEvent kHead forest earlier with
          ⟨core,oldBirth,logical,coreEq,coreNe⟩ | exc
        · have forestBirth : (BranchGraph W (r.stateAt birth)).IsAcyclic :=
            forest.anti (branch_graph_mono W run.2 (birthLeJ.trans_lt jh).le)
          have logicalSource : LogicalParticipationCore W r k (W.source trace.parent) core oldBirth := by
            rw [trace.owner]
            exact logical
          have side := origin.prebirth_core_stays_on_source_side run logicalSource kBeforeBirth forestBirth
          rw [trace.owner] at side
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨birth,birthLeJ,k,kBeforeBirth,q',u,tail,otherPort,kEvent,kHead,
              core,oldBirth,logical,coreEq,coreNe,side.1,side.2.1,side.2.2.1,side.2.2.2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kBeforeSend,exc⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kBeforeSend,q',u,tail,otherPort,kEvent,kHead,postLag⟩))))
    · rw [W.toLinks.reverse_reverse] at annBirth origin
      have lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
          (r.stateAt h (.inl i)).level := by
        omega
      obtain ⟨d,dLtH,desc⟩ := trace.reverse_birth_lagged_peer_forces_drop run origin annBirth lower linked
      exact Or.inl ⟨d,dLtH,W.target trace.parent,desc⟩
  · obtain ⟨_,_,_,_,_,_,z,_,zLtBirth,desc⟩ :=
      annBirth.fresh_receiver_lag_requires_prior_drop run distinct onePort
        (birthLeJ.trans_lt jh) lag fresh forest earlier
    exact Or.inl ⟨z,zLtBirth.trans (birthLeJ.trans_lt jh),W.source q,desc⟩
  · have qDir' : q = W.reverse trace.parent ∨ q = trace.parent := by
      simpa [W.toLinks.reverse_reverse] using qDir
    exact Or.inr (Or.inl ⟨q,birth,qDir',birthLeJ,cert,stage,stageBefore,obs⟩)
  · rw [W.toLinks.target_reverse,trace.owner] at aEvent aHead aStrict
    rw [W.toLinks.reverse_reverse] at aHead
    exact Or.inr (Or.inr (Or.inl ⟨a,aLtJ,tag,t,tail,aEvent,aHead,aStrict⟩))
  · exact Or.inl ⟨d,dLtH,x,drop⟩


end DistributedAlgorithms.GHS.Protocol


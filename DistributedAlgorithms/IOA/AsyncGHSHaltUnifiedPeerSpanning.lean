import DistributedAlgorithms.IOA.AsyncGHSHaltPreBirthConnectTag

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- End-to-end aligned, unmarked halt spanning reduction combining
stale-report deferral, reverse-birth and fresh-receiver-lag drop
elimination, post-birth relay provenance, and pre-birth exact-rank
Connect-then-reinstallation ordering. -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_refined_history
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n} (trace : HaltReportTrace W r i h)
    (observed : h ≤ n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (aligned : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (unmarked : ∀ e, (CompletedJoinGraph W r n).Reachable i (W.source e) →
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) →
      (r.stateAt n (.inl (W.source e))).status e ≠ .branch) :
    (CompletedJoinGraph W r n).Preconnected ∨
    trace.localInstall.HasExceptionInHistory ∨
    trace.peerInstall.HasExceptionInHistory ∨
    (trace.sendAt < trace.localInstall.sentAt ∧ ∃ j, trace.delivery < j ∧
      j < trace.localInstall.installation ∧
      ∃ old : ParentInstallation W.toLinks r j trace.parent,
        old.mode = .searching ∧ old.installation < trace.localInstall.installation) ∨
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q birth, (q = W.reverse trace.parent ∨ q = trace.parent) ∧ birth < h ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage birth) ∨
    (∃ a < h, ∃ tag t tail,
      r.events.get? a = some (.internal i (),t) ∧
      (r.stateAt a (.inl i)).inbox = (trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident i) W.weight
        {r.stateAt a (.inl i) with inbox := tail}).level) ∨
    (∃ k < trace.peerInstall.sentAt,
      CoreRankOriginException W r (k+1) trace.peerInstall.core
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∨
    (∃ birth < h, ∃ k, birth < k ∧ k < trace.peerInstall.sentAt ∧ ∃ q u tail, q ≠ trace.parent ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      ∃ s d, s < d ∧ d < k ∧ ∃ v w labels,
        inboxOccurrences W.toLinks r i k =
          (d,q,.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode) :: labels ∧
        r.events.get? s = some (.send (W.reverse q)
          (.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode),v) ∧
        r.events.get? d = some (.receive (W.reverse q)
          (.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode),w) ∧
        WireOccurrenceMatch r (W.reverse q) s d ∧
        (((r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
            completedLevels W r s (W.target q) ∧
          (r.stateAt s (.inl (W.target q))).level <
            completedLevels W r s (W.target q)) ∨
          (s < birth ∧
            (CompletedJoinGraph W r birth).Reachable i (W.target q) ∧
            ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target q)))) ∨
    (∃ birth < h, ∃ c k, c < k ∧ k < birth ∧ ∃ v q u tail, q ≠ trace.parent ∧
      r.events.get? c = some (.send trace.parent
        (.connect (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level),v) ∧
      (r.stateAt c (.inl i)).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      (r.stateAt k (.inl i)).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      completedLevels W r c i =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      completedLevels W r k i =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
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
  have forestH : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    forest.anti (branch_graph_mono W run.2 observed)
  have earlierH : ∀ k < h, BoundaryCertificate W r k := fun k kh => certified k (kh.le.trans observed)
  have linkedH : InitiatesUseCompletedLinks W r h := fun k kh => (earlierH k kh).completedInitiate
  rcases trace.aligned_unmarked_halt_spans_or_has_exact_peer_history run networkConnected distinct
      onePort observed forest certified aligned unmarked with
    spans | peerHist | localExc | peerExc
  · exact Or.inl spans
  · rcases peerHist with stale | peerDrop | ⟨_,_,_,successor,j,jBefore,announcement,_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl stale)))
    · obtain ⟨d,_,dLtSend,desc⟩ := peerDrop
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨d,dLtSend.trans (trace.sendBeforeDelivery.trans trace.beforeHalt),W.target trace.parent,desc⟩))))
    · have jh : j < h := jBefore.trans
        (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
      rcases announcement.certified_rank_origin_or_prior_exception run distinct onePort jh forestH earlierH with
          ⟨q,birth,qDir,birthLeJ,annBirth,origin | ⟨fresh,lag⟩ | ⟨cert,stage,stageBefore,obs⟩⟩ |
          ⟨a,aLtJ,tag,t,tail,aEvent,aHead,aStrict⟩ |
          ⟨d,dLtH,x,drop⟩
      · rcases qDir with rfl | rfl
        · rw [W.toLinks.reverse_reverse] at origin
          have birthH : birth < h := birthLeJ.trans_lt jh
          rcases trace.fresh_birth_lagged_peer_source_side_history run distinct onePort
              origin annBirth successor forestH earlierH with
            drop | exc |
            ⟨k,birthLtK,kBeforeSend,q',u,tail,otherPort,kEvent,kHead,post⟩ |
            ⟨k,kBeforeBirth,q',u,tail,otherPort,kEvent,kHead,⟨c,cLtK,cLevel,v,cSent,_⟩,
              core,oldBirth,logical,coreEq,coreNe,s1,s2,s3,s4⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl drop))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl exc)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨birth,birthH,k,birthLtK,kBeforeSend,q',u,tail,otherPort,kEvent,kHead,post⟩))))))))
          · obtain ⟨cTagEq,cLevEq,cRankEq,kRankEq,dropCK | kLevEq⟩ :=
              trace.prebirth_connect_pins_exact_rank run origin annBirth successor
                cLtK kBeforeBirth birthH cSent earlierH
            · obtain ⟨d,_,dLtK,desc⟩ := dropCK
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨d,dLtK.trans (kBeforeBirth.trans birthH),i,desc⟩))))
            · rw [cTagEq] at cSent
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨birth,birthH,c,k,cLtK,kBeforeBirth,v,q',u,tail,otherPort,cSent,
                  cLevEq,kLevEq,cRankEq,kRankEq,kEvent,kHead,
                  core,oldBirth,logical,coreEq,coreNe,s1,s2,s3,s4⟩))))))))
        · rw [W.toLinks.reverse_reverse] at annBirth origin
          have lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
              (r.stateAt h (.inl i)).level := by
            omega
          obtain ⟨d,dLtH,desc⟩ := trace.reverse_birth_lagged_peer_forces_drop run origin annBirth lower linkedH
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,dLtH,W.target trace.parent,desc⟩))))
      · obtain ⟨_,_,_,_,_,_,z,_,zLtBirth,desc⟩ :=
          annBirth.fresh_receiver_lag_requires_prior_drop run distinct onePort
            (birthLeJ.trans_lt jh) lag fresh forestH earlierH
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z,zLtBirth.trans (birthLeJ.trans_lt jh),W.source q,desc⟩))))
      · have qDir' : q = W.reverse trace.parent ∨ q = trace.parent := by
          simpa [W.toLinks.reverse_reverse] using qDir
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨q,birth,qDir',birthLeJ.trans_lt jh,cert,stage,stageBefore,obs⟩)))))
      · rw [W.toLinks.target_reverse,trace.owner] at aEvent aHead aStrict
        rw [W.toLinks.reverse_reverse] at aHead
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a,aLtJ.trans jh,tag,t,tail,aEvent,aHead,aStrict⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,dLtH,x,drop⟩))))
  · exact Or.inr (Or.inl localExc)
  · exact Or.inr (Or.inr (Or.inl peerExc))


end DistributedAlgorithms.GHS.Protocol


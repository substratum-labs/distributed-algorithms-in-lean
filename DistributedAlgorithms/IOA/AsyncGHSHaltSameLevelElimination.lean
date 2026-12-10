import DistributedAlgorithms.IOA.AsyncGHSSameLevelSearchingDescent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Eliminates any aligned positive-level same-level `Initiate`
reinstallation (in either `.searching` or `.settled` mode) into pure
protocol exceptions (level drop, overlap obstruction, lower-tag Connect
handler, earlier `SettledAbsorption`, or off-core searching wave before
`bound`, or `CoreRankOriginException` at `m+1 ≤ bound`). -/
theorem aligned_same_level_reinstall_reduces_to_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {bound}
    (forest : (BranchGraph W (r.stateAt bound)).IsAcyclic)
    (earlier : ∀ m < bound, BoundaryCertificate W r m)
    {k i p hi f mode u tail}
    (kLtBound : k < bound)
    (pos : 0 < hi)
    (kEvent : r.events.get? k = some (.internal i (),u))
    (kHead : (r.stateAt k (.inl i)).inbox = (p,.initiate hi f mode) :: tail)
    (sameLev : (r.stateAt k (.inl i)).level = hi)
    (rankEq : completedLevels W r k i = hi) :
    (∃ d < bound, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q0 birth, birth < bound ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q0) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q0) cert.tag stage birth) ∨
    (∃ b < bound, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ m < bound, ∃ core', CoreRankOriginException W r (m+1) core' hi) ∨
    (∃ root absorbed, absorbed < bound ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed hi f)) ∨
    (∃ m < bound, ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage hi f last ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) := by
  cases mode with
  | searching =>
      exact aligned_same_level_searching_reinstall_reduces_to_exception
        run distinct onePort forest earlier kLtBound pos kEvent kHead sameLev rankEq
  | settled =>
      have hasCore : (r.stateAt k (.inl i)).core ≠ none := by
        intro noCore
        have zero := coreless_level_invariant.stateAt run k i noCore
        exact (Nat.not_lt_zero _ (zero ▸ sameLev ▸ pos))
      obtain ⟨oldCore,kCore'⟩ := Option.ne_none_iff_exists.mp hasCore
      have kCore : (r.stateAt k (.inl i)).core = some oldCore := kCore'.symm
      by_cases sameCore : oldCore = f
      · subst oldCore
        have linkedK : InitiatesUseCompletedLinks W r k :=
          fun a ak => (earlier a (ak.trans kLtBound)).completedInitiate
        obtain ⟨_,_,_,_,_,_,root,absorbed,absLtK,absWitness,_⟩ :=
          settled_reinstall_exact_input_has_prior_absorption run kEvent kHead kCore linkedK
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,absorbed,absLtK.trans kLtBound,absWitness⟩))))
      · have postK : r.stateAt (k+1) = u := by simp only [Path.stateAt,kEvent]
        have newLev : (r.stateAt (k+1) (.inl i)).level = hi := by
          rw [postK,service_head_effect run.2 kEvent kHead]
          exact dispatch_initiate_sets_level ..
        have newCore : (r.stateAt (k+1) (.inl i)).core = some f := by
          rw [postK,service_head_effect run.2 kEvent kHead]
          simp [dispatch,receiveInitiate]
        have unchanged := congrFun (completedLevels_at_unchanged_graph W
          (completed_graph_unchanged_at_initiate_installation kEvent kHead)) i
        have rankKSucc : completedLevels W r (k+1) i = hi := unchanged.trans rankEq
        have forestKSucc : (BranchGraph W (r.stateAt (k+1))).IsAcyclic :=
          forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt kLtBound))
        have earlierKSucc : ∀ m < k+1, BoundaryCertificate W r m :=
          fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt kLtBound))
        rcases different_stored_cores_at_one_completed_rank_require_prior_exception
            run distinct onePort (Nat.le_succ k) le_rfl kCore newCore sameLev newLev sameCore
            (SimpleGraph.Reachable.refl i) rankKSucc forestKSucc earlierKSucc with
          excOld | excNew
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtBound,oldCore,excOld⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtBound,f,excNew⟩)))

/-- Eliminates both same-level reinstallation residuals (`sameInst` on the
stale-Report path and `preBirth` on the lagged-peer path) from
`aligned_unmarked_halt_spans_or_has_stale_refined_history`, leaving only
spanning, parent-history exceptions, pure protocol exceptions before `h`,
the off-core stale peer rise (`m < trace.localInstall.sentAt`), or the
post-birth lagged relay (`birth < k < trace.peerInstall.sentAt`). -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_no_same_level_reinstall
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
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q0 birth, birth < h ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q0) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q0) cert.tag stage birth) ∨
    (∃ b < h, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ m < h, ∃ core' lvl,
      (lvl = (r.stateAt h (.inl i)).level ∨
        lvl = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∧
      CoreRankOriginException W r (m+1) core' lvl) ∨
    (∃ root absorbed, absorbed < h ∧ ∃ lvl f,
      (lvl = (r.stateAt h (.inl i)).level ∨
        lvl = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed lvl f)) ∨
    (∃ m < h, ∃ lvl f root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      (lvl = (r.stateAt h (.inl i)).level ∨
        lvl = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ((Nonempty (SettledAbsorption W.toLinks r root stage lvl f)) ∨
        (∃ last, stage < last ∧ last < m ∧
          SearchingWaveRoot W r root stage lvl f last)) ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) ∨
    (∃ m, trace.sendAt < m ∧ m < trace.localInstall.sentAt ∧
      ∃ q f mode u tail core birth,
        q ≠ W.reverse trace.parent ∧
        r.events.get? m = some (.internal (W.target trace.parent) (),u) ∧
        (r.stateAt m (.inl (W.target trace.parent))).inbox =
          (q,.initiate (r.stateAt h (.inl i)).level f mode) :: tail ∧
        LogicalParticipationCore W r m (W.target trace.parent) core birth ∧
        s(i,W.target trace.parent) ≠ s(W.source core,W.target core) ∧
        (u (.inl (W.target trace.parent))).parent = some q ∧
        (logicalCoreChild (CompletedJoinGraph W r m) (W.source core) (W.target core)
            (W.target q) (W.target trace.parent) ∨
          s(W.target q,W.target trace.parent) = s(W.source core,W.target core))) ∨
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
            ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target q)))) := by
  have forestH : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    forest.anti (branch_graph_mono W run.2 observed)
  have earlierH : ∀ k < h, BoundaryCertificate W r k := fun k kh => certified k (kh.le.trans observed)
  have frozen := trace.installed_level_preserved_after_halt run observed
  have haltAligned : (r.stateAt h (.inl i)).level = completedLevels W r h i := by
    apply le_antisymm ((certified h observed).upper i)
    rw [← frozen,aligned]
    exact completedLevels_mono W observed i
  rcases trace.aligned_unmarked_halt_spans_or_has_stale_refined_history
      run networkConnected distinct onePort observed forest certified aligned unmarked with
    spans | localExc | peerExc | drop | ⟨q,birth,_,bLtH,cert,stage,stageLt,obs⟩ |
    ⟨a,aLtH,tag,t,tail,aEv,aHead,aStrict⟩ | ⟨b,bLtH,tag,t,tail,bEv,bHead,bStrict⟩ |
    ⟨m,mLtSent,f,exc⟩ | ⟨m,mLtSent,f,mode,root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,wave,rankOrObs⟩ |
    ⟨_,sameInst,_⟩ | offCore | ⟨k,kLtPeer,exc⟩ | postBirth |
    ⟨birth,birthLtH,c,k,_,kLtBirth,_,q,u,tail,_,_,_,kLev,_,kRank,kEv,kHead,core,oldBirth,logical,_⟩
  · exact Or.inl spans
  · exact Or.inr (Or.inl localExc)
  · exact Or.inr (Or.inr (Or.inl peerExc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q,birth,bLtH,cert,stage,stageLt,obs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a,aLtH,trace.parent,tag,t,tail,by rwa [trace.owner],by rwa [trace.owner],by rwa [trace.owner]⟩)))))
  · rw [← W.source_reverse trace.parent] at bEv bHead bStrict
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨b,bLtH,W.reverse trace.parent,tag,t,tail,bEv,bHead,bStrict⟩)))))
  · have mLtH : m < h := mLtSent.trans
      (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLtH,f,_,Or.inl rfl,exc⟩))))))
  · have mLtH : m < h := mLtSent.trans
      (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
    rcases wave with ⟨_,abs⟩ | ⟨_,last,sLtL,lLtM,swr⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m,mLtH,_,f,root,stage,r0,r0LtS,sLtM,wNe,Or.inl rfl,jca,notAdj,Or.inl abs,rankOrObs⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m,mLtH,_,f,root,stage,r0,r0LtS,sLtM,wNe,Or.inl rfl,jca,notAdj,
          Or.inr ⟨last,sLtL,lLtM,swr⟩,rankOrObs⟩))))))))
  · let k := trace.localInstall.installation
    have kLtH : k < h := trace.localInstall.installedBeforeObservation
    have posHi : 0 < (r.stateAt h (.inl i)).level := by
      have sentLocal := trace.localInstall.sent
      rw [trace.owner] at sentLocal
      obtain ⟨_,_,pSeed,_,tagSeed,tailSeed,uSeed,_,_,_,_,succSeed⟩ :=
        sent_initiate_has_seed run sentLocal
      omega
    obtain ⟨u,_,_,_,_,kEv,_⟩ := trace.localInstall.actual
    rw [trace.owner] at kEv
    have kHead : (r.stateAt k (.inl i)).inbox =
        (trace.parent,.initiate (r.stateAt h (.inl i)).level trace.localInstall.core
          trace.localInstall.mode) :: trace.localInstall.deliveryLabels.map Prod.snd := by
      have ih := trace.localInstall.installedHead
      rw [trace.owner] at ih
      rw [← inbox_occurrences_erase W.toLinks run i k,ih]
      rfl
    have rankK : completedLevels W r k i = (r.stateAt h (.inl i)).level := by
      have u1 := (earlierH k kLtH).upper i
      have u2 := completedLevels_mono W (r := r) kLtH.le i
      dsimp only [k] at u1 u2 ⊢
      omega
    rcases aligned_same_level_reinstall_reduces_to_exception
        run distinct onePort forestH earlierH kLtH posHi kEv kHead sameInst rankK with
      drop | obs | abs | ⟨m,mLt,c',exc⟩ | ⟨root,ab,abLt,abs⟩ | ⟨m,mLt,root,st,r0,h1,h2,h3,h4,h5,last,h6,h7,swr,h8⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl obs))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl abs)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLt,c',_,Or.inl rfl,exc⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,ab,abLt,_,_,Or.inl rfl,abs⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m,mLt,_,_,root,st,r0,h1,h2,h3,Or.inl rfl,h4,h5,Or.inr ⟨last,h6,h7,swr⟩,h8⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offCore)))))))))
  · have kLtH : k < h := kLtPeer.trans
      (trace.peerInstall.sendBeforeInstallation.trans
        (trace.peerInstall.installedBeforeObservation.trans
          (trace.sendBeforeDelivery.trans trace.beforeHalt)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,kLtH,_,_,Or.inr rfl,exc⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr postBirth)))))))))
  · have kLtH : k < h := kLtBirth.trans birthLtH
    have posLo : 0 < (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level := by
      have succ := logical.origin.successor
      omega
    rcases aligned_same_level_reinstall_reduces_to_exception
        run distinct onePort forestH earlierH kLtH posLo kEv kHead kLev kRank with
      drop | obs | abs | ⟨m,mLt,c',exc⟩ | ⟨root,ab,abLt,abs⟩ | ⟨m,mLt,root,st,r0,h1,h2,h3,h4,h5,last,h6,h7,swr,h8⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl obs))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl abs)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLt,c',_,Or.inr rfl,exc⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root,ab,abLt,_,_,Or.inr rfl,abs⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m,mLt,_,_,root,st,r0,h1,h2,h3,Or.inr rfl,h4,h5,Or.inr ⟨last,h6,h7,swr⟩,h8⟩))))))))


end DistributedAlgorithms.GHS.Protocol


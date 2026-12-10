import DistributedAlgorithms.IOA.AsyncGHSPrematureInitiateReduction
import DistributedAlgorithms.IOA.AsyncGHSHaltSameLevelElimination
import DistributedAlgorithms.IOA.AsyncGHSCoreExceptionObstruction

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Normalizes `CoreRankOriginException` and `CertifiedOverlapConnect`
obstructions in `first_premature_initiate_reduces_to_protocol_exception`
onto the exact physical exception vocabulary of
`certified_prefix_rank_upper_failure_has_physical_history` (level drop,
prior `Connect` send with `JoinLevelObstruction`, lower-tag `Connect`
handler, earlier `SettledAbsorption`, or off-core searching wave). -/
theorem first_premature_initiate_reduces_to_physical_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n e l f mode t}
    (sent : r.events.get? n = some (.send e (.initiate l f mode),t))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ m < n, BoundaryCertificate W r m)
    (upperN : (r.stateAt n (.inl (W.source e))).level ≤ completedLevels W r n (W.source e))
    (supported : ∀ b < n, ∀ p tag s, r.events.get? b = some (.send p (.connect tag),s) →
      ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p) ∧
        tag = completedLevels W r b (W.source p))
    (previous : ∀ j < n, ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p) :
    (∃ d < n, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ p h a stage tag s, stage < a ∧ a < h ∧ h < n ∧
      r.events.get? a = some (.send p (.connect tag),s) ∧
      JoinLevelObstruction W.toLinks r p tag stage h) ∨
    (∃ b < n, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ root absorbed, absorbed < n ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
    (∃ m < n, ∃ root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage l f last ∧
      completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root)) := by
  rcases first_premature_initiate_reduces_to_protocol_exception
      run distinct onePort sent uncompleted forest earlier upperN supported previous with
    drop | ⟨q0,birth,birthLtN,cert,stage,stageLt,obs⟩ | abs |
    ⟨m,mLtN,core',exc⟩ | settled |
    ⟨m,mLtN,root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,last,sLtL,lLtM,swr,rankRise | ⟨cert,j,jLt,obs⟩⟩
  · exact Or.inl drop
  · exact Or.inr (Or.inl ⟨W.reverse q0,birth,cert.sendAt,stage,cert.tag,cert.sendState,
      stageLt,cert.beforeDelivery.trans cert.beforeService,birthLtN,cert.sent,obs⟩)
  · exact Or.inr (Or.inr (Or.inl abs))
  · have mSuccLeN : m + 1 ≤ n := Nat.succ_le_of_lt mLtN
    rcases exc.prior_drop_or_connect_obstruction run distinct onePort
        (forest.anti (branch_graph_mono W run.2 mSuccLeN))
        (fun k km => earlier k (km.trans_le mSuccLeN)) with
      ⟨z,zLt,x,desc⟩ | ⟨p,h,a,stage,tag,s,sa,ah,hLt,_,cSent,obs⟩
    · exact Or.inl ⟨z,zLt.trans_le mSuccLeN,x,desc⟩
    · exact Or.inr (Or.inl ⟨p,h,a,stage,tag,s,sa,ah,hLt.trans_le mSuccLeN,cSent,obs⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl settled)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨m,mLtN,root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,last,sLtL,lLtM,swr,rankRise⟩)))
  · exact Or.inr (Or.inl ⟨root,r0,cert.sendAt,j,cert.tag,cert.sendState,
      jLt,cert.beforeDelivery.trans cert.beforeService,(r0LtS.trans sLtM).trans mLtN,cert.sent,obs⟩)


/-- Normalizes `CoreRankOriginException` and `CertifiedOverlapConnect`
obstructions in `aligned_unmarked_halt_spans_or_has_no_same_level_reinstall`
onto the same physical exception vocabulary (level drop, prior `Connect`
send with `JoinLevelObstruction`, lower-tag `Connect` handler, earlier
`SettledAbsorption`, or off-core searching wave with completed-rank rise),
while retaining parent-history exceptions, the off-core stale peer rise,
and the post-birth lagged relay. -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_physical_exception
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
    (∃ p b a stage tag s, stage < a ∧ a < b ∧ b < h ∧
      r.events.get? a = some (.send p (.connect tag),s) ∧
      JoinLevelObstruction W.toLinks r p tag stage b) ∨
    (∃ b < h, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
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
      completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root)) ∨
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
  rcases trace.aligned_unmarked_halt_spans_or_has_no_same_level_reinstall
      run networkConnected distinct onePort observed forest certified aligned unmarked with
    spans | localExc | peerExc | drop | ⟨q0,birth,birthLtH,cert,stage,stageLt,obs⟩ |
    abs | ⟨m,mLtH,core',lvl,_,exc⟩ | settled |
    ⟨m,mLtH,lvl,f,root,stage,r0,r0LtS,sLtM,wNe,lvlPin,jca,notAdj,wave,rankRise | ⟨cert,j,jLt,obs⟩⟩ |
    offCore | postBirth
  · exact Or.inl spans
  · exact Or.inr (Or.inl localExc)
  · exact Or.inr (Or.inr (Or.inl peerExc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨W.reverse q0,birth,cert.sendAt,stage,cert.tag,cert.sendState,
        stageLt,cert.beforeDelivery.trans cert.beforeService,birthLtH,cert.sent,obs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl abs)))))
  · have mSuccLeH : m + 1 ≤ h := Nat.succ_le_of_lt mLtH
    rcases exc.prior_drop_or_connect_obstruction run distinct onePort
        (forestH.anti (branch_graph_mono W run.2 mSuccLeH))
        (fun k km => earlierH k (km.trans_le mSuccLeH)) with
      ⟨z,zLt,x,desc⟩ | ⟨p,b,a,stage,tag,s,sa,ab,bLt,_,cSent,obs⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z,zLt.trans_le mSuccLeH,x,desc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨p,b,a,stage,tag,s,sa,ab,bLt.trans_le mSuccLeH,cSent,obs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl settled))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨m,mLtH,lvl,f,root,stage,r0,r0LtS,sLtM,wNe,lvlPin,jca,notAdj,wave,rankRise⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨root,r0,cert.sendAt,j,cert.tag,cert.sendState,
        jLt,cert.beforeDelivery.trans cert.beforeService,(r0LtS.trans sLtM).trans mLtH,cert.sent,obs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offCore))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr postBirth))))))))


end DistributedAlgorithms.GHS.Protocol


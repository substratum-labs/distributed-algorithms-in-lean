import DistributedAlgorithms.IOA.AsyncGHSJoinObstructionReduction
import DistributedAlgorithms.IOA.AsyncGHSHaltOffCoreJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Further normalizes `aligned_unmarked_halt_spans_or_has_physical_exception`
by (1) discharging `JoinLevelObstruction` via
`JoinLevelObstruction.drop_or_settled_absorption` (into an earlier level drop
or a component-attached `SettledAbsorption` at its own `(tag, core)`), and
(2) applying `HaltReportTrace.stale_off_core_has_settled_lag_or_fresh_join`
to the off-core stale peer-rise residual (folding its `SettledAbsorption`
arm into the halt/peer-send level-pinned `SettledAbsorption` disjunct and
replacing `offCore` with the searching child, `i`'s own `.report none` send,
and attached pre-`sendAt` lag or fresh `JoinCompletedAt` bridge witness). -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_reduced_history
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
    (∃ b < h, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ root absorbed, absorbed < h ∧ ∃ lvl f,
      (lvl = (r.stateAt h (.inl i)).level ∨
        lvl = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed lvl f)) ∨
    (∃ p k root absorbed tag core, absorbed < k ∧ k < h ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed tag core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) (W.source p)) ∨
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
      ∃ core birth,
        LogicalParticipationCore W r m (W.target trace.parent) core birth ∧
        s(i,W.target trace.parent) ≠ s(W.source core,W.target core) ∧
        trace.localInstall.mode = .searching ∧
        logicalCoreChild (CompletedJoinGraph W r h) (W.source core) (W.target core)
          (W.target trace.parent) i ∧
        (∃ b < h, trace.localInstall.installation < b ∧ ∃ t,
          r.events.get? b = some (.send trace.parent (.report none),t)) ∧
        ((birth < trace.sendAt ∧
            (CompletedJoinGraph W r trace.sendAt).Reachable (W.target trace.parent) (W.source core) ∧
            completedLevels W r trace.sendAt (W.target trace.parent) = (r.stateAt h (.inl i)).level) ∨
          (∃ j, trace.sendAt ≤ j ∧ j < m ∧ ∃ e,
            JoinCompletedAt W.toLinks r e j ∧
            ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
            (CompletedJoinGraph W r m).Reachable (W.target trace.parent) (W.source e) ∧
            ((e = core ∧ j = birth) ∨
              (¬ (CompletedJoinGraph W r j).Reachable (W.target trace.parent) (W.source core) ∧
                (CompletedJoinGraph W r (j+1)).Reachable (W.target trace.parent) (W.source core)))))) ∨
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
  rcases trace.aligned_unmarked_halt_spans_or_has_physical_exception
      run networkConnected distinct onePort observed forest certified aligned unmarked with
    spans | localExc | peerExc | drop | ⟨p,b,a,stage,tag,s,sa,ab,bh,_,obs⟩ |
    lowConnect | settledPinned | offCoreWave |
    ⟨m,sendLtM,mLtLocal,q,f,mode,u,tail,core,birth,qNe,mEv,mHead,logical,offCore,_,canonical⟩ |
    postBirth
  · exact Or.inl spans
  · exact Or.inr (Or.inl localExc)
  · exact Or.inr (Or.inr (Or.inl peerExc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
  · rcases obs.drop_or_settled_absorption run (sa.trans ab) bh earlierH with
      ⟨z,zb,x,dec⟩ | ⟨k,kLt,root,absorbed,tag',core',absLt,abs,reach⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z,zb.trans bh,x,dec⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨p,k,root,absorbed,tag',core',absLt,(kLt.trans (sa.trans ab)).trans bh,abs,reach⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl lowConnect))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl settledPinned)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offCoreWave)))))))
  · rcases trace.stale_off_core_has_settled_lag_or_fresh_join
        run onePort sendLtM mLtLocal qNe mEv mHead logical offCore canonical
        haltAligned forestH earlierH with
      ⟨root,absorbed,absLt,abs⟩ | ⟨hMode,childH,ownReport,lagOrJoin⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨root,absorbed,absLt,(r.stateAt h (.inl i)).level,trace.localInstall.core,
          Or.inl rfl,abs⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m,sendLtM,mLtLocal,core,birth,logical,offCore,hMode,childH,ownReport,lagOrJoin⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr postBirth))))))))


end DistributedAlgorithms.GHS.Protocol


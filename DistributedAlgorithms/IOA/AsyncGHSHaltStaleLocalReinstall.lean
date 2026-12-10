import DistributedAlgorithms.IOA.AsyncGHSHaltStaleBirthReinstall

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem level_descent_between {i : Node} {a b : Nat} (ordered : a ≤ b)
    (drop : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level) :
    ∃ d, a ≤ d ∧ d < b ∧
      (r.stateAt (d+1) (.inl i)).level < (r.stateAt d (.inl i)).level := by
  induction b with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero ordered
      subst this
      exact (lt_irrefl _ drop).elim
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le ordered with rfl | lt
      · exact (lt_irrefl _ drop).elim
      · have le : a ≤ b := Nat.lt_succ_iff.mp lt
        by_cases step : (r.stateAt (b+1) (.inl i)).level < (r.stateAt b (.inl i)).level
        · exact ⟨b,le,Nat.lt_succ_self b,step⟩
        · have lower : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level :=
            lt_of_le_of_lt (Nat.le_of_not_lt step) drop
          obtain ⟨d,ad,db,desc⟩ := ih le lower
          exact ⟨d,ad,db.trans (Nat.lt_succ_self b),desc⟩

/-- Unifies both branches of `stale_peer_rise_from_local_has_earlier_send_or_announcement`:
when the peer's threshold-crossing `Initiate` at `m < trace.localInstall.sentAt`
arrives from `i` on `W.reverse trace.parent`, either the execution already
exhibits a level drop before `h`, a core-overlap `JoinLevelObstruction` before `m`,
or an earlier strict absorption at `peer` before `m`, or `trace.localInstall.installation`
is an exact same-level reinstallation at `hi` retaining its earlier witness
(either a physical `Initiate` send at `s < trace.localInstall.sentAt` while `i`
already held `hi`, or an earlier birth installation `j0 < trace.localInstall.installation`
setting `i`'s level to `hi` at `j0 + 1`). -/
theorem HaltReportTrace.stale_peer_rise_from_local_reduces_to_reinstall_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h m f mode u tail} (trace : HaltReportTrace W r i h)
    (mLtLocal : m < trace.localInstall.sentAt)
    (mEvent : r.events.get? m = some (.internal (W.target trace.parent) (),u))
    (mHead : (r.stateAt m (.inl (W.target trace.parent))).inbox =
      (W.reverse trace.parent,.initiate (r.stateAt h (.inl i)).level f mode) :: tail)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q birth, (q = trace.parent ∨ q = W.reverse trace.parent) ∧ birth < m ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage birth) ∨
    (∃ b < m, ∃ tag t tail',
      r.events.get? b = some (.internal (W.target trace.parent) (),t) ∧
      (r.stateAt b (.inl (W.target trace.parent))).inbox =
        (W.reverse trace.parent,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.target trace.parent)) W.weight
        {r.stateAt b (.inl (W.target trace.parent)) with inbox := tail'}).level) ∨
    ((r.stateAt trace.localInstall.installation (.inl i)).level =
        (r.stateAt h (.inl i)).level ∧
      ((∃ s < trace.localInstall.sentAt, ∃ v,
          r.events.get? s = some (.send trace.parent
            (.initiate (r.stateAt h (.inl i)).level f mode),v) ∧
          (r.stateAt s (.inl i)).level = (r.stateAt h (.inl i)).level) ∨
        (∃ j0 < trace.localInstall.installation,
          (r.stateAt (j0+1) (.inl i)).level = (r.stateAt h (.inl i)).level))) := by
  let hi := (r.stateAt h (.inl i)).level
  obtain ⟨s,d,sd,dm,sLtLocal,v,_,sentS,_,_,sAtHi | ⟨a,aLtS,ann,_⟩⟩ :=
    trace.stale_peer_rise_from_local_has_earlier_send_or_announcement run mLtLocal mHead aligned earlier
  · have instLtH : trace.localInstall.installation < h :=
      trace.localInstall.installedBeforeObservation
    have upperInst : (r.stateAt trace.localInstall.installation (.inl i)).level ≤ hi := by
      have u1 := (earlier trace.localInstall.installation instLtH).upper i
      have u2 := completedLevels_mono W (r := r) instLtH.le i
      omega
    by_cases dropped : (r.stateAt trace.localInstall.installation (.inl i)).level < hi
    · have sLtInst : s < trace.localInstall.installation :=
        sLtLocal.trans trace.localInstall.sendBeforeInstallation
      have dropS : (r.stateAt trace.localInstall.installation (.inl i)).level <
          (r.stateAt s (.inl i)).level := by
        rw [sAtHi]
        exact dropped
      obtain ⟨d',_,d'LtInst,desc⟩ := level_descent_between sLtInst.le dropS
      exact Or.inl ⟨d',d'LtInst.trans instLtH,i,desc⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,Or.inl ⟨s,sLtLocal,v,sentS,sAtHi⟩⟩))
  · have aLtM : a < m := aLtS.trans (sd.trans dm)
    rcases trace.stale_core_announcement_classified run distinct onePort aLtM mLtLocal mEvent
        lower ann forest earlier with
      drop | ⟨q,birth,qDir,birthLeA,cert,stage,stageLt,obs⟩ |
      ⟨b,bLtA,tag,t,tail',bEvent,bHead,bStrict⟩ |
      ⟨_,_,s0,_,_,s0LtLocal,_,_,t0,sent0⟩
    · exact Or.inl drop
    · exact Or.inr (Or.inl ⟨q,birth,qDir,birthLeA.trans_lt aLtM,cert,stage,stageLt,obs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b,bLtA.trans aLtM,tag,t,tail',bEvent,bHead,bStrict⟩))
    · obtain ⟨j0,j0LtInst,hiAfter,dropI | sameInst⟩ :=
        trace.earlier_birth_send_forces_drop_or_same_level_local_reinstall run s0LtLocal sent0 aligned earlier
      · obtain ⟨d',d'LtH,desc⟩ := dropI
        exact Or.inl ⟨d',d'LtH,i,desc⟩
      · exact Or.inr (Or.inr (Or.inr ⟨sameInst,Or.inr ⟨j0,j0LtInst,hiAfter⟩⟩))

/-- End-to-end stale lagged peer Report reduction combining
`stale_report_reduces_to_peer_rise_or_exception`,
`stale_peer_rise_install_classified`,
`stale_peer_rise_on_core_forces_parent_port_or_exception`, and
`stale_peer_rise_from_local_reduces_to_reinstall_or_exception`.
Every stale lagged peer Report either exposes a protocol exception
(level drop, core-overlap obstruction, strict absorption,
`CoreRankOriginException`, or off-core reciprocal wave), forces an exact
same-level local reinstallation at `trace.localInstall.installation` with
an earlier physical `hi` witness, or places the peer's threshold-crossing
`Initiate` at `m < trace.localInstall.sentAt` on a canonical off-core
parent port `q ≠ W.reverse trace.parent` of an active logical core distinct
from `s(i, peer)`. -/
theorem HaltReportTrace.stale_report_reduces_to_reinstall_off_core_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (older : trace.sendAt < trace.localInstall.sentAt)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q birth, (q = trace.parent ∨ q = W.reverse trace.parent) ∧ birth < h ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage birth) ∨
    (∃ a < h, ∃ tag t tail,
      r.events.get? a = some (.internal i (),t) ∧
      (r.stateAt a (.inl i)).inbox = (trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident i) W.weight
        {r.stateAt a (.inl i) with inbox := tail}).level) ∨
    (∃ b < h, ∃ tag t tail,
      r.events.get? b = some (.internal (W.target trace.parent) (),t) ∧
      (r.stateAt b (.inl (W.target trace.parent))).inbox =
        (W.reverse trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident (W.target trace.parent)) W.weight
        {r.stateAt b (.inl (W.target trace.parent)) with inbox := tail}).level) ∨
    (∃ m < trace.localInstall.sentAt, ∃ f,
      CoreRankOriginException W r (m+1) f (r.stateAt h (.inl i)).level) ∨
    (∃ m < trace.localInstall.sentAt, ∃ f, ∃ mode : Mode, ∃ root stage r0,
      r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ((mode = .settled ∧
          Nonempty (SettledAbsorption W.toLinks r root stage
            (r.stateAt h (.inl i)).level f)) ∨
        (mode = .searching ∧
          ∃ last, stage < last ∧ last < m ∧
            SearchingWaveRoot W r root stage (r.stateAt h (.inl i)).level f last)) ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) ∨
    ((r.stateAt trace.localInstall.installation (.inl i)).level =
        (r.stateAt h (.inl i)).level ∧
      ((∃ s < trace.localInstall.sentAt, ∃ f, ∃ mode : Mode, ∃ v,
          r.events.get? s = some (.send trace.parent
            (.initiate (r.stateAt h (.inl i)).level f mode),v) ∧
          (r.stateAt s (.inl i)).level = (r.stateAt h (.inl i)).level) ∨
        (∃ j0 < trace.localInstall.installation,
          (r.stateAt (j0+1) (.inl i)).level = (r.stateAt h (.inl i)).level))) ∨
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
          s(W.target q,W.target trace.parent) = s(W.source core,W.target core))) := by
  rcases trace.stale_report_reduces_to_peer_rise_or_exception run distinct onePort
      older lower forest earlier with
    reached | drop | ⟨a,ah,cert,stage,stageLt,obs⟩ | absI
  · obtain ⟨m,sendLtM,mLtLocal,q,f,mode,u,tail,core,birth,mEvent,mHead,logical,parentEq,classified⟩ :=
      trace.stale_peer_rise_install_classified run distinct onePort
        older lower reached aligned forest earlier
    have mLtH : m < h := mLtLocal.trans
      (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
    by_cases fromLocal : q = W.reverse trace.parent
    · subst q
      rcases trace.stale_peer_rise_from_local_reduces_to_reinstall_or_exception run distinct onePort
          mLtLocal mEvent mHead lower aligned forest earlier with
        drop | ⟨q',b',qDir,bLtM,cert,stage,stageLt,obs⟩ | ⟨b,bLtM,tag,t,tail',bEvent,bHead,bStrict⟩ | ⟨sameInst,witness⟩
      · exact Or.inl drop
      · exact Or.inr (Or.inl ⟨q',b',qDir,bLtM.trans mLtH,cert,stage,stageLt,obs⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,bLtM.trans mLtH,tag,t,tail',bEvent,bHead,bStrict⟩)))
      · rcases witness with ⟨s,sLtLocal,v,sentS,sAtHi⟩ | ⟨j0,j0LtInst,hiAfter⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨sameInst,Or.inl ⟨s,sLtLocal,f,mode,v,sentS,sAtHi⟩⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨sameInst,Or.inr ⟨j0,j0LtInst,hiAfter⟩⟩))))))
    · by_cases onCore : s(i,W.target trace.parent) = s(W.source core,W.target core)
      · rcases trace.stale_peer_rise_on_core_forces_parent_port_or_exception run onePort
            mLtH mHead logical onCore forest classified with
          portEq | exc | ⟨root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,wave,rankOrObs⟩
        · exact (fromLocal portEq).elim
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLtLocal,f,exc⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨m,mLtLocal,f,mode,root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,wave,rankOrObs⟩)))))
      · rcases classified with child | corePeer | exc | ⟨root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,wave,rankOrObs⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨m,sendLtM,mLtLocal,q,f,mode,u,tail,core,birth,fromLocal,mEvent,mHead,logical,
              onCore,parentEq,Or.inl child⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨m,sendLtM,mLtLocal,q,f,mode,u,tail,core,birth,fromLocal,mEvent,mHead,logical,
              onCore,parentEq,Or.inr corePeer⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m,mLtLocal,f,exc⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨m,mLtLocal,f,mode,root,stage,r0,r0LtS,sLtM,wNe,jca,notAdj,wave,rankOrObs⟩)))))
  · exact Or.inl drop
  · exact Or.inr (Or.inl ⟨trace.parent,a,Or.inl rfl,ah,cert,stage,stageLt,obs⟩)
  · exact Or.inr (Or.inr (Or.inl absI))


end DistributedAlgorithms.GHS.Protocol


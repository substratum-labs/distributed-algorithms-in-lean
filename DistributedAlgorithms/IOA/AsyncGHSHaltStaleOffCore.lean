import DistributedAlgorithms.IOA.AsyncGHSExceptionNormalization

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `canonical`, `aligned`, Branch acyclicity at `h`, and certified
prefix `earlier`, in the off-core stale peer-rise residual
(`trace.sendAt < m < trace.localInstall.sentAt`, `q ≠ W.reverse trace.parent`,
`s(i, peer) ≠ s(core)`), either `trace.localInstall.mode = .settled`
(exposing an earlier `SettledAbsorption` before `h`), or
`trace.localInstall.mode = .searching`, in which case:
1. `i` is a `logicalCoreChild` of `peer` with respect to `core` at `h`,
2. `i` sent its own `.report none` on `trace.parent` at some `b` with
   `trace.localInstall.installation < b < h`, and
3. either `birth < trace.sendAt`, `(CompletedJoinGraph W r trace.sendAt).Reachable peer (W.source core)`,
   and `completedLevels W r trace.sendAt peer = hi`, or
   `trace.sendAt ≤ birth < m` with `core` uncompleted at `trace.sendAt`, or
   `birth < trace.sendAt` with `¬ (CompletedJoinGraph W r trace.sendAt).Reachable peer (W.source core)`. -/
theorem HaltReportTrace.stale_off_core_forces_local_searching_and_child
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h m q f mode u tail core birth} (trace : HaltReportTrace W r i h)
    (sendLtM : trace.sendAt < m)
    (mLtLocal : m < trace.localInstall.sentAt)
    (qNe : q ≠ W.reverse trace.parent)
    (mEvent : r.events.get? m = some (.internal (W.target trace.parent) (),u))
    (mHead : (r.stateAt m (.inl (W.target trace.parent))).inbox =
      (q,.initiate (r.stateAt h (.inl i)).level f mode) :: tail)
    (logical : LogicalParticipationCore W r m (W.target trace.parent) core birth)
    (offCore : s(i,W.target trace.parent) ≠ s(W.source core,W.target core))
    (canonical : logicalCoreChild (CompletedJoinGraph W r m) (W.source core) (W.target core)
        (W.target q) (W.target trace.parent) ∨
      s(W.target q,W.target trace.parent) = s(W.source core,W.target core))
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ root absorbed, absorbed < h ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed
        (r.stateAt h (.inl i)).level trace.localInstall.core)) ∨
    (trace.localInstall.mode = .searching ∧
      logicalCoreChild (CompletedJoinGraph W r h) (W.source core) (W.target core)
        (W.target trace.parent) i ∧
      (∃ b < h, trace.localInstall.installation < b ∧ ∃ t,
        r.events.get? b = some (.send trace.parent (.report none),t)) ∧
      ((birth < trace.sendAt ∧
          (CompletedJoinGraph W r trace.sendAt).Reachable (W.target trace.parent) (W.source core) ∧
          completedLevels W r trace.sendAt (W.target trace.parent) = (r.stateAt h (.inl i)).level) ∨
        (trace.sendAt ≤ birth ∧ birth < m ∧
          ¬ (CompletedJoinGraph W r trace.sendAt).Adj (W.source core) (W.target core)) ∨
        (birth < trace.sendAt ∧
          ¬ (CompletedJoinGraph W r trace.sendAt).Reachable (W.target trace.parent) (W.source core)))) := by
  let peer := W.target trace.parent
  let hi := (r.stateAt h (.inl i)).level
  have linkedH : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  have mLtH : m < h := mLtLocal.trans
    (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
  cases hMode : trace.localInstall.mode with
  | settled =>
      have sentLocal := trace.localInstall.sent
      rw [trace.owner,hMode] at sentLocal
      have chain := sent_settled_initiate_has_chain run trace.localInstall.sentAt sentLocal rfl
      have sentLtH : trace.localInstall.sentAt < h :=
        trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation
      obtain ⟨root,absorbed,absLtH,absWitness,_⟩ :=
        chain.completed_absorption_origin run sentLtH linkedH
      exact Or.inl ⟨root,absorbed,absLtH,absWitness⟩
  | searching =>
      have compForestH : (CompletedJoinGraph W r h).IsAcyclic :=
        forest.anti (completed_join_graph_le_branch W run h)
      have edgeH : (CompletedJoinGraph W r h).Adj peer i := by
        have adj := completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le
          (trace.localInstall.completed_parent_link linkedH)
        rw [trace.owner] at adj
        exact adj.symm
      have mSuccLtH : m + 1 < h :=
        (Nat.succ_le_of_lt mLtLocal).trans_lt
          (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
      have rankM : completedLevels W r m peer = hi := by
        have postM : (r.stateAt (m+1) (.inl peer)).level = hi := by
          have nxt : r.stateAt (m+1) = u := by simp only [Path.stateAt,mEvent]
          rw [nxt,service_head_effect run.2 mEvent mHead]
          exact dispatch_initiate_sets_level ..
        have u1 := (earlier (m+1) mSuccLtH).upper peer
        have unchanged := congrFun (completedLevels_at_unchanged_graph W
          (completed_graph_unchanged_at_initiate_installation mEvent mHead)) peer
        have u2 := completedLevels_mono W (r := r) mLtH.le peer
        have eqPeer : completedLevels W r h peer = hi := by
          rw [completedLevels_eq_of_reachable W edgeH.reachable]
          exact aligned.symm
        change completedLevels W r (m + 1) peer = completedLevels W r m peer at unchanged
        omega
      have rankHPeer : completedLevels W r h peer = completedLevels W r m peer := by
        rw [rankM,completedLevels_eq_of_reachable W edgeH.reachable]
        exact aligned.symm
      have logH := logical.persist_of_rank_eq mLtH.le rankHPeer
      have cutAdj : ((CompletedJoinGraph W r h).deleteEdges {s(W.source core,W.target core)}).Adj peer i := by
        refine ⟨edgeH,?_⟩
        intro mem
        exact offCore (Sym2.eq_swap.trans mem.1)
      have cutForest : ((CompletedJoinGraph W r h).deleteEdges {s(W.source core,W.target core)}).IsAcyclic :=
        compForestH.anti (deleteEdges_le _)
      have iNeQ : i ≠ W.target q := by
        intro eqI
        have srcQ : W.source q = peer :=
          (inbox_packet_has_receive run m (mHead ▸ List.mem_cons_self ..)).1
        exact qNe (onePort (srcQ.trans (W.source_reverse trace.parent).symm)
          (eqI.symm.trans ((W.target_reverse trace.parent).trans trace.owner).symm))
      have childH : logicalCoreChild (CompletedJoinGraph W r h) (W.source core) (W.target core) peer i := by
        rcases canonical with childM | corePeer
        · have childAtH := childM.mono_forest (completed_join_graph_mono W mLtH.le) compForestH
          rcases childAtH with fromSrc | fromTgt
          · rcases rootedChild_or_reverse cutForest (fromSrc.2.1.trans fromSrc.1.reachable) cutAdj with fwd | bwd
            · exact Or.inl fwd
            · have eqQ := (logH.child_roots_and_unique_parent compForestH).2 _ _ _ (Or.inl bwd) (Or.inl fromSrc)
              exact (iNeQ eqQ).elim
          · rcases rootedChild_or_reverse cutForest (fromTgt.2.1.trans fromTgt.1.reachable) cutAdj with fwd | bwd
            · exact Or.inr fwd
            · have eqQ := (logH.child_roots_and_unique_parent compForestH).2 _ _ _ (Or.inr bwd) (Or.inr fromTgt)
              exact (iNeQ eqQ).elim
        · have peerMem : peer = W.source core ∨ peer = W.target core := by
            have mem : peer ∈ s(W.target q,peer) := Sym2.mem_mk_right _ _
            rw [corePeer] at mem
            exact Sym2.mem_iff.mp mem
          rcases peerMem with hPeer | hPeer
          · rcases rootedChild_or_reverse cutForest (SimpleGraph.Reachable.refl peer) cutAdj with fwd | bwd
            · exact Or.inl (hPeer ▸ fwd)
            · exact (rootedChild_no_incoming_at_root bwd).elim
          · rcases rootedChild_or_reverse cutForest (SimpleGraph.Reachable.refl peer) cutAdj with fwd | bwd
            · exact Or.inr (hPeer ▸ fwd)
            · exact (rootedChild_no_incoming_at_root bwd).elim
      obtain ⟨b,bLtH,instLtB,t,bSent,_⟩ := trace.searching_epoch_sent_own_infinity_report run hMode
      refine Or.inr ⟨rfl,childH,⟨b,bLtH,instLtB,t,bSent⟩,?_⟩
      by_cases birthBeforeSend : birth < trace.sendAt
      · by_cases attachedSend : (CompletedJoinGraph W r trace.sendAt).Reachable peer (W.source core)
        · refine Or.inl ⟨birthBeforeSend,attachedSend,?_⟩
          have h1 : completedLevels W r (birth+1) (W.source core) = completedLevels W r m peer :=
            logical.origin.rank_at_source
          have h2 : completedLevels W r (birth+1) (W.source core) ≤
              completedLevels W r trace.sendAt (W.source core) :=
            completedLevels_mono W (Nat.succ_le_of_lt birthBeforeSend) (W.source core)
          have h3 : completedLevels W r trace.sendAt peer =
              completedLevels W r trace.sendAt (W.source core) :=
            completedLevels_eq_of_reachable W attachedSend
          have h4 : completedLevels W r trace.sendAt peer ≤ completedLevels W r m peer :=
            completedLevels_mono W sendLtM.le peer
          dsimp only [peer, hi] at h1 h2 h3 h4 rankM ⊢
          omega
        · exact Or.inr (Or.inr ⟨birthBeforeSend,attachedSend⟩)
      · refine Or.inr (Or.inl ⟨Nat.le_of_not_lt birthBeforeSend,logical.earlier,?_⟩)
        intro adjSend
        exact logical.origin.fresh (completed_join_graph_mono W (Nat.le_of_not_lt birthBeforeSend) adjSend)


end DistributedAlgorithms.GHS.Protocol


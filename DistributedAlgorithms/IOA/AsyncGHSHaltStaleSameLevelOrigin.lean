import DistributedAlgorithms.IOA.AsyncGHSHaltUnifiedStaleSpanning
import DistributedAlgorithms.IOA.AsyncGHSSameCoreSettledRelay
import DistributedAlgorithms.IOA.AsyncGHSHaltCanonicalParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A positive-level same-level local reinstallation at
`trace.localInstall.installation` under aligned rank either replaces a
different stored core (forcing a `CoreRankOriginException` before `h`),
reinstalls the same core in `.settled` mode (exposing an earlier
`SettledAbsorption` in `i`'s completed component), or reinstalls the
same core in `.searching` mode while `i` already held that core. -/
theorem HaltReportTrace.same_level_local_reinstall_classified
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (pos : 0 < (r.stateAt h (.inl i)).level)
    (sameInst : (r.stateAt trace.localInstall.installation (.inl i)).level =
      (r.stateAt h (.inl i)).level)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ prev, (r.stateAt trace.localInstall.installation (.inl i)).core = some prev ∧
      prev ≠ trace.localInstall.core ∧
      (CoreRankOriginException W r h prev (r.stateAt h (.inl i)).level ∨
        CoreRankOriginException W r h trace.localInstall.core (r.stateAt h (.inl i)).level)) ∨
    (trace.localInstall.mode = .settled ∧
      (r.stateAt trace.localInstall.installation (.inl i)).core = some trace.localInstall.core ∧
      ∃ root absorbed, absorbed < trace.localInstall.installation ∧
        Nonempty (SettledAbsorption W.toLinks r root absorbed
          (r.stateAt h (.inl i)).level trace.localInstall.core) ∧
        (CompletedJoinGraph W r trace.localInstall.installation).Reachable (W.source root) i) ∨
    (trace.localInstall.mode = .searching ∧
      (r.stateAt trace.localInstall.installation (.inl i)).core = some trace.localInstall.core) := by
  let k := trace.localInstall.installation
  let hi := (r.stateAt h (.inl i)).level
  have kLtH : k < h := trace.localInstall.installedBeforeObservation
  have hasCore : (r.stateAt k (.inl i)).core ≠ none := by
    intro noCore
    have zero := coreless_level_invariant.stateAt run k i noCore
    exact (Nat.not_lt_zero _ (zero ▸ sameInst ▸ pos))
  obtain ⟨prev,prevCore'⟩ := Option.ne_none_iff_exists.mp hasCore
  have prevCore : (r.stateAt k (.inl i)).core = some prev := prevCore'.symm
  have newCore : (r.stateAt h (.inl i)).core = some trace.localInstall.core := by
    have hCore := trace.localInstall.coreAtObservation
    rwa [trace.owner] at hCore
  by_cases sameCore : prev = trace.localInstall.core
  · subst sameCore
    cases hMode : trace.localInstall.mode with
    | settled =>
        obtain ⟨u,_,_,_,_,kEvent,_⟩ := trace.localInstall.actual
        rw [trace.owner] at kEvent
        have kHead : (r.stateAt k (.inl i)).inbox =
            (trace.parent,.initiate hi trace.localInstall.core .settled) ::
              trace.localInstall.deliveryLabels.map Prod.snd := by
          have ih := trace.localInstall.installedHead
          rw [trace.owner,hMode] at ih
          rw [← inbox_occurrences_erase W.toLinks run i k,ih]
          rfl
        have linkedK : InitiatesUseCompletedLinks W r k :=
          fun a ak => (earlier a (ak.trans kLtH)).completedInitiate
        obtain ⟨_,_,_,_,_,_,root,absorbed,absLtK,absWitness,reach⟩ :=
          settled_reinstall_exact_input_has_prior_absorption run kEvent kHead prevCore linkedK
        exact Or.inr (Or.inl ⟨rfl,prevCore,root,absorbed,absLtK,absWitness,reach⟩)
    | searching =>
        exact Or.inr (Or.inr ⟨rfl,prevCore⟩)
  · have exc := different_stored_cores_at_one_completed_rank_require_prior_exception
      run distinct onePort kLtH.le le_rfl prevCore newCore sameInst rfl sameCore
      (SimpleGraph.Reachable.refl i) aligned.symm forest earlier
    exact Or.inl ⟨prev,prevCore,sameCore,exc⟩


/-- When a positive-level same-level local reinstallation at
`trace.localInstall.installation` is in `.searching` mode and `i` already
held `trace.localInstall.core`, tracing the earlier installation of that
core reduces the case to: an earlier `SettledAbsorption`, a
`CoreRankOriginException`, an off-core reciprocal wave, or two strictly
ordered physical sends (`a1 < trace.localInstall.sentAt`) of the same
searching `Initiate` on the exact wire `W.reverse trace.parent`. -/
theorem HaltReportTrace.same_level_local_reinstall_searching_forces_same_wire_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h} (trace : HaltReportTrace W r i h)
    (pos : 0 < (r.stateAt h (.inl i)).level)
    (sameInst : (r.stateAt trace.localInstall.installation (.inl i)).level =
      (r.stateAt h (.inl i)).level)
    (searching : trace.localInstall.mode = .searching)
    (sameCore : (r.stateAt trace.localInstall.installation (.inl i)).core =
      some trace.localInstall.core)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ root absorbed, absorbed < trace.localInstall.installation ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed
        (r.stateAt h (.inl i)).level trace.localInstall.core) ∧
      (CompletedJoinGraph W r trace.localInstall.installation).Reachable (W.source root) i) ∨
    (∃ m ≤ trace.localInstall.installation,
      CoreRankOriginException W r (m+1) trace.localInstall.core (r.stateAt h (.inl i)).level) ∨
    (∃ m ≤ trace.localInstall.installation, ∃ root stage r0,
      r0 < stage ∧ stage < m ∧ W.weight root ≠ trace.localInstall.core ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ∃ last, stage < last ∧ last < m ∧
        SearchingWaveRoot W r root stage (r.stateAt h (.inl i)).level trace.localInstall.core last ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) ∨
    (∃ a1 < trace.localInstall.sentAt, ∃ v1,
      r.events.get? a1 = some (.send (W.reverse trace.parent)
        (.initiate (r.stateAt h (.inl i)).level trace.localInstall.core .searching),v1)) := by
  let k := trace.localInstall.installation
  let hi := (r.stateAt h (.inl i)).level
  have kLtH : k < h := trace.localInstall.installedBeforeObservation
  obtain ⟨j0,_,u0,prevParent,prevMode0,rest0,ev0,head0,par0⟩ :=
    stored_core_parent_has_initiate run k sameCore
  have ownerPrev : W.source prevParent = i :=
    (inbox_packet_has_receive run j0 (head0 ▸ List.mem_cons_self ..)).1
  have parentAtOwner : (r.stateAt k (.inl (W.source prevParent))).parent = some prevParent := by
    rwa [ownerPrev]
  obtain ⟨prev⟩ := latest_parent_has_precise_initiate run parentAtOwner
  have prevCoreEq : prev.core = trace.localInstall.core := by
    have c1 := prev.coreAtObservation
    rw [ownerPrev] at c1
    exact Option.some.inj (c1.symm.trans sameCore)
  let j := prev.installation
  have jLtK : j < k := prev.installedBeforeObservation
  have jLtH : j < h := jLtK.trans kLtH
  cases hPrevMode : prev.mode with
  | settled =>
      have sentPrev := prev.sent
      rw [ownerPrev,sameInst,prevCoreEq,hPrevMode] at sentPrev
      have linkedK : InitiatesUseCompletedLinks W r k :=
        fun a ak => (earlier a (ak.trans kLtH)).completedInitiate
      have chain := sent_settled_initiate_has_chain run prev.sentAt sentPrev rfl
      obtain ⟨root,absorbed,absLtK,absWitness,reach⟩ :=
        chain.completed_absorption_origin run (prev.sendBeforeInstallation.trans jLtK) linkedK
      rw [W.target_reverse,ownerPrev] at reach
      exact Or.inl ⟨root,absorbed,absLtK,absWitness,reach⟩
  | searching =>
      by_cases samePort : prevParent = trace.parent
      · subst samePort
        obtain ⟨uOld,_,_,_,_,oldEv,_⟩ := prev.actual
        rw [ownerPrev] at oldEv
        obtain ⟨_,vOld,oldRecv,_⟩ := inbox_occurrence_label_is_delivery W.toLinks
          (prev.installedHead ▸ List.mem_cons_self ..)
        rw [ownerPrev] at oldRecv
        have oldHeadOcc := prev.installedHead
        rw [ownerPrev] at oldHeadOcc
        have newHeadOcc := trace.localInstall.installedHead
        rw [trace.owner] at newHeadOcc
        have oldHere : W.target (W.reverse trace.parent) = i :=
          (W.target_reverse trace.parent).trans ownerPrev
        have delLt : prev.delivery < trace.localInstall.delivery :=
          ordered_installations_have_ordered_deliveries run jLtK oldEv oldHeadOcc newHeadOcc oldRecv oldHere
        have prevSentLt : prev.sentAt < trace.localInstall.sentAt :=
          wire_occurrence_send_lt_of_receive_lt delLt oldRecv prev.ordinal trace.localInstall.ordinal
        have sentPrev := prev.sent
        rw [ownerPrev,sameInst,prevCoreEq,hPrevMode] at sentPrev
        exact Or.inr (Or.inr (Or.inr ⟨prev.sentAt,prevSentLt,prev.sentState,sentPrev⟩))
      · obtain ⟨uOld,_,_,_,_,jEvent,_⟩ := prev.actual
        rw [ownerPrev] at jEvent
        have jHead : (r.stateAt j (.inl i)).inbox =
            (prevParent,.initiate hi trace.localInstall.core .searching) ::
              prev.deliveryLabels.map Prod.snd := by
          have ih := prev.installedHead
          rw [ownerPrev,sameInst,prevCoreEq,hPrevMode] at ih
          rw [← inbox_occurrences_erase W.toLinks run i j,ih]
          rfl
        obtain ⟨uNew,_,_,_,_,kEvent,_⟩ := trace.localInstall.actual
        rw [trace.owner] at kEvent
        have kHead : (r.stateAt k (.inl i)).inbox =
            (trace.parent,.initiate hi trace.localInstall.core .searching) ::
              trace.localInstall.deliveryLabels.map Prod.snd := by
          have ih := trace.localInstall.installedHead
          rw [trace.owner,searching] at ih
          rw [← inbox_occurrences_erase W.toLinks run i k,ih]
          rfl
        have jSuccLtH : j + 1 < h := (Nat.succ_le_of_lt jLtK).trans_lt kLtH
        have rankJ : completedLevels W r j i = hi := by
          have postJ : (r.stateAt (j+1) (.inl i)).level = hi := by
            have nxt : r.stateAt (j+1) = uOld := by simp only [Path.stateAt,j,jEvent]
            rw [nxt,service_head_effect run.2 jEvent jHead]
            exact dispatch_initiate_sets_level ..
          have u1 := (earlier (j+1) jSuccLtH).upper i
          have unchanged := congrFun (completedLevels_at_unchanged_graph W
            (completed_graph_unchanged_at_initiate_installation jEvent jHead)) i
          have u2 := completedLevels_mono W (r := r) jLtH.le i
          change completedLevels W r (j + 1) i = completedLevels W r j i at unchanged
          dsimp only [hi] at postJ ⊢
          omega
        have rankK : completedLevels W r k i = hi := by
          have u1 := (earlier k kLtH).upper i
          have u2 := completedLevels_mono W (r := r) kLtH.le i
          dsimp only [k, hi] at u1 u2 ⊢
          omega
        have posJ : 0 < completedLevels W r j i := rankJ.symm ▸ pos
        have posK : 0 < completedLevels W r k i := rankK.symm ▸ pos
        obtain ⟨coreJ,birthJ,logJ⟩ := positive_rank_has_logical_participation_core posJ
        obtain ⟨coreK,birthK,logK⟩ := positive_rank_has_logical_participation_core posK
        have forestJSucc : (BranchGraph W (r.stateAt (j+1))).IsAcyclic :=
          forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt jLtH))
        have forestKSucc : (BranchGraph W (r.stateAt (k+1))).IsAcyclic :=
          forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt kLtH))
        have earlierJSucc : ∀ m < j+1, BoundaryCertificate W r m :=
          fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt jLtH))
        have earlierKSucc : ∀ m < k+1, BoundaryCertificate W r m :=
          fun m hm => earlier m (hm.trans_le (Nat.succ_le_of_lt kLtH))
        obtain ⟨_,classJ⟩ := current_rank_initiate_parent_or_protocol_history run distinct onePort
          jEvent jHead logJ rankJ.symm forestJSucc earlierJSucc
        obtain ⟨_,classK⟩ := current_rank_initiate_parent_or_protocol_history run distinct onePort
          kEvent kHead logK rankK.symm forestKSucc earlierKSucc
        rcases classJ with childJ | coreEdgeJ | excJ | ⟨root,stage,r0,r0LtS,sLtJ,wNe,jca,notAdj,wave,rankOrObs⟩
        · rcases classK with childK | coreEdgeK | excK | ⟨root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,wave,rankOrObs⟩
          · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankK.trans rankJ.symm)
            have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
              forest.anti (branch_graph_mono W run.2 kLtH.le)
            obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
            subst coreK
            have compForestK : (CompletedJoinGraph W r k).IsAcyclic :=
              forestK.anti (completed_join_graph_le_branch W run k)
            have childJAtK := childJ.mono_forest (completed_join_graph_mono W jLtK.le) compForestK
            have targetEq := (logK.child_roots_and_unique_parent compForestK).2 _ _ _ childJAtK childK
            exact (samePort (onePort (ownerPrev.trans trace.owner.symm) targetEq)).elim
          · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankK.trans rankJ.symm)
            have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
              forest.anti (branch_graph_mono W run.2 kLtH.le)
            obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
            subst coreK
            have compForestK : (CompletedJoinGraph W r k).IsAcyclic :=
              forestK.anti (completed_join_graph_le_branch W run k)
            have childJAtK := childJ.mono_forest (completed_join_graph_mono W jLtK.le) compForestK
            have iMem : i = W.source coreJ ∨ i = W.target coreJ := by
              have mem : i ∈ s(W.target trace.parent,i) := Sym2.mem_mk_right _ _
              rw [coreEdgeK] at mem
              exact Sym2.mem_iff.mp mem
            have noRoot := (logK.child_roots_and_unique_parent compForestK).1 (W.target prevParent)
            rcases iMem with rfl | rfl
            · exact (noRoot.1 childJAtK).elim
            · exact (noRoot.2 childJAtK).elim
          · exact Or.inr (Or.inl ⟨k,le_rfl,excK⟩)
          · rcases wave with ⟨bad,_⟩ | ⟨_,last,sLtL,lLtK,swr⟩
            · cases bad
            · exact Or.inr (Or.inr (Or.inl ⟨k,le_rfl,root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,last,sLtL,lLtK,swr,rankOrObs⟩))
        · rcases classK with childK | coreEdgeK | excK | ⟨root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,wave,rankOrObs⟩
          · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankK.trans rankJ.symm)
            have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
              forest.anti (branch_graph_mono W run.2 kLtH.le)
            obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
            subst coreK
            have compForestK : (CompletedJoinGraph W r k).IsAcyclic :=
              forestK.anti (completed_join_graph_le_branch W run k)
            have iMem : i = W.source coreJ ∨ i = W.target coreJ := by
              have mem : i ∈ s(W.target prevParent,i) := Sym2.mem_mk_right _ _
              rw [coreEdgeJ] at mem
              exact Sym2.mem_iff.mp mem
            have noRoot := (logK.child_roots_and_unique_parent compForestK).1 (W.target trace.parent)
            rcases iMem with rfl | rfl
            · exact (noRoot.1 childK).elim
            · exact (noRoot.2 childK).elim
          · have logJAtK := logJ.persist_of_rank_eq jLtK.le (rankK.trans rankJ.symm)
            have forestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
              forest.anti (branch_graph_mono W run.2 kLtH.le)
            obtain ⟨_,sameCoreEdge⟩ := logJAtK.unique run forestK logK
            subst coreK
            have eqSym : s(W.target prevParent,i) = s(W.target trace.parent,i) :=
              coreEdgeJ.trans coreEdgeK.symm
            have targetEq : W.target prevParent = W.target trace.parent := by
              rcases Sym2.eq_iff.mp eqSym with ⟨h1,_⟩ | ⟨h1,h2⟩
              · exact h1
              · exact h1.trans h2
            exact (samePort (onePort (ownerPrev.trans trace.owner.symm) targetEq)).elim
          · exact Or.inr (Or.inl ⟨k,le_rfl,excK⟩)
          · rcases wave with ⟨bad,_⟩ | ⟨_,last,sLtL,lLtK,swr⟩
            · cases bad
            · exact Or.inr (Or.inr (Or.inl ⟨k,le_rfl,root,stage,r0,r0LtS,sLtK,wNe,jca,notAdj,last,sLtL,lLtK,swr,rankOrObs⟩))
        · exact Or.inr (Or.inl ⟨j,jLtK.le,excJ⟩)
        · rcases wave with ⟨bad,_⟩ | ⟨_,last,sLtL,lLtJ,swr⟩
          · cases bad
          · exact Or.inr (Or.inr (Or.inl ⟨j,jLtK.le,root,stage,r0,r0LtS,sLtJ,wNe,jca,notAdj,last,sLtL,lLtJ,swr,rankOrObs⟩))


end DistributedAlgorithms.GHS.Protocol


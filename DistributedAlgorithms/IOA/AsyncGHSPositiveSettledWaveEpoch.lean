import DistributedAlgorithms.IOA.AsyncGHSZeroIncomingRefutation
import DistributedAlgorithms.IOA.AsyncGHSSearchingWaveOrientation
import DistributedAlgorithms.IOA.AsyncGHSSettledParentOrientation
import DistributedAlgorithms.IOA.AsyncGHSCompletedSearchNeighbors
import DistributedAlgorithms.IOA.AsyncGHSWinningCountedReturns

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Any node in `.searching` phase at `a` has a latest `.searching` `Initiate`
installation `s_i < a` with `NoInstallation r i (s_i + 1) a`, throughout which
`phase = .searching`, `level = l_s`, `core = some f_s`, and `parent = some p_s`
remain constant; under `InitiatesUseCompletedLinks W r a` and acyclicity of
`CompletedJoinGraph W r a`, `s_i` also carries its `SearchingWaveRoot` and
`rootedChild` orientation. -/
theorem searching_phase_has_latest_searching_epoch
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a i}
    (hSearch : (r.stateAt a (.inl i)).phase = .searching)
    (hLinked : InitiatesUseCompletedLinks W r a)
    (hForest : (CompletedJoinGraph W r a).IsAcyclic) :
    ∃ s_i < a, ∃ t_s p_s l_s f_s tail_s,
      r.events.get? s_i = some (.internal i (), t_s) ∧
      (r.stateAt s_i (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
      NoInstallation r i (s_i + 1) a ∧
      (∀ h, s_i < h → h ≤ a →
        (r.stateAt h (.inl i)).phase = .searching ∧
        (r.stateAt h (.inl i)).level = l_s ∧
        (r.stateAt h (.inl i)).core = some f_s ∧
        (r.stateAt h (.inl i)).parent = some p_s) ∧
      ∃ k_s d_s root_s stage_s,
        stage_s < k_s ∧ k_s < d_s ∧ d_s < s_i ∧
        SearchingWaveRoot W r root_s stage_s l_s f_s k_s ∧
        rootedChild (CompletedJoinGraph W r s_i) (W.source root_s) (W.target p_s) i := by
  classical
  let IsInst (k : Nat) : Prop :=
    ∃ t p l f mode tail,
      r.events.get? k = some (.internal i (), t) ∧
      (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail
  have hExInst : ∃ k < a, IsInst k := by
    by_contra hNone
    have hNoInst : NoInstallation r i 0 a := by
      intro k _ hka u p l f mode tail ev head
      exact hNone ⟨k, hka, u, p, l, f, mode, tail, ev, head⟩
    have hInit : (r.stateAt 0 (.inl i)).phase ≠ .searching := by
      have h0 : r.start (.inl i) = initial := run.1 (.inl i)
      simp [Path.stateAt, h0, initial]
    exact nonsearching_persists_without_installation run (Nat.zero_le a) hNoInst hInit hSearch
  let s_i := Nat.findGreatest IsInst (a - 1)
  obtain ⟨k0, hk0Lt, hk0Inst⟩ := hExInst
  have haPos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le k0) hk0Lt
  have hk0Le : k0 ≤ a - 1 := Nat.le_pred_of_lt hk0Lt
  have hsLe : s_i ≤ a - 1 := Nat.findGreatest_le (a - 1)
  have hsLt : s_i < a := Nat.lt_of_le_of_lt hsLe (Nat.sub_lt haPos Nat.one_pos)
  have hsInst : IsInst s_i := Nat.findGreatest_spec (m := k0) hk0Le hk0Inst
  have hNoInst : NoInstallation r i (s_i + 1) a := by
    intro k hk1 hka u p l f mode tail ev head
    have hkLe : k ≤ a - 1 := Nat.le_pred_of_lt hka
    have hkGt : s_i < k := Nat.lt_of_succ_le hk1
    have hNot := Nat.findGreatest_is_greatest (P := IsInst) hkGt hkLe
    exact hNot ⟨u, p, l, f, mode, tail, ev, head⟩
  obtain ⟨t_s, p_s, l_s, f_s, mode_s, tail_s, evS, headS⟩ := hsInst
  have hPostS : r.stateAt (s_i + 1) = t_s := by simp only [Path.stateAt, evS]
  have hEffS := service_head_effect run.2 evS headS
  have hModeSearch : mode_s = .searching := by
    cases mode_s with
    | searching => rfl
    | settled =>
      have hSettledPost : (r.stateAt (s_i + 1) (.inl i)).phase ≠ .searching := by
        rw [hPostS, hEffS]
        simp [dispatch, receiveInitiate]
      exact (nonsearching_persists_without_installation run (Nat.succ_le_of_lt hsLt) hNoInst hSettledPost hSearch).elim
  subst hModeSearch
  -- Throughout `(s_i, a]`, `phase = .searching` (otherwise `nonsearching_persists_without_installation` contradicts `hSearch`)
  have hMeta : ∀ h, s_i < h → h ≤ a →
      (r.stateAt h (.inl i)).phase = .searching ∧
      (r.stateAt h (.inl i)).level = l_s ∧
      (r.stateAt h (.inl i)).core = some f_s ∧
      (r.stateAt h (.inl i)).parent = some p_s := by
    intro h hsh hha
    have hNoH : NoInstallation r i (s_i + 1) h :=
      fun k hk1 hkh => hNoInst k hk1 (Nat.lt_of_lt_of_le hkh hha)
    have hNoAfter : NoInstallation r i h a :=
      fun k hkh hka => hNoInst k (Nat.le_trans (Nat.succ_le_of_lt hsh) hkh) hka
    have hPhH : (r.stateAt h (.inl i)).phase = .searching := by
      by_contra hNotS
      exact nonsearching_persists_without_installation run hha hNoAfter hNotS hSearch
    have hMetaEq := metadata_preserved_without_installation run (Nat.succ_le_of_lt hsh) hNoH
    have hLevS : (r.stateAt (s_i + 1) (.inl i)).level = l_s := by
      rw [hPostS, hEffS]; exact dispatch_initiate_sets_level ..
    have hCoreS : (r.stateAt (s_i + 1) (.inl i)).core = some f_s := by
      rw [hPostS, hEffS]; exact dispatch_initiate_stores_core ..
    have hParS : (r.stateAt (s_i + 1) (.inl i)).parent = some p_s := by
      rw [hPostS, hEffS]; exact dispatch_initiate_sets_parent ..
    exact ⟨hPhH, hMetaEq.2.1.trans hLevS, hMetaEq.1.trans hCoreS, hMetaEq.2.2.trans hParS⟩
  have hLinkedS : InitiatesUseCompletedLinks W r s_i :=
    fun k hk => hLinked k (hk.trans hsLt)
  have hForestS : (CompletedJoinGraph W r s_i).IsAcyclic :=
    hForest.anti (completed_join_graph_mono W hsLt.le)
  obtain ⟨_, _, k_s, d_s, _, _, _, hkd, hds, _, _, _, _, root_s, stage_s, hStageKs, hWave, hChild⟩ :=
    searching_installation_has_wave_rooted_parent_path run onePort evS headS hLinkedS hForestS
  exact ⟨s_i, hsLt, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, hMeta,
    k_s, d_s, root_s, stage_s, hStageKs, hkd, hds, hWave, hChild⟩

/-- For any positive-level `SettledAbsorption` (`0 < abs.incomingLevel`,
`stage < a`) under `∀ b < a, ExtendedBoundaryCertificate W r b` and
`BranchGraph` acyclicity at `a`, the staging snapshot `j_c < abs.connectSend`
of `abs.connect` is a `FreshConnectStaging` with `MinimumFragmentExit` on
`CompletedJoinGraph W r j_c`, exact level `abs.incomingLevel = completedLevels W r j_c (W.target root)`,
continuous outbox residence on `(j_c, abs.connectSend]`, and a
`WinningParentReportAt` witness reaching `W.target root` at `j_c`. -/
theorem positive_settled_absorption_staging_minimum_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a root stage l f}
    (abs : SettledAbsorption W.toLinks r root stage l f)
    (hStageLtA : stage < a)
    (hPos : 0 < abs.incomingLevel)
    (hEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ∃ j_c < abs.connectSend,
      FreshConnectStaging W r (W.reverse root) abs.incomingLevel j_c ∧
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j_c) (W.target root) (W.source root) ∧
      abs.incomingLevel = completedLevels W r j_c (W.target root) ∧
      (∀ k, j_c < k → k ≤ abs.connectSend →
        (W.reverse root, Packet.connect abs.incomingLevel) ∈ (r.stateAt k (.inl (W.target root))).outbox) ∧
      (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
      ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
      ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
        (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root) := by
  obtain ⟨j_c, hjcLt, act, s_c, evJC, hAbsent, hWin⟩ :=
    sent_connect_has_staging_snapshot run abs.connect
  have hjcLtA : j_c < a := hjcLt.trans (abs.earlier.trans hStageLtA)
  have hPostJC : r.stateAt (j_c + 1) = s_c := by simp only [Path.stateAt, evJC]
  have hQueued : (W.reverse root, Packet.connect abs.incomingLevel) ∈
      (s_c (.inl (W.source (W.reverse root)))).outbox :=
    hPostJC ▸ (hWin (j_c + 1) (Nat.lt_succ_self j_c) hjcLt).1
  have hUnmarked : ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) := by
    have h1 := connect_generation_requires_unselected run evJC hAbsent hQueued
    rwa [W.source_reverse] at h1
  have hNotAdj : ¬ (CompletedJoinGraph W r j_c).Adj (W.source (W.reverse root)) (W.target (W.reverse root)) := by
    intro hAdj
    have hBr := (completed_link_marks_both_ends run distinct onePort hAdj
      (forestA.anti (branch_graph_mono W run.2 hjcLtA.le))
      (fun k hk => (hEarlier k (hk.trans hjcLtA)).boundary.completedInitiate)).1
    rw [W.source_reverse] at hBr
    exact hUnmarked hBr
  have hFresh : FreshConnectStaging W r (W.reverse root) abs.incomingLevel j_c :=
    ⟨act, s_c, evJC, hAbsent, hQueued, hNotAdj⟩
  obtain ⟨hMinExit, hTagEq⟩ := (hEarlier j_c hjcLtA).boundary.staging (W.reverse root) abs.incomingLevel hFresh
  rw [W.source_reverse, W.target_reverse] at hMinExit
  rw [W.source_reverse] at hTagEq
  rcases actual_connect_generation run evJC hAbsent hQueued with ⟨_, hWake⟩ | ⟨q, msg, tail, rfl, hHead, hCause⟩
  · have := hWake.2.2; omega
  · cases hCause with
    | wakingConnect hWoke | wakingTest hWoke =>
      have := hWoke.2.2; omega
    | parentReport hRoute hPar hReady hWins =>
      have hBest : (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) := by
        have h1 := hRoute.1; rwa [W.source_reverse] at h1
      have hWPR : WinningParentReportAt r (W.target root) j_c :=
        ⟨q, _, s_c, tail, by rwa [W.source_reverse] at evJC, by rwa [W.source_reverse] at hHead,
          by rwa [W.source_reverse] at hPar, by rwa [W.source_reverse] at hReady,
          by rwa [W.source_reverse] at hWins⟩
      exact ⟨j_c, hjcLt, hFresh, hMinExit, hTagEq,
        fun k h1 h2 => by have hk := (hWin k h1 h2).1; rwa [W.source_reverse] at hk,
        hBest, hUnmarked, W.target root, j_c, le_rfl, hWPR, Reachable.refl _⟩
    | changeRoot hRoute =>
      have hBest : (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) := by
        have h1 := hRoute.1; rwa [W.source_reverse] at h1
      obtain ⟨d, hdLt, _, v, _, hDeliv⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHead
      obtain ⟨s, hsLt, w, hSentCR, _⟩ := receive_has_wire_occurrence run hDeliv
      have hChain := sent_changeRoot_has_chain run hSentCR
      obtain ⟨root_w, k_w, hkwLt, hWPR, hPath⟩ := hChain.winning_root_reaches_target W run
      have hPrior := hsLt.trans hdLt
      have hOwner := (inbox_packet_has_receive run j_c (hHead ▸ List.mem_cons_self ..)).1
      have hArr : W.target (W.reverse q) = W.target root := by
        rw [W.target_reverse, hOwner, W.source_reverse]
      have hConn := hPath.mono (branch_graph_mono W run.2 hPrior.le)
      rw [hArr] at hConn
      exact ⟨j_c, hjcLt, hFresh, hMinExit, hTagEq,
        fun k h1 h2 => by have hk := (hWin k h1 h2).1; rwa [W.source_reverse] at hk,
        hBest, hUnmarked, root_w, k_w, (hkwLt.trans hPrior).le, hWPR, hConn⟩

/-- A `SettledInitiateChain` walks away from its absorption root `root` without
revisiting `W.source root`, so `W.target e` is reachable from `W.target root`
in `(CompletedJoinGraph W r a).deleteEdges {s(W.source root, W.target root)}`. -/
theorem settled_chain_target_reachable_without_root
    (run : r.IsExecution (network W.toLinks))
    {a l f e n} (chain : SettledInitiateChain W.toLinks r l f e n) (before : n < a)
    (linked : InitiatesUseCompletedLinks W r a)
    (forest : (CompletedJoinGraph W r a).IsAcyclic)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q) :
    let H := CompletedJoinGraph W r a
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      (H.deleteEdges {s(W.source root, W.target root)}).Reachable (W.target root) (W.target e) := by
  classical
  let H := CompletedJoinGraph W r a
  suffices hWalk : ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      ∃ (hRoot : H.Adj (W.source root) (W.target root)) (walk : H.Walk (W.target root) (W.target e)),
        (SimpleGraph.Walk.cons hRoot walk).IsPath ∧
        (SimpleGraph.Walk.cons hRoot walk).penultimate = W.source e by
    obtain ⟨root, stage, hStageLt, hAbs, _, walk, hPath, _⟩ := hWalk
    refine ⟨root, stage, hStageLt, hAbs, reachable_deleteEdges_iff_exists_walk.mpr ⟨walk, ?_⟩⟩
    intro hMem
    have hSrcMem : W.source root ∈ walk.support :=
      SimpleGraph.Walk.fst_mem_support_of_mem_edges walk hMem
    have hNotMem : W.source root ∉ walk.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hPath |>.2
    exact hNotMem hSrcMem
  induction chain with
  | @absorb e n b t earlier source sent =>
    have hLink : H.Adj (W.source e) (W.target e) :=
      completed_join_graph_mono W before.le (linked n before e l f .settled t sent)
    refine ⟨e, b, earlier, ⟨source⟩, hLink, .nil, ?_, ?_⟩
    · exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton] using hLink.ne)
    · rfl
  | @relay e p n b d k tail u v t previous sd db bn different _ _ _ head sent ih =>
    obtain ⟨root, stage, early, hAbs, hRoot, walk, hPath, hPen⟩ :=
      ih (sd.trans (db.trans (bn.trans before)))
    have hOwner := (inbox_packet_has_receive run b (head ▸ List.mem_cons_self ..)).1
    have hArr : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans hOwner
    have hLink : H.Adj (W.source e) (W.target e) :=
      completed_join_graph_mono W before.le (linked n before e l f .settled t sent)
    have hLink' : H.Adj (W.target (W.reverse p)) (W.target e) := hArr ▸ hLink
    have hAway : W.target e ∉ (SimpleGraph.Walk.cons hRoot walk).support := by
      intro hMem
      have hEqPen : W.target e = (SimpleGraph.Walk.cons hRoot walk).penultimate :=
        forest.eq_penultimate_of_adj_end hPath hLink' hMem
      rw [hPen, W.source_reverse] at hEqPen
      exact different (onePort (by simpa only [W.target_reverse] using hArr.symm) hEqPen)
    refine ⟨root, stage, early.trans (sd.trans (db.trans bn)), hAbs, hRoot, walk.concat hLink', ?_, ?_⟩
    · exact hPath.concat hAway hLink'
    · exact ((SimpleGraph.Walk.cons hRoot walk).penultimate_concat hLink').trans hArr

/-- Unified epoch-and-geometry package for any non-quiet `.settled` installation
at `a` under `∀ b < a, ExtendedBoundaryCertificate W r b` and `BranchGraph`
acyclicity at `a`: combines `searching_phase_has_latest_searching_epoch`,
`nonquiet_settled_installation_has_positive_incoming_absorption`,
and `positive_settled_absorption_staging_minimum_exit`. -/
theorem positive_settled_wave_epoch_package
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a i p l f u tail}
    (hEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evA : r.events.get? a = some (.internal i (), u))
    (headA : (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail)
    (hNonQuiet : (r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) :
    (∃ s_i < a, ∃ t_s p_s l_s f_s tail_s,
      0 < l_s ∧
      r.events.get? s_i = some (.internal i (), t_s) ∧
      (r.stateAt s_i (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
      NoInstallation r i (s_i + 1) a ∧
      (∀ h, s_i < h → h ≤ a →
        (r.stateAt h (.inl i)).phase = .searching ∧
        (r.stateAt h (.inl i)).level = l_s ∧
        (r.stateAt h (.inl i)).core = some f_s ∧
        (r.stateAt h (.inl i)).parent = some p_s) ∧
      ∃ k_s d_s root_s stage_s,
        stage_s < k_s ∧ k_s < d_s ∧ d_s < s_i ∧
        SearchingWaveRoot W r root_s stage_s l_s f_s k_s ∧
        rootedChild (CompletedJoinGraph W r s_i) (W.source root_s) (W.target p_s) i) ∧
    (∃ root stage, stage < a ∧
      ∃ abs : SettledAbsorption W.toLinks r root stage l f,
        0 < abs.incomingLevel ∧
        ∃ j_c < abs.connectSend,
          FreshConnectStaging W r (W.reverse root) abs.incomingLevel j_c ∧
          MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j_c) (W.target root) (W.source root) ∧
          abs.incomingLevel = completedLevels W r j_c (W.target root) ∧
          (∀ k, j_c < k → k ≤ abs.connectSend →
            (W.reverse root, Packet.connect abs.incomingLevel) ∈ (r.stateAt k (.inl (W.target root))).outbox) ∧
          (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
          ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
          ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
            (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root)) := by
  have hLinkedA : InitiatesUseCompletedLinks W r a :=
    fun m hm => (hEarlier m hm).boundary.completedInitiate
  have hCForestA : (CompletedJoinGraph W r a).IsAcyclic :=
    forestA.anti (completed_join_graph_le_branch W run a)
  have hSearchA : (r.stateAt a (.inl i)).phase = .searching :=
    (nonquiet_before_first_interruption_is_searching run
      (fun m hm => (hEarlier m hm).quietWave)
      (fun m hm => (hEarlier m hm).boundary.counts)
      hNonQuiet).1
  refine ⟨?_, ?_⟩
  · obtain ⟨s_i, hsLt, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, hMeta,
        k_s, d_s, root_s, stage_s, h1, h2, h3, hWave, hChild⟩ :=
      searching_phase_has_latest_searching_epoch run onePort hSearchA hLinkedA hCForestA
    have hPosLs : 0 < l_s := by
      by_contra hLe0
      have hZero : l_s = 0 := Nat.eq_zero_of_not_pos hLe0
      have hLevA : (r.stateAt a (.inl i)).level = 0 := (hMeta a hsLt le_rfl).2.1.trans hZero
      have hQ := level_zero_quiet_at run a i hLevA
      rcases hNonQuiet with hT | hR
      · exact hT hQ.2.1
      · have := hQ.2.2; omega
    exact ⟨s_i, hsLt, t_s, p_s, l_s, f_s, tail_s, hPosLs, evS, headS, hNoInst, hMeta,
      k_s, d_s, root_s, stage_s, h1, h2, h3, hWave, hChild⟩
  · obtain ⟨root, stage, hStageLt, abs, hPos, _⟩ :=
      nonquiet_settled_installation_has_positive_incoming_absorption run distinct onePort
        hEarlier forestA evA headA hNonQuiet
    exact ⟨root, stage, hStageLt, abs, hPos,
      positive_settled_absorption_staging_minimum_exit run distinct onePort abs hStageLt hPos hEarlier forestA⟩


end DistributedAlgorithms.GHS.Protocol


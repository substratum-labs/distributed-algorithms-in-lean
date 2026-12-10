import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryOriginsElim
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStagingChain
import DistributedAlgorithms.IOA.AsyncGHSReportReturnPath
import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierComponent
import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierRank
import DistributedAlgorithms.IOA.AsyncGHSLiveProbeSearchFrontier
import DistributedAlgorithms.IOA.AsyncGHSProbeCoreJoinOrder
import DistributedAlgorithms.IOA.AsyncGHSWinningStagingCertificate
import DistributedAlgorithms.IOA.AsyncGHSStagingBranchForest

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem level_mono_le_glob
    (run : r.IsExecution (network W.toLinks)) (x : Node) {a : Nat}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b) :
    ∀ {m1 m2}, m1 ≤ m2 → m2 ≤ a →
      (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
  intro m1 m2 h12 h2a
  induction m2 with
  | zero =>
    have hEq : m1 = 0 := by omega
    subst hEq; exact le_refl _
  | succ k ih =>
    rcases h12.eq_or_lt with rfl | hLt
    · exact le_refl _
    · have h1k : m1 ≤ k := Nat.le_of_lt_succ hLt
      have hkLtA : k < a := Nat.lt_of_succ_le h2a
      have hStep : (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level :=
        strict_initiate_wave_no_level_drop run (hEarlier k hkLtA).wave x
      exact (ih h1k hkLtA.le).trans hStep

private theorem wave_boundary_upper_le_glob
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a m : Nat} (haPos : 0 < a) (hmLeA : m ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) (i : Node) :
    (r.stateAt m (.inl i)).level ≤ completedLevels W r m i := by
  rcases hmLeA.eq_or_lt with rfl | hmLt
  · exact wave_boundary_upper_impossible run distinct onePort haPos hEarlier forestA i
  · exact (hEarlier m hmLt).ext.boundary.upper i

private theorem wave_boundary_no_pending_connect_in_same_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a m tag' f : Nat} {e' p : Port}
    (hmLeA : m ≤ a)
    (hTagPos : 0 < tag')
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hLevE' : (r.stateAt a (.inl (W.source e'))).level = tag')
    (hCoreE' : (r.stateAt a (.inl (W.source e'))).core = some f)
    (hRankE' : completedLevels W r a (W.source e') = tag')
    (hNoEarlierStg : ∀ st1 < a, ∀ e1 act1 u1,
      r.events.get? st1 = some (act1, u1) →
      (e1, Packet.connect tag') ∉ (r.stateAt st1 (.inl (W.source e1))).outbox →
      (e1, Packet.connect tag') ∈ (u1 (.inl (W.source e1))).outbox →
      (r.stateAt st1 (.inl (W.source e1))).core ≠ some f)
    (hPend : PendingJoin W.toLinks (r.stateAt m) p)
    (hFreshM : ¬ (CompletedJoinGraph W r m).Adj (W.source p) (W.target p))
    (hReachA : (CompletedJoinGraph W r a).Reachable (W.source e') (W.source p))
    (hRankM : completedLevels W r m (W.source p) = tag') : False := by
  obtain ⟨st, hstLtM, L, act, u, evSt, hAbsSt, hQueSt⟩ := PendingJoin.has_earlier_staging run hPend
  have hstLtA : st < a := lt_of_lt_of_le hstLtM hmLeA
  have hRankEq : completedLevels W r m (W.source p) = L :=
    wave_boundary_connect_pending_no_rank_increase run distinct onePort
      hEarlier forestA m hmLeA st p L act u hstLtM evSt hAbsSt hQueSt hFreshM
  have hLEq : L = tag' := hRankEq.symm.trans hRankM
  rcases hLEq.symm with rfl
  have hLevSt : (r.stateAt st (.inl (W.source p))).level = tag' := by
    rcases actual_connect_generation run evSt hAbsSt hQueSt with
      ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
    · exfalso; have := hWake.2.2; omega
    · cases hCause with
      | wakingConnect hWake => exfalso; have := hWake.2.2; omega
      | wakingTest hWake => exfalso; have := hWake.2.2; omega
      | changeRoot hFol => exact hFol.2.2.symm
      | parentReport hFol _ _ _ => exact hFol.2.2.symm
  have hCoreStNe : (r.stateAt st (.inl (W.source p))).core ≠ none := by
    intro hN
    have hZ := coreless_level_invariant.stateAt run st (W.source p) hN
    omega
  cases hCSt : (r.stateAt st (.inl (W.source p))).core with
  | none => exact (hCoreStNe hCSt).elim
  | some fp =>
    have hfEq : fp = f :=
      wave_boundary_same_completed_rank_same_core run distinct onePort
        hstLtA.le (le_refl a) (le_refl a) hCSt hCoreE' hLevSt hLevE'
        hReachA.symm ((completedLevels_eq_of_reachable W hReachA).symm.trans hRankE')
        hEarlier forestA
    subst hfEq
    exact hNoEarlierStg st hstLtA p act u evSt hAbsSt hQueSt hCSt

private theorem wave_boundary_join_completed_no_same_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a m tag' f : Nat} {e' p : Port}
    (hmLtA : m < a)
    (hTagPos : 0 < tag')
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hLevE' : (r.stateAt a (.inl (W.source e'))).level = tag')
    (hCoreE' : (r.stateAt a (.inl (W.source e'))).core = some f)
    (hRankE' : completedLevels W r a (W.source e') = tag')
    (hNoEarlierStg : ∀ st1 < a, ∀ e1 act1 u1,
      r.events.get? st1 = some (act1, u1) →
      (e1, Packet.connect tag') ∉ (r.stateAt st1 (.inl (W.source e1))).outbox →
      (e1, Packet.connect tag') ∈ (u1 (.inl (W.source e1))).outbox →
      (r.stateAt st1 (.inl (W.source e1))).core ≠ some f)
    (hDone : JoinCompletedAt W.toLinks r p m)
    (hFreshM : ¬ (CompletedJoinGraph W r m).Adj (W.source p) (W.target p))
    (hReachA : (CompletedJoinGraph W r a).Reachable (W.source e') (W.source p))
    (hRankM : completedLevels W r m (W.source p) = tag') : False := by
  obtain ⟨tag, u, tl, ev, hd, _⟩ := hDone
  have hPend : PendingJoin W.toLinks (r.stateAt m) p :=
    ⟨tag, Or.inr (Or.inr (by rw [hd]; exact List.mem_cons_self))⟩
  exact wave_boundary_no_pending_connect_in_same_core run distinct onePort
    hmLtA.le hTagPos hEarlier forestA hLevE' hCoreE' hRankE' hNoEarlierStg
    hPend hFreshM hReachA hRankM

omit [DecidableEq Node] in
private theorem completed_join_graph_succ_adj
    {m : Nat} {u v : Node}
    (hAdj : (CompletedJoinGraph W r (m + 1)).Adj u v) :
    (CompletedJoinGraph W r m).Adj u v ∨
      ∃ e, ((W.source e = u ∧ W.target e = v) ∨ (W.source e = v ∧ W.target e = u)) ∧
        JoinCompletedAt W.toLinks r e m := by
  rcases hAdj with ⟨e, hs, ht, k, hk, hDone⟩ | ⟨e, hs, ht, k, hk, hDone⟩
  · by_cases hLt : k < m
    · exact Or.inl (Or.inl ⟨e, hs, ht, k, hLt, hDone⟩)
    · have hkEq : k = m := by omega
      subst hkEq
      exact Or.inr ⟨e, Or.inl ⟨hs, ht⟩, hDone⟩
  · by_cases hLt : k < m
    · exact Or.inl (Or.inr ⟨e, hs, ht, k, hLt, hDone⟩)
    · have hkEq : k = m := by omega
      subst hkEq
      exact Or.inr ⟨e, Or.inr ⟨hs, ht⟩, hDone⟩

omit [DecidableEq Node] in
private theorem deleteEdges_reachable_step_split
    {G G' : SimpleGraph Node} {S : Set (Sym2 Node)} {a b u v : Node}
    (hStep : ∀ x y, (G'.deleteEdges S).Adj x y →
      (G.deleteEdges S).Adj x y ∨ s(x, y) = s(u, v))
    (hReach : (G'.deleteEdges S).Reachable a b)
    (hNotReach : ¬ (G.deleteEdges S).Reachable a b) :
    ((G.deleteEdges S).Reachable a u ∧ (G.deleteEdges S).Reachable v b) ∨
      ((G.deleteEdges S).Reachable a v ∧ (G.deleteEdges S).Reachable u b) := by
  classical
  obtain ⟨w⟩ := hReach
  induction w with
  | nil => exact (hNotReach (Reachable.refl _)).elim
  | @cons x y z hAdj rest ih =>
    by_cases hReachYZ : (G.deleteEdges S).Reachable y z
    · rcases hStep x y hAdj with hOld | hEq
      · exact (hNotReach (hOld.reachable.trans hReachYZ)).elim
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨Reachable.refl _, hReachYZ⟩
        · exact Or.inr ⟨Reachable.refl _, hReachYZ⟩
    · rcases ih hReachYZ with ⟨hyu, hvb⟩ | ⟨hyv, hub⟩
      · rcases hStep x y hAdj with hOld | hEq
        · exact Or.inl ⟨hOld.reachable.trans hyu, hvb⟩
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨Reachable.refl _, hvb⟩
          · exact (hNotReach hvb).elim
      · rcases hStep x y hAdj with hOld | hEq
        · exact Or.inr ⟨hOld.reachable.trans hyv, hub⟩
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hNotReach hub).elim
          · exact Or.inr ⟨Reachable.refl _, hub⟩

omit [DecidableEq Node] in
private theorem join_completed_unique_edge
    {m : Nat} {e1 e2 : Port}
    (h1 : JoinCompletedAt W.toLinks r e1 m)
    (h2 : JoinCompletedAt W.toLinks r e2 m) :
    e1 = e2 := by
  obtain ⟨tag1, u1, tl1, ev1, hd1, _⟩ := h1
  obtain ⟨tag2, u2, tl2, ev2, hd2, _⟩ := h2
  have hAct := congrArg (Option.map Prod.fst) (ev1.symm.trans ev2)
  simp only [Option.map_some] at hAct
  have hTgt : W.target e1 = W.target e2 := (PointToPoint.Action.internal.inj (Option.some.inj hAct)).1
  rw [hTgt] at hd1
  have hRevEq : W.reverse e1 = W.reverse e2 :=
    congrArg Prod.fst (List.cons.inj (hd1.symm.trans hd2)).1
  have hInv := congrArg W.reverse hRevEq
  simpa only [W.reverse_reverse] using hInv

private theorem wave_boundary_frontier_exit_weight_le
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a tag' m_f : Nat} {leaf root_f : Node}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (front : SearchReportFrontier W r a leaf root_f m_f)
    (hRankFront : completedLevels W r front.completedAt (W.source front.nextPort) = tag')
    (hRankEnd : completedLevels W r a (W.source front.nextPort) = tag') :
    ∀ m, front.completedAt ≤ m → m ≤ a →
      ∀ p_m : Port,
        ((CompletedJoinGraph W r m).deleteEdges
          {s(W.source front.nextPort, W.target front.nextPort)}).Reachable
          (W.target front.nextPort) (W.source p_m) →
        ¬ (CompletedJoinGraph W r m).Reachable (W.source p_m) (W.target p_m) →
        W.weight front.nextPort ≤ W.weight p_m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hGe hLe p_m hPath hCross
    have hCertAll : ∀ k < a, BoundaryCertificate W r k :=
      fun k hk => (hEarlier k hk).ext.boundary
    have hJoinCert : ∀ k < a, ∀ e, JoinCompletedAt W.toLinks r e k →
        ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
        CompletedJoinCertificate W r k e := by
      intro k hk e hDone hFresh
      exact (certified_first_physical_connect run distinct onePort hk hDone hFresh forestA hCertAll).some.completedCut
    have hRankAt : ∀ t, front.completedAt ≤ t → t ≤ a →
        completedLevels W r t (W.source front.nextPort) = tag' := by
      intro t ht1 ht2
      have h1 : tag' ≤ completedLevels W r t (W.source front.nextPort) :=
        hRankFront ▸ completedLevels_mono W ht1 _
      have h2 : completedLevels W r t (W.source front.nextPort) ≤ tag' :=
        hRankEnd ▸ completedLevels_mono W ht2 _
      omega
    rcases hGe.eq_or_lt with rfl | hGt
    · -- Base case: `m = front.completedAt`
      have hReachTgt : (CompletedJoinGraph W r front.completedAt).Reachable
          (W.target front.nextPort) (W.source p_m) :=
        hPath.mono (SimpleGraph.deleteEdges_le _)
      have hNotReachTgt : ¬ (CompletedJoinGraph W r front.completedAt).Reachable
          (W.target front.nextPort) (W.target p_m) := fun hR =>
        hCross (hReachTgt.symm.trans hR)
      have hLowTgt : completedLevels W r front.completedAt (W.target front.nextPort) <
          completedLevels W r front.completedAt (W.source front.nextPort) := by
        have hNoInc : completedLevels W r (front.completedAt + 1) (W.source front.nextPort) =
            completedLevels W r front.completedAt (W.source front.nextPort) := by
          rw [hRankAt (front.completedAt + 1) (Nat.le_succ _) front.beforeAnchor, hRankFront]
        -- Use `front.retained_component_has_higher_rank`? Even simpler: `completedLevels_join_same_rank_increases`!
        exact front.retained_component_has_higher_rank
          (start := W.source front.parent) (Reachable.refl _)
          (by rw [← front.owner]; exact hNoInc)
      have hInG : W.graph.Adj (W.source p_m) (W.target p_m) :=
        (W.adjacent_iff _ _).mpr ⟨p_m, rfl, rfl⟩
      rcases front.complete with hFwd | hRev
      · have hCert := hJoinCert front.completedAt front.beforeAnchor front.nextPort hFwd front.fresh
        have hMin := hCert.2 hLowTgt.le
        have hW := hMin.2.2 _ _ hReachTgt hNotReachTgt hInG
        simpa only [W.correct_weight, Sym2.eq_swap] using hW
      · have hFreshRev : ¬ (CompletedJoinGraph W r front.completedAt).Adj
            (W.source (W.reverse front.nextPort)) (W.target (W.reverse front.nextPort)) := by
          rw [W.source_reverse, W.target_reverse]; exact fun hA => front.fresh hA.symm
        have hCert := hJoinCert front.completedAt front.beforeAnchor (W.reverse front.nextPort) hRev hFreshRev
        have hMin := hCert.1 (by rw [W.source_reverse, W.target_reverse]; exact hLowTgt.le)
        have hW := hMin.2.2 _ _ (by rw [W.source_reverse]; exact hReachTgt)
          (by rw [W.source_reverse]; exact hNotReachTgt) hInG
        rw [← W.correct_weight, ← W.correct_weight, W.weight_reverse] at hW
        exact hW
    · -- Inductive step: `front.completedAt < m ≤ a`, write `m = m' + 1`
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hm'Ge : front.completedAt ≤ m' := by omega
      have hm'LtA : m' < a := by omega
      have hCrossM' : ¬ (CompletedJoinGraph W r m').Reachable (W.source p_m) (W.target p_m) :=
        fun hR => hCross (hR.mono (completed_join_graph_mono W (Nat.le_succ m')))
      by_cases hOldPath : ((CompletedJoinGraph W r m').deleteEdges
          {s(W.source front.nextPort, W.target front.nextPort)}).Reachable
          (W.target front.nextPort) (W.source p_m)
      · exact ih m' (Nat.lt_succ_self m') hm'Ge hm'LtA.le p_m hOldPath hCrossM'
      · -- Cleanly extract `e_m`:
        have hExNew' : ∃ e_m, JoinCompletedAt W.toLinks r e_m m' ∧
            s(W.source e_m, W.target e_m) ≠ s(W.source front.nextPort, W.target front.nextPort) ∧
            ¬ (CompletedJoinGraph W r m').Adj (W.source e_m) (W.target e_m) := by
          by_contra hNo
          push Not at hNo
          apply hOldPath
          refine hPath.mono ?_
          intro x y ⟨hAdjS, hNeS⟩
          refine ⟨?_, hNeS⟩
          rcases completed_join_graph_succ_adj hAdjS with hOld | ⟨e_m, hEnds, hDone⟩
          · exact hOld
          · have hSym : s(W.source e_m, W.target e_m) = s(x, y) := by
              rcases hEnds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            have hNeSym : s(x, y) ≠ s(W.source front.nextPort, W.target front.nextPort) :=
              fun hEq => hNeS ⟨hEq, hAdjS.ne⟩
            have hOldEm := hNo e_m hDone (hSym ▸ hNeSym)
            rcases hEnds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hOldEm
            · exact hOldEm.symm
        obtain ⟨e_m, hDoneEm, hNeFront, hFreshEm⟩ := hExNew'
        -- Show `front.completedAt < m'`, because at `front.completedAt` the unique completed edge is `front.nextPort`!
        have hm'GtFront : front.completedAt < m' := by
          rcases hm'Ge.eq_or_lt with hEq | hLt
          · exfalso; subst hEq
            rcases front.complete with hFwd | hRev
            · have hEqE := join_completed_unique_edge hDoneEm hFwd
              subst hEqE; exact hNeFront rfl
            · have hEqE := join_completed_unique_edge hDoneEm hRev
              subst hEqE
              rw [W.source_reverse, W.target_reverse, Sym2.eq_swap] at hNeFront
              exact hNeFront rfl
          · exact hLt
        -- Split `hPath` across `e_m`:
        have hStepSplit : ∀ x y,
            ((CompletedJoinGraph W r (m' + 1)).deleteEdges
              {s(W.source front.nextPort, W.target front.nextPort)}).Adj x y →
            ((CompletedJoinGraph W r m').deleteEdges
              {s(W.source front.nextPort, W.target front.nextPort)}).Adj x y ∨
            s(x, y) = s(W.source e_m, W.target e_m) := by
          intro x y ⟨hAdjS, hNeS⟩
          rcases completed_join_graph_succ_adj hAdjS with hOld | ⟨e2, hEnds2, hDone2⟩
          · exact Or.inl ⟨hOld, hNeS⟩
          · have hEqE := join_completed_unique_edge hDone2 hDoneEm
            subst hEqE
            rcases hEnds2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr rfl
            · exact Or.inr Sym2.eq_swap
        have hSplit := deleteEdges_reachable_step_split hStepSplit hPath hOldPath
        -- Orientation `e_dir` (either `e_m` or `W.reverse e_m`) from `W.target front.nextPort` side to `W.source p_m` side
        have hNotReachEm : ¬ (CompletedJoinGraph W r m').Reachable (W.source e_m) (W.target e_m) := by
          intro hR
          have hCompAcyc : (CompletedJoinGraph W r a).IsAcyclic :=
            forestA.anti (completed_join_graph_le_branch W run a)
          have hAdjA : (CompletedJoinGraph W r a).Adj (W.source e_m) (W.target e_m) :=
            Or.inl ⟨e_m, rfl, rfl, m', hm'LtA, hDoneEm⟩
          have hBridge := SimpleGraph.isBridge_iff.mp
            ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hCompAcyc) hAdjA)
          exact hBridge (hR.mono (completed_graph_le_delete_later_link hm'LtA.le hFreshEm))
        have hFrontInM' : (CompletedJoinGraph W r m').Adj
            (W.source front.nextPort) (W.target front.nextPort) := by
          rcases front.complete with hFwd | hRev
          · exact Or.inl ⟨front.nextPort, rfl, rfl, front.completedAt, hm'GtFront, hFwd⟩
          · exact Or.inr ⟨W.reverse front.nextPort, W.source_reverse _, W.target_reverse _,
              front.completedAt, hm'GtFront, hRev⟩
        have hCertEm := hJoinCert m' hm'LtA e_m hDoneEm hFreshEm
        have hInG : W.graph.Adj (W.source p_m) (W.target p_m) :=
          (W.adjacent_iff _ _).mpr ⟨p_m, rfl, rfl⟩
        rcases hSplit with ⟨hToSrc, hFromTgt⟩ | ⟨hToTgt, hFromSrc⟩
        · -- `e_dir = e_m`: `W.target front.nextPort → W.source e_m` and `W.target e_m → W.source p_m`
          have hReachSrcM' : (CompletedJoinGraph W r m').Reachable
              (W.source front.nextPort) (W.source e_m) :=
            hFrontInM'.reachable.trans (hToSrc.mono (SimpleGraph.deleteEdges_le _))
          have hRankSrcM' : completedLevels W r m' (W.source e_m) = tag' :=
            (completedLevels_eq_of_reachable W hReachSrcM').symm.trans
              (hRankAt m' hm'Ge hm'LtA.le)
          have hRankSrcSucc : completedLevels W r (m' + 1) (W.source e_m) = tag' :=
            (completedLevels_eq_of_reachable W
              (hReachSrcM'.mono (completed_join_graph_mono W (Nat.le_succ m')))).symm.trans
              (hRankAt (m' + 1) (by omega) hLe)
          have hTgtLtSrc : completedLevels W r m' (W.target e_m) <
              completedLevels W r m' (W.source e_m) := by
            by_contra hNotLt
            have hGeRank : completedLevels W r m' (W.source e_m) ≤
                completedLevels W r m' (W.target e_m) := Nat.le_of_not_lt hNotLt
            have hFreshJ := congrFun (completedLevels_at_fresh_join W hDoneEm hFreshEm) (W.source e_m)
            dsimp [joinedLevels, joinedLevel] at hFreshJ
            rw [ite_eq_left (Or.inl (Reachable.refl _))] at hFreshJ
            by_cases hEq : completedLevels W r m' (W.source e_m) =
                completedLevels W r m' (W.target e_m)
            · rw [ite_eq_left hEq] at hFreshJ; omega
            · rw [ite_eq_right hEq] at hFreshJ; omega
          have hMin := hCertEm.2 hTgtLtSrc.le
          have hReachTgtP : (CompletedJoinGraph W r m').Reachable (W.target e_m) (W.source p_m) :=
            hFromTgt.mono (SimpleGraph.deleteEdges_le _)
          have hNotReachTgtP : ¬ (CompletedJoinGraph W r m').Reachable (W.target e_m) (W.target p_m) :=
            fun hR => hCrossM' (hReachTgtP.symm.trans hR)
          have hW1 : W.weight e_m ≤ W.weight p_m := by
            have hW := hMin.2.2 _ _ hReachTgtP hNotReachTgtP hInG
            simpa only [W.correct_weight, Sym2.eq_swap] using hW
          have hW0 : W.weight front.nextPort ≤ W.weight e_m :=
            ih m' (Nat.lt_succ_self m') hm'Ge hm'LtA.le e_m hToSrc hNotReachEm
          exact hW0.trans hW1
        · -- `e_dir = W.reverse e_m`: `W.target front.nextPort → W.target e_m` and `W.source e_m → W.source p_m`
          have hReachTgtM' : (CompletedJoinGraph W r m').Reachable
              (W.source front.nextPort) (W.target e_m) :=
            hFrontInM'.reachable.trans (hToTgt.mono (SimpleGraph.deleteEdges_le _))
          have hRankTgtM' : completedLevels W r m' (W.target e_m) = tag' :=
            (completedLevels_eq_of_reachable W hReachTgtM').symm.trans
              (hRankAt m' hm'Ge hm'LtA.le)
          have hRankTgtSucc : completedLevels W r (m' + 1) (W.target e_m) = tag' :=
            (completedLevels_eq_of_reachable W
              (hReachTgtM'.mono (completed_join_graph_mono W (Nat.le_succ m')))).symm.trans
              (hRankAt (m' + 1) (by omega) hLe)
          have hSrcLtTgt : completedLevels W r m' (W.source e_m) <
              completedLevels W r m' (W.target e_m) := by
            by_contra hNotLt
            have hGeRank : completedLevels W r m' (W.target e_m) ≤
                completedLevels W r m' (W.source e_m) := Nat.le_of_not_lt hNotLt
            have hFreshJ := congrFun (completedLevels_at_fresh_join W hDoneEm hFreshEm) (W.target e_m)
            dsimp [joinedLevels, joinedLevel] at hFreshJ
            rw [ite_eq_left (Or.inr (Reachable.refl _))] at hFreshJ
            by_cases hEq : completedLevels W r m' (W.source e_m) =
                completedLevels W r m' (W.target e_m)
            · rw [ite_eq_left hEq] at hFreshJ; omega
            · rw [ite_eq_right hEq] at hFreshJ; omega
          have hMin := hCertEm.1 hSrcLtTgt.le
          have hReachSrcP : (CompletedJoinGraph W r m').Reachable (W.source e_m) (W.source p_m) :=
            hFromSrc.mono (SimpleGraph.deleteEdges_le _)
          have hNotReachSrcP : ¬ (CompletedJoinGraph W r m').Reachable (W.source e_m) (W.target p_m) :=
            fun hR => hCrossM' (hReachSrcP.symm.trans hR)
          have hW1 : W.weight (W.reverse e_m) ≤ W.weight p_m := by
            have hW := hMin.2.2 _ _ hReachSrcP hNotReachSrcP hInG
            rw [← W.correct_weight, ← W.correct_weight] at hW
            rwa [W.weight_reverse]
          have hW0 : W.weight front.nextPort ≤ W.weight (W.reverse e_m) :=
            ih m' (Nat.lt_succ_self m') hm'Ge hm'LtA.le (W.reverse e_m)
              (by rw [W.source_reverse]; exact hToTgt)
              (by rw [W.source_reverse, W.target_reverse]; exact fun hR => hNotReachEm hR.symm)
          exact hW0.trans hW1

/-- Unconditional elimination of Component 3 Subarm 3B (lighter crossing exit `q`
at a winning `FreshConnectStaging W r e' tag' a`). -/
theorem wave_boundary_staging_lighter_exit_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a tag' : Nat} {e' q : Port}
    (haPos : 0 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFresh : FreshConnectStaging W r e' tag' a)
    (hWin : WinningConnectAt W r e' a)
    (hLevA : (r.stateAt a (.inl (W.source e'))).level = tag')
    (hReachQ : (CompletedJoinGraph W r a).Reachable (W.source e') (W.source q))
    (hOutQ : ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target q))
    (hLtQ : W.weight q < W.weight e') : False := by
  have hRankLe : tag' ≤ completedLevels W r a (W.source e') := by
    rw [← hLevA]
    exact wave_boundary_upper_le_glob run distinct onePort haPos (le_refl a) hEarlier forestA (W.source e')
  have hRankEq : completedLevels W r a (W.source e') = tag' := by
    by_contra hNe
    have hLag : tag' < completedLevels W r a (W.source e') := by omega
    exact wave_boundary_staging_rank_lag_impossible run distinct onePort
      hEarlier forestA hFresh hWin hLevA hLag
  obtain ⟨hTagPos, f, hCoreE', hNoEarlierStg, root, k, hkLeA, hWinner, hRootLev, hRootCore,
      hReachRootE', hWeightLe⟩ :=
    wave_boundary_fresh_staging_chain_package run distinct onePort hEarlier forestA hFresh hWin hLevA
  have hFreshK : FreshWinningPeerReportAt W r k := by
    by_cases hkLt : k < a
    · exact (wave_boundary_trigger_master run distinct onePort hEarlier forestA k hkLt).2.2
    · have hkEq : k = a := by omega
      subst hkEq
      exact (wave_boundary_trigger_at_boundary run distinct onePort hEarlier forestA).2
  have hReachRootQ : (CompletedJoinGraph W r a).Reachable root (W.source q) :=
    hReachRootE'.trans hReachQ
  obtain ⟨trace, hLocS, hPeerS, hCover⟩ :=
    wave_boundary_winning_report_covers_node_or_frontier_le run distinct onePort
      hkLeA hkLeA (le_refl a) hEarlier forestA hWinner hReachRootQ
  -- Extract `bestWeight(k, root) < bestWeight(trace.peerSend, peer)` from `hWinner` and `trace`.
  have hWinsPeer :
      candidateWeight (r.stateAt k (.inl root)).bestWeight <
        candidateWeight (r.stateAt trace.peerSend (.inl (W.source (W.reverse trace.parent)))).bestWeight := by
    obtain ⟨pW, valW, uW, tlW, evW, hdW, _, _, hImpW⟩ := hWinner
    have hTraceHd := trace.head
    rw [trace.owner] at hTraceHd
    have hSamePayload := congrArg Prod.snd (List.cons.inj (hdW.symm.trans hTraceHd)).1
    have hValEq := Packet.report.inj hSamePayload
    have hLt := (improves_iff_lt _ _).1 hImpW
    rw [hValEq, ← (sent_report_has_ready_minimum run trace.peerSent).1] at hLt
    exact hLt
  have hLinkedA : InitiatesUseCompletedLinks W r a :=
    fun z hz => (hEarlier z hz).ext.boundary.completedInitiate
  have hCrossQ : ¬ (CompletedJoinGraph W r a).Reachable (W.source q) (W.target q) :=
    fun hR => hOutQ (hReachQ.trans hR)
  have hPeerSendLeK : trace.peerSend ≤ k :=
    (trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison).le
  have hPeerLev : (r.stateAt trace.peerSend (.inl (W.target trace.parent))).level = tag' := by
    have hEq := (wave_boundary_winning_report_peer_level_core_le run distinct onePort
      hkLeA hEarlier forestA hFreshK trace).1
    rw [trace.owner] at hEq
    exact hEq.trans hRootLev
  -- Helper to contradict a `ReportContribution` of weight `< W.weight e'` to either `(root, k)` or `(peer, trace.peerSend)`.
  have hNoLightContrib : ∀ (w : Nat) (r_tgt : Node) (m_tgt : Nat),
      w < W.weight e' →
      ((r_tgt = root ∧ m_tgt = k) ∨
        (r_tgt = W.target trace.parent ∧ m_tgt = trace.peerSend)) →
      ReportContribution W.toLinks r w r_tgt m_tgt → False := by
    intro w r_tgt m_tgt hwLt hSide hContrib
    have hMin := hContrib.minimum_le run
    have hwLtC : (w : WithTop Nat) < candidateWeight (some (W.weight e')) :=
      WithTop.coe_lt_coe.mpr hwLt
    rcases hSide with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_lt_of_ge (hWeightLe.trans hMin) hwLtC
    · rw [W.source_reverse] at hWinsPeer
      exact not_lt_of_ge ((hWeightLe.trans hWinsPeer.le).trans hMin) hwLtC
  rcases hCover with ⟨b, hbLeK, p_q, hSrcPq, r_tgt, m_tgt, snap, hSide, _, _⟩ |
      ⟨r_tgt, m_tgt, front, hSide, hRepLeK, _, hFrontLevDisj⟩
  · -- Branch 1: `SearchingReportSnapshot` at `b ≤ k` on `W.source q`!
    have hmTgtLe : m_tgt ≤ a := by
      rcases hSide with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hkLeA
      · exact hPeerSendLeK.trans hkLeA
    rcases snap.returned.searching_report_covers_completed_exit run distinct
        snap.sent snap.installed snap.searching hSrcPq.symm hmTgtLe hLinkedA hCrossQ with
      hPend | ⟨_, _, p, _, hWpLeQ, hContrib⟩
    · have hFreshQ : ¬ (CompletedJoinGraph W r a).Adj (W.source q) (W.target q) :=
        fun hAdj => hCrossQ hAdj.reachable
      have hRankQ : completedLevels W r a (W.source q) = tag' :=
        (completedLevels_eq_of_reachable W hReachQ).symm.trans hRankEq
      exact wave_boundary_no_pending_connect_in_same_core run distinct onePort
        (le_refl a) hTagPos hEarlier forestA hLevA hCoreE' hRankEq hNoEarlierStg
        hPend hFreshQ hReachQ hRankQ
    · exact hNoLightContrib (W.weight p) r_tgt m_tgt (lt_of_le_of_lt hWpLeQ hLtQ) hSide hContrib
  · -- Branch 2: `SearchReportFrontier` `front` at `a`!
    have hCompAcyc : (CompletedJoinGraph W r a).IsAcyclic :=
      forestA.anti (completed_join_graph_le_branch W run a)
    have hFrontAdjA : (CompletedJoinGraph W r a).Adj
        (W.source front.nextPort) (W.target front.nextPort) := by
      rcases front.complete with hFwd | hRev
      · exact Or.inl ⟨front.nextPort, rfl, rfl, front.completedAt, front.beforeAnchor, hFwd⟩
      · exact Or.inr ⟨W.reverse front.nextPort, W.source_reverse _, W.target_reverse _,
          front.completedAt, front.beforeAnchor, hRev⟩
    have hLeafAway : ((CompletedJoinGraph W r a).deleteEdges
        {s(W.source front.nextPort, W.target front.nextPort)}).Reachable
        (W.target front.nextPort) (W.source q) := by
      have hParAdj : (CompletedJoinGraph W r a).Adj
          (W.source (W.reverse front.nextPort)) (W.target (W.reverse front.nextPort)) := by
        simpa only [W.source_reverse, W.target_reverse] using hFrontAdjA.symm
      have hAway := front.rest.leaf_on_source_side onePort hCompAcyc hParAdj
      rw [W.source_reverse, W.target_reverse] at hAway
      exact (show s(W.target front.nextPort, W.source front.nextPort) =
        s(W.source front.nextPort, W.target front.nextPort) from Sym2.eq_swap) ▸ hAway
    have hReachFrontSrcA : (CompletedJoinGraph W r a).Reachable
        (W.source e') (W.source front.nextPort) :=
      hReachQ.trans ((hLeafAway.mono (SimpleGraph.deleteEdges_le _)).symm.trans hFrontAdjA.symm.reachable)
    have hRankFrontEnd : completedLevels W r a (W.source front.nextPort) = tag' :=
      (completedLevels_eq_of_reachable W hReachFrontSrcA).symm.trans hRankEq
    have hSnapLev : (r.stateAt front.reportAt (.inl (W.source front.parent))).level = tag' := by
      rcases hFrontLevDisj with hL | hP
      · exact hL.trans hRootLev
      · exact hP.trans hPeerLev
    -- At `inst := front.snapshot.installed.installation`, `inst < front.reportAt ≤ a`,
    -- `level(inst + 1, W.source front.parent) = tag'`, and no `Connect` completes at `inst`
    -- (since `front.snapshot.installed` handles an `Initiate`), so `completedLevels(inst) = completedLevels(inst + 1) ≥ tag'`!
    have hInstLtRep : front.snapshot.installed.installation < front.reportAt :=
      front.snapshot.installed.installedBeforeObservation
    have hInstSuccLeA : front.snapshot.installed.installation + 1 ≤ a := by omega
    have hLevInstSucc : (r.stateAt (front.snapshot.installed.installation + 1)
        (.inl (W.source front.parent))).level = tag' := by
      have hMeta := (metadata_preserved_without_installation run
        (Nat.succ_le_of_lt hInstLtRep) front.snapshot.installed.epoch).2.1
      exact hMeta.symm.trans hSnapLev
    have hNoJoinAtInst : ∀ p, ¬ JoinCompletedAt W.toLinks r p front.snapshot.installed.installation := by
      intro p ⟨tag_p, u_p, tl_p, ev_p, hd_p, _⟩
      obtain ⟨u_i, l_i, f_i, mode_i, tl_i, ev_i, hd_i⟩ := front.snapshot.installed.actual
      have hAct := congrArg (Option.map Prod.fst) (ev_p.symm.trans ev_i)
      simp only [Option.map_some] at hAct
      have hNodeEq : W.target p = W.source front.parent :=
        (PointToPoint.Action.internal.inj (Option.some.inj hAct)).1
      rw [hNodeEq] at hd_p
      have hPkt := congrArg Prod.snd (List.cons.inj (hd_p.symm.trans hd_i)).1
      cases hPkt
    have hGraphUnchangedAtInst :
        CompletedJoinGraph W r (front.snapshot.installed.installation + 1) =
          CompletedJoinGraph W r front.snapshot.installed.installation := by
      ext u v
      constructor
      · intro hAdj
        rcases completed_join_graph_succ_adj hAdj with hOld | ⟨e_j, _, hDone⟩
        · exact hOld
        · exact (hNoJoinAtInst e_j hDone).elim
      · intro hAdj
        exact completed_join_graph_mono W (Nat.le_succ _) hAdj
    have hRankAtInst : completedLevels W r front.snapshot.installed.installation
        (W.source front.nextPort) = completedLevels W r (front.snapshot.installed.installation + 1)
        (W.source front.nextPort) := by
      have hEq := congrFun (completedLevels_at_unchanged_graph W hGraphUnchangedAtInst)
        (W.source front.nextPort)
      exact hEq.symm
    have hRankFrontStart : completedLevels W r front.completedAt (W.source front.nextPort) = tag' := by
      have hGeTag : tag' ≤ completedLevels W r front.completedAt (W.source front.nextPort) := by
        have hUp : tag' ≤ completedLevels W r (front.snapshot.installed.installation + 1)
            (W.source front.nextPort) := by
          rw [front.owner, ← hLevInstSucc]
          exact wave_boundary_upper_le_glob run distinct onePort haPos hInstSuccLeA hEarlier forestA _
        rw [← hRankAtInst] at hUp
        exact hUp.trans (completedLevels_mono W front.notInInitialCut _)
      have hLeTag : completedLevels W r front.completedAt (W.source front.nextPort) ≤ tag' :=
        hRankFrontEnd ▸ completedLevels_mono W front.beforeAnchor.le _
      omega
    -- By `wave_boundary_frontier_exit_weight_le`, `W.weight front.nextPort ≤ W.weight q < W.weight e'`!
    have hFrontWeightLeQ : W.weight front.nextPort ≤ W.weight q :=
      wave_boundary_frontier_exit_weight_le run distinct onePort hEarlier forestA
        front hRankFrontStart hRankFrontEnd a front.beforeAnchor.le (le_refl a) q hLeafAway hCrossQ
    have hFrontWeightLt : W.weight front.nextPort < W.weight e' :=
      lt_of_le_of_lt hFrontWeightLeQ hLtQ
    -- Prove `front.reportAt < front.completedAt` using `front.late_remote_or_rank_lag`!
    have hCountsRep : ∀ j < front.reportAt, ProbeMessageInvariant W.toLinks (r.stateAt j) :=
      fun j hj => (hEarlier j (lt_of_lt_of_le hj (hRepLeK.trans hkLeA))).ext.boundary.counts
    have hOrigRep : ∀ actor j, j < front.reportAt → ChildReportDebit r actor j →
        Nonempty (CountedDebitOrigin W.toLinks r actor j) :=
      fun actor j hj hD => (hEarlier j (lt_of_lt_of_le hj (hRepLeK.trans hkLeA))).ext.boundary.origins actor hD
    have hLowTgt : completedLevels W r front.completedAt (W.target front.nextPort) <
        completedLevels W r front.completedAt (W.source front.nextPort) := by
      have hNoInc : completedLevels W r (front.completedAt + 1) (W.source front.nextPort) =
          completedLevels W r front.completedAt (W.source front.nextPort) := by
        have h1 : tag' ≤ completedLevels W r (front.completedAt + 1) (W.source front.nextPort) :=
          hRankFrontStart ▸ completedLevels_mono W (Nat.le_succ _) _
        have h2 : completedLevels W r (front.completedAt + 1) (W.source front.nextPort) ≤ tag' :=
          hRankFrontEnd ▸ completedLevels_mono W front.beforeAnchor _
        omega
      exact front.retained_component_has_higher_rank
        (start := W.source front.parent) (Reachable.refl _)
        (by rw [← front.owner]; exact hNoInc)
    have hCertAll : ∀ j < a, BoundaryCertificate W r j :=
      fun j hj => (hEarlier j hj).ext.boundary
    have hPrevCert : ∀ j < front.completedAt, ∀ p, JoinCompletedAt W.toLinks r p j →
        ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
        CompletedJoinCertificate W r j p :=
      fun j hj p hD hFr =>
        (certified_first_physical_connect run distinct onePort (hj.trans front.beforeAnchor)
          hD hFr forestA hCertAll).some.completedCut
    have hSuppRev : ∀ j < front.completedAt, ∀ tag t,
        r.events.get? j = some (.send (W.reverse front.nextPort) (.connect tag), t) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j)
          (W.target front.nextPort) (W.source front.nextPort) ∧
          tag = completedLevels W r j (W.target front.nextPort) := by
      intro j hj tag t evS
      obtain ⟨st, hstLtJ, act, u, evSt, hAbsSt, hWindow⟩ :=
        sent_connect_has_staging_snapshot run evS
      have hQueSt : (W.reverse front.nextPort, Packet.connect tag) ∈
          (u (.inl (W.source (W.reverse front.nextPort)))).outbox := by
        have hStNext : r.stateAt (st + 1) = u := by simp only [Path.stateAt, evSt]
        rw [← hStNext]
        exact (hWindow (st + 1) (Nat.lt_succ_self st) (Nat.succ_le_of_lt hstLtJ)).1
      have hFreshRevJ : ¬ (CompletedJoinGraph W r j).Adj
          (W.source (W.reverse front.nextPort)) (W.target (W.reverse front.nextPort)) := by
        rw [W.source_reverse, W.target_reverse]
        exact fun hAdj => front.fresh (completed_join_graph_mono W hj.le hAdj).symm
      have hFreshRevSt : ¬ (CompletedJoinGraph W r st).Adj
          (W.source (W.reverse front.nextPort)) (W.target (W.reverse front.nextPort)) :=
        fun hAdj => hFreshRevJ (completed_join_graph_mono W hstLtJ.le hAdj)
      have hStCert := (hEarlier st (hstLtJ.trans (hj.trans front.beforeAnchor))).ext.boundary.staging
        (W.reverse front.nextPort) tag ⟨act, u, evSt, hAbsSt, hQueSt, hFreshRevSt⟩
      have hRet := pending_minimum_and_level_survive_certified_interval W distinct hstLtJ.le
        hStCert.1 hFreshRevJ (fun k _ hkJ => hPrevCert k (hkJ.trans hj))
      simpa only [W.source_reverse, W.target_reverse] using
        And.intro hRet.1 (hStCert.2.trans hRet.2.symm)
    have hRepLtComp : front.reportAt < front.completedAt := by
      rcases front.late_remote_or_rank_lag run hCountsRep hOrigRep distinct hLowTgt hSuppRev hPrevCert with
        hLate | hRemote | hLag
      · exact hLate
      · exfalso
        exact wave_boundary_join_completed_no_same_core run distinct onePort
          front.beforeAnchor hTagPos hEarlier forestA hLevA hCoreE' hRankEq hNoEarlierStg
          hRemote front.fresh hReachFrontSrcA hRankFrontStart
      · exfalso
        have hInstLtComp : front.snapshot.installed.installation < front.completedAt := by
          rcases front.notInInitialCut.eq_or_lt with hEq | hLt
          · exfalso
            rcases front.complete with hFwd | hRev
            · exact hNoJoinAtInst front.nextPort (hEq ▸ hFwd)
            · exact hNoJoinAtInst (W.reverse front.nextPort) (hEq ▸ hRev)
          · exact hLt
        have hMonoLev : tag' ≤ (r.stateAt front.completedAt (.inl (W.source front.nextPort))).level := by
          rw [front.owner, ← hLevInstSucc]
          exact level_mono_le_glob run _ hEarlier (Nat.succ_le_of_lt hInstLtComp) front.beforeAnchor.le
        omega
    -- Now `front.late_link_was_pending_or_reported` finishes immediately!
    have hLinkedRep : InitiatesUseCompletedLinks W r front.reportAt :=
      fun z hz => (hEarlier z (lt_of_lt_of_le hz (hRepLeK.trans hkLeA))).ext.boundary.completedInitiate
    rcases front.late_link_was_pending_or_reported run distinct hRepLtComp forestA hLinkedRep with
      hPend | ⟨_, _, g, _, hWgLeFront, hContrib⟩
    · have hFreshRep : ¬ (CompletedJoinGraph W r front.reportAt).Adj
          (W.source front.nextPort) (W.target front.nextPort) :=
        fun hAdj => front.fresh (completed_join_graph_mono W hRepLtComp.le hAdj)
      have hRankRep : completedLevels W r front.reportAt (W.source front.nextPort) = tag' := by
        have hGe : tag' ≤ completedLevels W r front.reportAt (W.source front.nextPort) := by
          rw [front.owner, ← hSnapLev]
          exact wave_boundary_upper_le_glob run distinct onePort haPos (hRepLeK.trans hkLeA) hEarlier forestA _
        have hLe : completedLevels W r front.reportAt (W.source front.nextPort) ≤ tag' :=
          hRankFrontStart ▸ completedLevels_mono W hRepLtComp.le _
        omega
      exact wave_boundary_no_pending_connect_in_same_core run distinct onePort
        (hRepLeK.trans hkLeA) hTagPos hEarlier forestA hLevA hCoreE' hRankEq hNoEarlierStg
        hPend hFreshRep hReachFrontSrcA hRankRep
    · exact hNoLightContrib (W.weight g) r_tgt m_tgt
        (lt_of_le_of_lt hWgLeFront hFrontWeightLt) hSide hContrib

/-- **Global `WaveBoundaryCertificate`**: holds at every step `n : Nat` of every
initialized asynchronous GHS execution on a finite graph with distinct edge weights
and at most one port per ordered pair of nodes. -/
theorem wave_boundary_certificate_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ n, WaveBoundaryCertificate W r n := by
  intro n
  by_contra hFails
  obtain ⟨a, haPos, _, hEarlier, hBranchLe, e', tag', hFresh, hWin, hLevA, hArm⟩ :=
    first_wave_boundary_failure_v8 run minimum distinct onePort hFails
  have forestA : (BranchGraph W (r.stateAt a)).IsAcyclic :=
    minimum.1.2.2.anti hBranchLe
  rcases hArm with hLag | ⟨_, _, ⟨q, hReachQ, hOutQ, hLtQ⟩, _⟩
  · exact wave_boundary_staging_rank_lag_impossible run distinct onePort
      hEarlier forestA hFresh hWin hLevA hLag
  · exact wave_boundary_staging_lighter_exit_impossible run distinct onePort
      haPos hEarlier forestA hFresh hWin hLevA hReachQ hOutQ hLtQ

/-- **Global Asynchronous GHS MST Safety (`BranchGraph ≤ T`)**: at every step `n : Nat`
of every initialized asynchronous GHS execution on a finite graph with distinct edge
weights and at most one port per ordered pair of nodes, the branch graph is a subgraph
of the unique minimum spanning tree `T`. -/
theorem branch_graph_le_mst_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ n, BranchGraph W (r.stateAt n) ≤ T := by
  intro n
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  exact branch_graph_le_minimum_tree_of_certified_staging run minimum distinct
    (fun b _ e tag act st ev absent queued fresh =>
      ((hCert b).ext.boundary.staging e tag ⟨act, st, ev, absent, queued, fresh⟩).1)


end DistributedAlgorithms.GHS.Protocol


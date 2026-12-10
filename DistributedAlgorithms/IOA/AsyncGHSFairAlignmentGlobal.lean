import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentMaster
import DistributedAlgorithms.IOA.AsyncGHSRejectedConnectQuietReduction
import DistributedAlgorithms.IOA.AsyncGHSQuietMinimumProbe
import DistributedAlgorithms.IOA.AsyncGHSConnectFair
import DistributedAlgorithms.IOA.AsyncGHSConnectCompletion
import DistributedAlgorithms.IOA.AsyncGHSGlobalCorollaries
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStagingChain
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryConnectNoExit
import DistributedAlgorithms.IOA.AsyncGHSHaltGlobal

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If `CompletedJoinGraph W r j` connects `W.source e` and `W.target e` while
`BranchGraph W (r.stateAt j)` is acyclic and has edge `e`, then `e` is already
adjacent in `CompletedJoinGraph W r j`. -/
private theorem completed_adj_of_reachable_and_branch_acyclic
    (run : r.IsExecution (network W.toLinks)) {j : Nat} {e : Port}
    (hForest : (BranchGraph W (r.stateAt j)).IsAcyclic)
    (hBr : (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e))
    (hReach : (CompletedJoinGraph W r j).Reachable (W.target e) (W.source e)) :
    (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) := by
  by_contra hNotAdj
  have hLeBr := completed_join_graph_le_branch W run j
  obtain ⟨walk⟩ := hReach
  let hWalkBr : (BranchGraph W (r.stateAt j)).Walk (W.target e) (W.source e) :=
    walk.map (SimpleGraph.Hom.ofLE hLeBr)
  have hNotIn : s(W.source e, W.target e) ∉ hWalkBr.edges := by
    intro hIn
    dsimp only [hWalkBr] at hIn
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hIn
    rcases hIn with ⟨ed, hEdMem, hEdEq⟩
    have hEdEq' : ed = s(W.source e, W.target e) := by
      simpa using hEdEq
    subst hEdEq'
    exact hNotAdj (walk.adj_of_mem_edges hEdMem)
  let hPath := hWalkBr.toPath
  have hNotInP : s(W.source e, W.target e) ∉ hPath.1.edges := by
    intro hIn
    exact hNotIn (SimpleGraph.Walk.edges_toPath_subset_edges hWalkBr hIn)
  have hCyc : (SimpleGraph.Walk.cons hBr hPath.1).IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hNotInP, hPath.2.isTrail.edges_nodup⟩
    · simp
    · simp [hPath.2.support_nodup]
  exact hForest _ hCyc

/-- A node cannot stage `(e, .connect l)` at step `q` while `status e = .rejected`. -/
theorem wave_boundary_not_rejected_at_connect_staging [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e : Port} {l q : Nat} {a : Action Node Port} {u : Config Node Port}
    (evQ : r.events.get? q = some (a, u))
    (absent : (e, Packet.connect l) ∉ (r.stateAt q (.inl (W.source e))).outbox)
    (hStaged : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox)
    (hRej : (r.stateAt q (.inl (W.source e))).status e = .rejected) :
    False := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic :=
    fun k => minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort k)
  have hLinked : ∀ k, InitiatesUseCompletedLinks W r k := fun k b _ p lp fp mp tp hEv =>
    (hCert b).ext.boundary.completedInitiate p lp fp mp tp hEv
  have hNotAdjQ : ¬ (CompletedJoinGraph W r q).Adj (W.source e) (W.target e) := by
    intro hAdjQ
    classical
    have hEx : ∃ k, (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) := ⟨q, hAdjQ⟩
    let k0 := Nat.find hEx
    have hk0Adj : (CompletedJoinGraph W r k0).Adj (W.source e) (W.target e) := Nat.find_spec hEx
    have hk0Le : k0 ≤ q := Nat.find_min' hEx hAdjQ
    have hk0Pos : 0 < k0 := by
      cases hk0 : k0 with
      | zero =>
        rw [hk0] at hk0Adj
        rcases hk0Adj with ⟨_, _, _, c, hc, _⟩ | ⟨_, _, _, c, hc, _⟩ <;> omega
      | succ _ => exact Nat.succ_pos _
    let c := k0 - 1
    have hcSucc : c + 1 = k0 := Nat.sub_add_cancel hk0Pos
    have hcLtQ : c < q := by omega
    have hNotAdjC : ¬ (CompletedJoinGraph W r c).Adj (W.source e) (W.target e) :=
      Nat.find_min hEx (by omega : c < k0)
    have hAdjC1 : (CompletedJoinGraph W r (c + 1)).Adj (W.source e) (W.target e) := hcSucc ▸ hk0Adj
    rcases hAdjC1 with ⟨p1, hsp1, htp1, c1, hc1Lt, hJoin1⟩ | ⟨p1, hsp1, htp1, c1, hc1Lt, hJoin1⟩
    · have hp1Eq : p1 = e := onePort hsp1 htp1
      subst p1
      have hBr1 : HasBranch (r.stateAt c1) (W.source e) e := hJoin1.sender_branch run
      have hBrQ : (r.stateAt q (.inl (W.source e))).status e = .branch :=
        branch_persists run.2 (by omega) hBr1
      rw [hBrQ] at hRej; cases hRej
    · have hp1Eq : p1 = W.reverse e :=
        onePort (hsp1.trans (W.source_reverse e).symm) (htp1.trans (W.target_reverse e).symm)
      subst p1
      have hc1Eq : c1 = c := by
        by_contra hNe
        have hc1LtC : c1 < c := by omega
        exact hNotAdjC (Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, c1, hc1LtC, hJoin1⟩)
      subst hc1Eq
      -- At `c`, `W.source e` completes `(e, .connect tag)` while `W.target e` has `HasBranch c (W.target e) (W.reverse e)`.
      have hBrRev : HasBranch (r.stateAt c) (W.target e) (W.reverse e) := by
        simpa only [W.source_reverse] using hJoin1.sender_branch run
      obtain ⟨tag, afterC, tailC, evC, headC, doneC⟩ := hJoin1
      rw [W.target_reverse] at evC
      rw [W.target_reverse, W.reverse_reverse] at headC doneC
      have hRejC : (r.stateAt c (.inl (W.source e))).status e = .rejected := by
        cases hStC : (r.stateAt c (.inl (W.source e))).status e with
        | rejected => rfl
        | branch =>
          have hBrQ := branch_persists run.2 hcLtQ.le hStC
          rw [hBrQ] at hRej; cases hRej
        | basic =>
          -- If `status = .basic` at `c`, either `tag < woken.level` (then `select` sets `.branch` at `c + 1`),
          -- or `woken.status e ≠ .basic` (meaning `wake` set `.branch` at `c + 1`). Either way `status = .branch` at `c + 1 ≤ q`!
          exfalso
          have hPostC : r.stateAt (c + 1) = afterC := by simp only [Path.stateAt, evC]
          have hEffC := service_head_effect run.2 evC headC
          have hBrC1 : (r.stateAt (c + 1) (.inl (W.source e))).status e = .branch := by
            let sC : State Port := {r.stateAt c (.inl (W.source e)) with inbox := tailC}
            change (r.stateAt (c + 1) (.inl (W.source e))).status e = .branch
            rw [hPostC, hEffC]
            change (dispatch (W.incident (W.source e)) W.weight sC e (.connect tag)).status e = .branch
            unfold dispatch receiveConnect
            dsimp only
            by_cases hAbs : tag < (wake (W.incident (W.source e)) W.weight sC).level
            · rw [ite_eq_left hAbs]
              cases (wake (W.incident (W.source e)) W.weight sC).core with
              | none => simp [select]
              | some _ => split_ifs <;> simp [emit, select]
            · rw [ite_eq_right hAbs]
              have hNb : (wake (W.incident (W.source e)) W.weight sC).status e ≠ .basic :=
                doneC.resolve_left hAbs
              rw [ite_eq_right hNb]
              have hSleep : sC.phase = .asleep := by
                by_contra hAw
                have hEqW : wake (W.incident (W.source e)) W.weight sC = sC := by
                  unfold wake; simp [hAw]
                rw [hEqW] at hNb; exact hNb hStC
              change (wake (W.incident (W.source e)) W.weight sC).status e = .branch
              unfold wake at hNb ⊢
              rw [ite_eq_left hSleep] at hNb ⊢
              cases hLst : least W.weight (W.incident (W.source e)) with
              | none => rw [hLst] at hNb; exact (hNb hStC).elim
              | some q0 =>
                rw [hLst] at hNb
                simp only [emit, select, Function.update_apply] at hNb ⊢
                split_ifs at hNb ⊢ with hq
                · rfl
                · exact (hNb hStC).elim
          have hBrQ := branch_persists run.2 (Nat.succ_le_of_lt hcLtQ) hBrC1
          rw [hBrQ] at hRej; cases hRej
      have hReachC := rejected_port_endpoints_completed_connected run distinct (hLinked c) hRejC
      have hAdjBr : (BranchGraph W (r.stateAt c)).Adj (W.source e) (W.target e) :=
        Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, hBrRev⟩
      exact hNotAdjC (completed_adj_of_reachable_and_branch_acyclic run (hForest c) hAdjBr hReachC.symm)
  have hReachQ := rejected_port_endpoints_completed_connected run distinct (hLinked q) hRej
  have hFreshQ : FreshConnectStaging W r e l q := ⟨a, u, evQ, absent, hStaged, hNotAdjQ⟩
  have hExitQ := ((hCert q).ext.boundary.staging e l hFreshQ).1
  exact hExitQ.2.1 hReachQ

/-- Under `WaveBoundaryCertificate`, any physical `(e, .connect l)` sent at
`cSend ≤ n` satisfies `l ≤ level(n, W.target e)`. -/
theorem wave_boundary_sent_connect_level_le_target [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e l cSend n t}
    (sent : r.events.get? cSend = some (.send e (.connect l), t))
    (hle : cSend ≤ n) :
    l ≤ (r.stateAt n (.inl (W.target e))).level := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  obtain ⟨q, hqc, a, u, evQ, absent, window⟩ := sent_connect_has_staging_snapshot run sent
  have hpostQ : r.stateAt (q + 1) = u := by simp only [Path.stateAt, evQ]
  have hStaged : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox :=
    hpostQ ▸ (window (q + 1) (Nat.lt_succ_self q) hqc).1
  cases hSt : (r.stateAt q (.inl (W.source e))).status e with
  | basic =>
    rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
      (Nat.le_trans (Nat.le_of_lt hqc) hle) evQ absent hStaged hSt
      (fun k _ => (hCert k).ext.boundary.counts)
      (fun k _ => (hCert k).ext.quietWave) with hLe | ⟨_, _, _, d, _, _, hDrop⟩
    · exact hLe
    · exact (Nat.not_lt_of_ge (hNoDrop d (W.target e)) hDrop).elim
  | branch =>
    rcases actual_connect_generation run evQ absent hStaged with ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
    · have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
      rw [hBasic] at hSt; cases hSt
    · cases hCause with
      | wakingConnect hWake | wakingTest hWake =>
        have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
        rw [hBasic] at hSt; cases hSt
      | parentReport hRoute | changeRoot hRoute =>
        exact (hRoute.2.1 hSt).elim
  | rejected =>
    exact (wave_boundary_not_rejected_at_connect_staging run minimum distinct onePort
      evQ absent hStaged hSt).elim

/-- If `W.source e` sends `(e, .connect l)` at `cSend` and `W.reverse e`
completes a join at `c < cSend`, then `c` must equal the staging step `q` of
`(e, .connect l)` and `W.source e` must have been asleep at `c` (`l = 0`),
queuing `(e, .initiate 1 (W.weight e) .searching)` at `c + 1`. -/
private theorem connect_send_after_reverse_join_queues_level_one [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e l cSend c t}
    (sent : r.events.get? cSend = some (.send e (.connect l), t))
    (hcLt : c < cSend)
    (hJoinRev : JoinCompletedAt W.toLinks r (W.reverse e) c) :
    l = 0 ∧ (e, Packet.initiate 1 (W.weight e) .searching) ∈
      (r.stateAt (c + 1) (.inl (W.source e))).outbox := by
  obtain ⟨q, hqc, a, u, evQ, absent, window⟩ := sent_connect_has_staging_snapshot run sent
  have hpostQ : r.stateAt (q + 1) = u := by simp only [Path.stateAt, evQ]
  have hStaged : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox :=
    hpostQ ▸ (window (q + 1) (Nat.lt_succ_self q) hqc).1
  obtain ⟨tag, afterC, tailC, evC, headC, doneC⟩ := hJoinRev
  rw [W.target_reverse] at evC
  rw [W.target_reverse, W.reverse_reverse] at headC doneC
  have hNotGt : ¬ q < c := by
    intro hqLtC
    have hMemC : (e, Packet.connect l) ∈ (r.stateAt c (.inl (W.source e))).outbox :=
      (window c hqLtC hcLt.le).1
    have hPart := (run.2 c _ _ evC).2 (.inl (W.source e))
    have hLocal : localStep W.toLinks (W.source e) (r.stateAt c (.inl (W.source e)))
        (.internal (W.source e) ()) (afterC (.inl (W.source e))) := by
      unfold Participates at hPart
      split at hPart
      · next hAbsR =>
        exfalso; revert hAbsR
        simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
      · exact hPart
    have hEmptyC : (r.stateAt c (.inl (W.source e))).outbox = [] := hLocal.2.2.2.2.1
    rw [hEmptyC] at hMemC; cases hMemC
  have hNotLt : ¬ c < q := by
    intro hcLtQ
    have hNbC1 : (r.stateAt (c + 1) (.inl (W.source e))).status e ≠ .basic := by
      have hPostC : r.stateAt (c + 1) = afterC := by simp only [Path.stateAt, evC]
      have hEffC := service_head_effect run.2 evC headC
      let sC : State Port := {r.stateAt c (.inl (W.source e)) with inbox := tailC}
      rw [hPostC, hEffC]
      change (dispatch (W.incident (W.source e)) W.weight sC e (.connect tag)).status e ≠ .basic
      unfold dispatch receiveConnect; dsimp only
      by_cases hAbs : tag < (wake (W.incident (W.source e)) W.weight sC).level
      · rw [ite_eq_left hAbs]
        cases (wake (W.incident (W.source e)) W.weight sC).core with
        | none => simp [select]
        | some _ => split_ifs <;> simp [emit, select]
      · rw [ite_eq_right hAbs]
        have hNb : (wake (W.incident (W.source e)) W.weight sC).status e ≠ .basic :=
          doneC.resolve_left hAbs
        rw [ite_eq_right hNb]
        exact hNb
    have hNbQ : (r.stateAt q (.inl (W.source e))).status e ≠ .basic := by
      have hStep : ∀ k, c + 1 ≤ k → (r.stateAt k (.inl (W.source e))).status e ≠ .basic := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hNbC1
        | succ m _ ih =>
          cases hEvM : r.events.get? m with
          | none => simp [Path.stateAt, hEvM]; exact ih
          | some ap =>
            rcases ap with ⟨actM, uM⟩
            have hPostM : r.stateAt (m + 1) = uM := by simp [Path.stateAt, hEvM]
            rw [hPostM]
            have hPartM := (run.2 m actM uM hEvM).2 (.inl (W.source e))
            unfold Participates at hPartM
            split at hPartM
            · rw [hPartM]; exact ih
            · exact (local_step_keeps_marks hPartM).nonbasic e ih
      exact hStep q (Nat.succ_le_of_lt hcLtQ)
    cases hStQ : (r.stateAt q (.inl (W.source e))).status e with
    | basic => exact hNbQ hStQ
    | branch =>
      rcases actual_connect_generation run evQ absent hStaged with ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
      · have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
        rw [hBasic] at hStQ; cases hStQ
      · cases hCause with
        | wakingConnect hWake | wakingTest hWake =>
          have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
          rw [hBasic] at hStQ; cases hStQ
        | parentReport hRoute | changeRoot hRoute =>
          exact hRoute.2.1 hStQ
    | rejected =>
      exact wave_boundary_not_rejected_at_connect_staging run minimum distinct onePort
        evQ absent hStaged hStQ
  have hEqCQ : c = q := by omega
  subst hEqCQ
  have hLev0 : (r.stateAt c (.inl (W.source e))).level = 0 ∧
      (r.stateAt c (.inl (W.source e))).phase = .asleep := by
    rcases actual_connect_generation run evQ absent hStaged with ⟨hEvW, _⟩ | ⟨p_in, m_in, tl_in, hEvI, hHeadI, hCause⟩
    · rw [evC] at evQ
      have hA := (Prod.mk.inj (Option.some.inj evQ)).1
      rw [hEvW] at hA; cases hA
    · cases hCause with
      | wakingConnect hWake | wakingTest hWake =>
        exact ⟨coreless_level_invariant.stateAt run c (W.source e)
          (sleeping_core_invariant.stateAt run c (W.source e) hWake.1), hWake.1⟩
      | parentReport _ | changeRoot _ =>
        rw [headC] at hHeadI
        cases (Prod.mk.inj (List.cons.inj hHeadI).1).2
  have hWakeLev : (wake (W.incident (W.source e)) W.weight
      {r.stateAt c (.inl (W.source e)) with inbox := tailC}).level = 0 := by
    have h := wake_keeps_level_of_sleep_zero
      (ports := W.incident (W.source e)) (w := W.weight)
      (s := {r.stateAt c (.inl (W.source e)) with inbox := tailC})
      (fun _ => hLev0.1)
    exact h.trans hLev0.1
  have hLZero : l = 0 := by
    have h1 := (window (c + 1) (Nat.lt_succ_self c) hqc).2.2.1
    have hPostC : r.stateAt (c + 1) = afterC := by simp only [Path.stateAt, evC]
    have hEffC := service_head_effect run.2 evC headC
    have hLevPost : (r.stateAt (c + 1) (.inl (W.source e))).level = 0 := by
      let sC : State Port := {r.stateAt c (.inl (W.source e)) with inbox := tailC}
      rw [hPostC, hEffC]
      change (dispatch (W.incident (W.source e)) W.weight sC e (.connect tag)).level = 0
      unfold dispatch receiveConnect
      dsimp only
      have hNotLt0 : ¬ tag < (wake (W.incident (W.source e)) W.weight sC).level := by
        rw [hWakeLev]; omega
      rw [ite_eq_right hNotLt0]
      by_cases hB : (wake (W.incident (W.source e)) W.weight sC).status e = .basic
      · rw [ite_eq_left hB]; exact hWakeLev
      · rw [ite_eq_right hB]; exact hWakeLev
    omega
  have hNotLtTag : ¬ tag < (wake (W.incident (W.source e)) W.weight
      {r.stateAt c (.inl (W.source e)) with inbox := tailC}).level := by omega
  have hNonBasic : (wake (W.incident (W.source e)) W.weight
      {r.stateAt c (.inl (W.source e)) with inbox := tailC}).status e ≠ .basic := by
    rcases doneC with hAbs | hNb
    · exact (hNotLtTag hAbs).elim
    · exact hNb
  refine ⟨hLZero, ?_⟩
  have hPostC : r.stateAt (c + 1) = afterC := by simp only [Path.stateAt, evC]
  have hEffC := service_head_effect run.2 evC headC
  rw [hPostC, hEffC]
  unfold dispatch receiveConnect
  dsimp only
  rw [ite_eq_right hNotLtTag, ite_eq_right hNonBasic, hWakeLev]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Unconditional fair level alignment for non-halted asynchronous GHS
executions on finite graphs with an MST, distinct weights, and one port per
ordered pair. -/
theorem fair_alignment_of_no_halt_global
    [Fintype Node] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j x, (r.stateAt j (.inl x)).stopped = false)
    (woken : ∀ x, ∃ wk, (r.stateAt wk (.inl x)).phase ≠ .asleep)
    (noHalt : ∀ k x, (r.stateAt k (.inl x)).phase ≠ .halted) :
    ∃ a, ∀ k ≥ a, ∀ x, (r.stateAt k (.inl x)).level = completedLevels W r k x := by
  have run := fair.1
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hForest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic :=
    fun k => minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort k)
  have hLinked : ∀ k, InitiatesUseCompletedLinks W r k := fun k b _ p lp fp mp tp hEv =>
    (hCert b).ext.boundary.completedInitiate p lp fp mp tp hEv
  have hUpper : ∀ k x, (r.stateAt k (.inl x)).level ≤ completedLevels W r k x :=
    fun k x => (hCert k).ext.boundary.upper x
  have hNoDropMono : ∀ {m n} x, m ≤ n →
      (r.stateAt m (.inl x)).level ≤ (r.stateAt n (.inl x)).level := by
    intro m n x hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (hNoDrop k x)
  by_contra hNotAligned
  obtain ⟨stab1, hStab1⟩ := completed_levels_and_graph_eventually_stabilize run hForest
  obtain ⟨stab2, hStab2⟩ := installed_levels_eventually_stabilize run hForest hUpper hNoDrop
  let stab := max stab1 stab2
  have hStabComp : ∀ k ≥ stab, ∀ x, completedLevels W r k x = completedLevels W r stab x := by
    intro k hk x
    have h1 := (hStab1 k (le_trans (le_max_left _ _) hk)).1 x
    have h2 := (hStab1 stab (le_max_left _ _)).1 x
    omega
  have hStabInst : ∀ k ≥ stab, ∀ x, (r.stateAt k (.inl x)).level = (r.stateAt stab (.inl x)).level := by
    intro k hk x
    have h1 := hStab2 k (le_trans (le_max_right _ _) hk) x
    have h2 := hStab2 stab (le_max_right _ _) x
    omega
  have hLagExists : ∃ i, (r.stateAt stab (.inl i)).level < completedLevels W r stab i := by
    by_contra hAllEq
    apply hNotAligned
    refine ⟨stab, fun k hk x => ?_⟩
    rw [hStabInst k hk x, hStabComp k hk x]
    have hGe : completedLevels W r stab x ≤ (r.stateAt stab (.inl x)).level :=
      Nat.le_of_not_lt (fun h => hAllEq ⟨x, h⟩)
    exact le_antisymm (hUpper stab x) hGe
  obtain ⟨i, hiLag⟩ := hLagExists
  let L := completedLevels W r stab i
  have posL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hiLag
  have hBelowI : ∀ t, (r.stateAt t (.inl i)).level < L := by
    intro t
    by_cases ht : t ≤ stab
    · exact Nat.lt_of_le_of_lt (hNoDropMono i ht) hiLag
    · have hge : stab ≤ t := Nat.le_of_not_ge ht
      rw [hStabInst t hge i]
      exact hiLag
  obtain ⟨core, stage, stageLt, origin, reachI⟩ :=
    positive_completed_rank_has_origin stab i posL
  by_cases hReachCore : ∃ t, L ≤ (r.stateAt t (.inl (W.source core))).level
  · -- Walk in `CompletedJoinGraph W r stab` from `W.source core` to `i`.
    obtain ⟨walkCoreI⟩ := reachI.symm
    obtain ⟨a, b, hReachA, hBelowB, hAdjAB⟩ :=
      completed_join_walk_level_boundary walkCoreI hReachCore hBelowI
    rcases hAdjAB with ⟨e, hsrc, htgt, comp, _, joined⟩ | ⟨e, hsrc, htgt, comp, _, joined⟩
    · -- Forward edge: `W.source e = a`, `W.target e = b`, `JoinCompletedAt W.toLinks r e comp`.
      subst hsrc; subst htgt
      obtain ⟨t0, L', hLL', hlt0, hlev1, hcases⟩ :=
        fair_completed_forward_join_below_level_cases fair posL
          (fun m => live m (W.source e)) (fun m => live m (W.target e))
          (woken (W.target e)) (fun m => noHalt m (W.target e))
          (fun k => hNoDrop k (W.source e)) hReachA hBelowB joined
      rcases hcases with
        ⟨f, mode, after0, tail0, ev0, head0⟩ |
        ⟨cSend, tag, afterC, tailC, _, hcLtComp, hLleTag, _, headC, hWakeLt, _⟩
      · -- Subcase 2a: `W.source e` installs `(e, .initiate L' f mode)` at `t0`.
        obtain ⟨d0, d0LtT0, _, _, _, recEv0⟩ := inbox_head_occurrence_has_delivery W.toLinks run head0
        obtain ⟨sendAt, sendLtD0, afterS, sentEv, _⟩ := receive_has_wire_occurrence run recEv0
        have sendLtT0 : sendAt < t0 := sendLtD0.trans d0LtT0
        obtain ⟨j, jLtSend, uJ, evJ, hwinJ, casesInit⟩ := sent_initiate_handler_cases_with_branch run sentEv
        have hsrcRev : W.toLinks.source (W.reverse e) = W.target e := W.source_reverse e
        rw [hsrcRev] at evJ hwinJ casesInit
        have hLevSendLt : (r.stateAt sendAt (.inl (W.target e))).level < L := hBelowB sendAt
        rcases casesInit with ⟨lEq, _, _⟩ | ⟨kTag, tailJ, headJ, hDoneJ', ⟨_, lEq⟩ | ⟨hLeTag, lEq, _, _⟩⟩
        · omega
        · omega
        · have hWakeJ : (wake (W.incident (W.target e)) W.weight
              {r.stateAt j (.inl (W.target e)) with inbox := tailJ}).level =
              (r.stateAt j (.inl (W.target e))).level :=
            wake_keeps_level_of_sleep_zero
              (s := {r.stateAt j (.inl (W.target e)) with inbox := tailJ})
              (fun asleep => coreless_level_invariant.stateAt run j (W.target e)
                (sleeping_core_invariant.stateAt run j (W.target e) asleep))
          have hL'Eq : L' = L := by omega
          have hLevJ1EqSend : (r.stateAt sendAt (.inl (W.target e))).level =
              (r.stateAt (j + 1) (.inl (W.target e))).level := by
            have hStep : ∀ k, j + 1 ≤ k → k ≤ sendAt →
                (r.stateAt k (.inl (W.target e))).level =
                (r.stateAt (j + 1) (.inl (W.target e))).level := by
              intro k hk1 hk2
              induction k, hk1 using Nat.le_induction with
              | base => rfl
              | succ m hm ih =>
                cases hEvM : r.events.get? m with
                | none => simp [Path.stateAt, hEvM]; exact ih (by omega)
                | some ap =>
                  rcases ap with ⟨actM, uM⟩
                  have hPostM : r.stateAt (m + 1) = uM := by simp [Path.stateAt, hEvM]
                  have hMemM := hwinJ m (by omega) (by omega)
                  have hNeM : (r.stateAt m (.inl (W.target e))).outbox ≠ [] := by
                    intro hE; rw [hE] at hMemM; cases hMemM
                  rw [hPostM, (staged_outbox_keeps_snapshot run hEvM hNeM).1]
                  exact ih (by omega)
            exact hStep sendAt jLtSend le_rfl
          have hLevJ1EqJ : (r.stateAt (j + 1) (.inl (W.target e))).level =
              (r.stateAt j (.inl (W.target e))).level := by
            have hPostJ : r.stateAt (j + 1) = uJ := by simp only [Path.stateAt, evJ]
            have hEffJ := service_head_effect run.2 evJ headJ
            let sJ : State Port := {r.stateAt j (.inl (W.target e)) with inbox := tailJ}
            rw [hPostJ, hEffJ]
            change (dispatch (W.incident (W.target e)) W.weight sJ (W.reverse e) (.connect kTag)).level = _
            unfold dispatch receiveConnect; dsimp only
            have hNotLt : ¬ kTag < (wake (W.incident (W.target e)) W.weight sJ).level :=
              Nat.not_lt_of_ge hLeTag
            rw [ite_eq_right hNotLt]
            by_cases hB : (wake (W.incident (W.target e)) W.weight sJ).status (W.reverse e) = .basic
            · rw [ite_eq_left hB]; exact hWakeJ
            · rw [ite_eq_right hB]; exact hWakeJ
          have hLevJ : (r.stateAt j (.inl (W.target e))).level = L - 1 := by omega
          have hNonBasic : (wake (W.incident (W.target e)) W.weight
              {r.stateAt j (.inl (W.target e)) with inbox := tailJ}).status (W.reverse e) ≠ .basic :=
            hDoneJ'.resolve_left (Nat.not_lt_of_ge hLeTag)
          have hDoneJ : CompletedConnect (W.incident (W.target e)) W.weight
              {r.stateAt j (.inl (W.target e)) with inbox := tailJ} (W.reverse e) kTag :=
            Or.inr hNonBasic
          have hJoinJ : JoinCompletedAt W.toLinks r e j := ⟨kTag, uJ, tailJ, evJ, headJ, hDoneJ⟩
          obtain ⟨l_u, a_u, d_u, t_u, u_du, tail_u, labels_u, hauLtDu, hduLtJ, hSendAu, _, _, _, hlUEq, hHeadAu⟩ :=
            JoinCompletedAt.wire_origin run hJoinJ
          have hkTagEq : kTag = l_u := by
            rw [headJ] at hHeadAu
            exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAu).1).2
          have hauLtJ : a_u < j := hauLtDu.trans hduLtJ
          have hauLtT0 : a_u < t0 := hauLtJ.trans (jLtSend.trans sendLtT0)
          have hLuEq : l_u = L - 1 := by
            have hLe0 := hNoDropMono (W.source e) hauLtT0.le
            omega
          have hBrSrcAu : HasBranch (r.stateAt a_u) (W.source e) e := sent_connect_has_branch run hSendAu
          have hJoinRev : ∃ c_u, JoinCompletedAt W.toLinks r (W.reverse e) c_u := by
            cases hStTgt : (r.stateAt j (.inl (W.target e))).status (W.reverse e) with
            | basic =>
              let sJ : State Port := {r.stateAt j (.inl (W.target e)) with inbox := tailJ}
              have hNbJ : (wake (W.incident (W.target e)) W.weight sJ).status (W.reverse e) ≠ .basic :=
                hNonBasic
              have hSleep : sJ.phase = .asleep := by
                by_contra hAwake
                have hEqW : wake (W.incident (W.target e)) W.weight sJ = sJ := by
                  unfold wake; simp [hAwake]
                rw [hEqW] at hNbJ
                exact hNbJ hStTgt
              have hWakeOut : (W.reverse e, Packet.connect 0) ∈
                  (wake (W.incident (W.target e)) W.weight sJ).outbox := by
                unfold wake at hNbJ ⊢
                rw [ite_eq_left hSleep] at hNbJ ⊢
                cases hLst : least W.weight (W.incident (W.target e)) with
                | none => rw [hLst] at hNbJ; exact (hNbJ hStTgt).elim
                | some q0 =>
                  rw [hLst] at hNbJ
                  simp only [emit, select, Function.update_apply] at hNbJ
                  simp only [emit, select]
                  split_ifs at hNbJ with hq
                  · subst hq; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
                  · exact (hNbJ hStTgt).elim
              have hPend : PendingJoin W.toLinks (r.stateAt (j + 1)) (W.reverse e) := by
                refine ⟨0, Or.inl ?_⟩
                rw [W.source_reverse]
                have hPostJ : r.stateAt (j + 1) = uJ := by simp only [Path.stateAt, evJ]
                have hEffJ := service_head_effect run.2 evJ headJ
                rw [hPostJ, hEffJ]
                unfold dispatch receiveConnect
                dsimp only
                have hNotLt : ¬ kTag < (wake (W.incident (W.target e)) W.weight
                    {r.stateAt j (.inl (W.target e)) with inbox := tailJ}).level := by omega
                rw [ite_eq_right hNotLt, ite_eq_right hNonBasic]
                exact List.mem_append_left _ hWakeOut
              have hReadySrc : (r.stateAt (j + 1) (.inl (W.target (W.reverse e)))).status
                  (W.reverse (W.reverse e)) ≠ .basic := by
                rw [W.target_reverse, W.reverse_reverse]
                have hBr1 := branch_persists run.2 (hauLtJ.le.trans (Nat.le_succ j)) hBrSrcAu
                rw [hBr1]; decide
              obtain ⟨b', _, c_u, _, hJc⟩ := fair_pending_ready_join_completes fair hPend hReadySrc
                (fun m _ => live m (W.source (W.reverse e)))
                (fun m _ => live m (W.target (W.reverse e)))
                (fun m _ => noHalt m (W.target (W.reverse e)))
              exact ⟨c_u, hJc⟩
            | branch =>
              have hBr' : HasBranch (r.stateAt j) (W.source (W.reverse e)) (W.reverse e) := by
                rwa [W.source_reverse]
              rcases branch_has_pending_or_completed_join run hBr' with hPend | ⟨c_u, _, hJc⟩ | ⟨c_p, hc_pLt, hJp⟩
              · have hReadySrc : (r.stateAt j (.inl (W.target (W.reverse e)))).status
                    (W.reverse (W.reverse e)) ≠ .basic := by
                  rw [W.target_reverse, W.reverse_reverse]
                  have hBr1 := branch_persists run.2 hauLtJ.le hBrSrcAu
                  rw [hBr1]; decide
                obtain ⟨b', _, c_u, _, hJc⟩ := fair_pending_ready_join_completes fair hPend hReadySrc
                  (fun m _ => live m (W.source (W.reverse e)))
                  (fun m _ => live m (W.target (W.reverse e)))
                  (fun m _ => noHalt m (W.target (W.reverse e)))
                exact ⟨c_u, hJc⟩
              · exact ⟨c_u, hJc⟩
              · rw [W.reverse_reverse] at hJp
                obtain ⟨l1, t1, tail1, ev1, head1, done1⟩ := hJp
                have hEqC := completed_connect_index_unique run ev1 head1 done1 evJ headJ hDoneJ
                omega
            | rejected =>
              exfalso
              have hStTgt' : (r.stateAt j (.inl (W.source (W.reverse e)))).status (W.reverse e) = .rejected := by
                rwa [W.source_reverse]
              have hReachJ := rejected_port_endpoints_completed_connected run distinct (hLinked j) hStTgt'
              rw [W.source_reverse, W.target_reverse] at hReachJ
              have hBrSrcJ : HasBranch (r.stateAt j) (W.source e) e :=
                branch_persists run.2 hauLtJ.le hBrSrcAu
              have hAdjBr : (BranchGraph W (r.stateAt j)).Adj (W.source e) (W.target e) :=
                Or.inl ⟨e, rfl, rfl, hBrSrcJ⟩
              have hAdjJ := completed_adj_of_reachable_and_branch_acyclic run (hForest j) hAdjBr hReachJ
              rcases hAdjJ with ⟨p1, hsp1, htp1, c1, hc1Lt, hJoin1⟩ | ⟨p1, hsp1, htp1, c1, hc1Lt, hJoin1⟩
              · have hp1Eq : p1 = e := onePort hsp1 htp1
                subst hp1Eq
                obtain ⟨l1, t1, tail1, ev1, head1, done1⟩ := hJoin1
                have hEqC := completed_connect_index_unique run ev1 head1 done1 evJ headJ hDoneJ
                omega
              · have hp1Eq : p1 = W.reverse e :=
                  onePort (hsp1.trans (W.source_reverse e).symm) (htp1.trans (W.target_reverse e).symm)
                subst hp1Eq
                have hBrRev : HasBranch (r.stateAt c1) (W.target e) (W.reverse e) := by
                  simpa only [W.source_reverse] using hJoin1.sender_branch run
                have hBrNow : (r.stateAt j (.inl (W.target e))).status (W.reverse e) = .branch :=
                  branch_persists run.2 hc1Lt.le hBrRev
                rw [hBrNow] at hStTgt; cases hStTgt
          obtain ⟨c_u, hJoinCu⟩ := hJoinRev
          have hJoinCu' := hJoinCu
          obtain ⟨l_v, t_cu, tail_cu, evCu, headCu, doneCu⟩ := hJoinCu
          rw [W.target_reverse] at evCu
          rw [W.target_reverse, W.reverse_reverse] at headCu doneCu
          obtain ⟨l_v', a_v, d_v, t_av, _, _, _, havLtDv, hdvLtCu, hSendAv, _, _, _, hlVEq, hHeadAv⟩ :=
            JoinCompletedAt.wire_origin run hJoinCu'
          rw [W.target_reverse, W.reverse_reverse] at hHeadAv
          have hlV'Eq : l_v = l_v' := by
            rw [headCu] at hHeadAv
            exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAv).1).2
          have havLtCu : a_v < c_u := havLtDv.trans hdvLtCu
          by_cases hT0LtCu : t0 < c_u
          · have hLevCuGe : L ≤ (r.stateAt c_u (.inl (W.source e))).level :=
              le_trans (hL'Eq ▸ hlev1 ▸ le_rfl) (hNoDropMono (W.source e) hT0LtCu)
            have hLvLtL : l_v < L := by
              rw [hlV'Eq, hlVEq, W.source_reverse]
              exact hBelowB a_v
            obtain ⟨j', _, hj'Lev⟩ := fair_low_connect_propagates_level_of_woken fair evCu headCu
              (Nat.lt_of_lt_of_le hLvLtL hLevCuGe)
              (fun m _ => live m (W.source e)) (fun m _ => live m (W.target e))
              (woken (W.target e)) (fun m _ => noHalt m (W.target e))
            have hBad := hBelowB (j' + 1)
            omega
          · have hCuLeT0 : c_u ≤ t0 := Nat.le_of_not_lt hT0LtCu
            by_cases hCuLtAu : c_u < a_u
            · obtain ⟨hLu0, hQueued1⟩ := connect_send_after_reverse_join_queues_level_one
                run minimum distinct onePort hSendAu hCuLtAu hJoinCu'
              obtain ⟨j', _, hj'Lev⟩ := fair_outbox_initiate_reaches_level_of_woken fair hQueued1
                (fun m _ => live m (W.source e)) (fun m _ => live m (W.target e))
                (woken (W.target e)) (fun m _ => noHalt m (W.target e))
              have hBad := hBelowB (j' + 1)
              omega
            · have hAuLeCu : a_u ≤ c_u := Nat.le_of_not_lt hCuLtAu
              have hLevCuEq : (r.stateAt c_u (.inl (W.source e))).level = L - 1 := by
                have h1 := hNoDropMono (W.source e) hAuLeCu
                have h2 := hNoDropMono (W.source e) hCuLeT0
                omega
              have hBrCu : (r.stateAt c_u (.inl (W.source e))).status e = .branch :=
                branch_persists run.2 hAuLeCu hBrSrcAu
              have hTargetGe : L - 1 ≤ (r.stateAt (c_u + 1) (.inl (W.target e))).level := by
                have h := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
                  hSendAu (hAuLeCu.trans (Nat.le_succ c_u))
                rw [Nat.succ_eq_add_one] at h
                omega
              have hTargetEq : (r.stateAt (c_u + 1) (.inl (W.target e))).level = l_v :=
                (wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
                  (Nat.lt_succ_self c_u) havLtCu
                  (fun b _ => hCert b) (hForest (c_u + 1))
                  evCu headCu doneCu (hlV'Eq ▸ hSendAv)).2
              have hLvLtL : l_v < L := by
                rw [hlV'Eq, hlVEq, W.source_reverse]
                exact hBelowB a_v
              have hLvEq : l_v = L - 1 := by rw [hTargetEq] at hTargetGe; omega
              obtain ⟨j', _, hj'Lev⟩ := fair_equal_branch_connect_propagates_successor_level fair
                evCu headCu hBrCu (hLevCuEq.trans hLvEq.symm)
                (fun m _ => live m (W.source e)) (fun m _ => live m (W.target e))
                (woken (W.target e)) (fun m _ => noHalt m (W.target e))
              have hBad := hBelowB (j' + 1)
              omega
      · -- Subcase 2b: `t0 < cSend < comp`, `L ≤ tag`, `u.level < tag` at `comp`.
        obtain ⟨d, hdLt, _, _, _, hDeliv⟩ := inbox_head_occurrence_has_delivery W.toLinks run headC
        obtain ⟨cSend', hcLt, _, hSent', _⟩ := receive_has_wire_occurrence run hDeliv
        rw [W.reverse_reverse] at hSent'
        have hLeComp := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
          hSent' (Nat.le_of_lt (hcLt.trans hdLt))
        have hBad := hBelowB comp
        omega
    · -- Reverse edge: `W.source e = b`, `W.target e = a`, `JoinCompletedAt W.toLinks r e comp`.
      obtain ⟨tag, afterC, tailC, evC, headC, completeC⟩ := joined
      let e' := W.reverse e
      have hsrc' : W.source e' = a := by simpa only [e', W.source_reverse] using htgt
      have htgt' : W.target e' = b := by simpa only [e', W.target_reverse] using hsrc
      have hsrcT : W.target e = W.source e' := by simpa only [e'] using (W.source_reverse e).symm
      rw [hsrcT] at evC headC completeC
      have hRevE : W.toLinks.reverse e = e' := rfl
      rw [hRevE] at headC completeC
      rw [← hsrc'] at hReachA
      rw [← htgt'] at hBelowB
      have hJoinRev : JoinCompletedAt W.toLinks r (W.reverse e') comp := by
        refine ⟨tag, afterC, tailC, ?_, ?_, ?_⟩
        · rwa [W.target_reverse]
        · rwa [W.target_reverse, W.reverse_reverse]
        · rwa [W.target_reverse, W.reverse_reverse]
      obtain ⟨t0, sendAt, j, cSend, afterS, uJ, cAfter, compLt, cLtJ, jLtSend, sendLtT0,
          _, _, hSendC, cLev, cBr, _, _⟩ :=
        fair_completed_reverse_join_below_level_forces_exact_core_announcement fair distinct onePort posL
          (fun m => live m (W.source e')) (fun m => live m (W.target e'))
          (woken (W.target e')) (fun m => noHalt m (W.target e'))
          (fun k => hNoDrop k (W.source e')) hForest hLinked hReachA hBelowB hJoinRev
      rcases lt_or_ge comp cSend with hCompLtC | hCLeComp
      · obtain ⟨hL1Zero, hQueued1⟩ := connect_send_after_reverse_join_queues_level_one
          run minimum distinct onePort hSendC hCompLtC hJoinRev
        obtain ⟨j', _, hj'Lev⟩ := fair_outbox_initiate_reaches_level_of_woken fair hQueued1
          (fun m _ => live m (W.source e')) (fun m _ => live m (W.target e'))
          (woken (W.target e')) (fun m _ => noHalt m (W.target e'))
        have hBad := hBelowB (j' + 1)
        omega
      · have levCompLtL : (r.stateAt comp (.inl (W.source e'))).level < L := by
          by_contra hgeL
          have excl := (fair_forever_below_level_excludes_branch_initiate_and_connect fair
            (fun m => live m (W.source e')) (fun m => live m (W.target e'))
            (woken (W.target e')) (fun m => noHalt m (W.target e')) hBelowB).2
          exact excl comp tag afterC tailC (Nat.le_of_not_gt hgeL) evC headC
        have levCompEq : (r.stateAt comp (.inl (W.source e'))).level = L - 1 := by
          have h1 := hNoDropMono (W.source e') hCLeComp
          omega
        have brComp : (r.stateAt comp (.inl (W.source e'))).status e' = .branch :=
          branch_persists run.2 hCLeComp cBr
        obtain ⟨l_t, a_t, d_t, t_at, _, _, _, hatLtDt, hdtLtComp, hSendAt, _, _, _, hlTEq, hHeadAt⟩ :=
          JoinCompletedAt.wire_origin run hJoinRev
        rw [W.target_reverse, W.reverse_reverse] at hHeadAt
        have hTagEq : tag = l_t := by
          rw [headC] at hHeadAt
          exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAt).1).2
        have hTagLtL : tag < L := by
          rw [hTagEq, hlTEq, W.source_reverse]
          exact hBelowB a_t
        have hTagGe : L - 1 ≤ tag := by
          have hTargetGe := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
            hSendC (hCLeComp.trans (Nat.le_succ comp))
          have hTargetEq : (r.stateAt (comp + 1) (.inl (W.target e'))).level = tag :=
            (wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
              (Nat.lt_succ_self comp) (hatLtDt.trans hdtLtComp)
              (fun b _ => hCert b) (hForest (comp + 1))
              evC headC completeC (hTagEq ▸ hSendAt)).2
          rw [hTargetEq] at hTargetGe
          exact hTargetGe
        have hTagEqL1 : tag = L - 1 := by omega
        obtain ⟨j', _, hj'Lev⟩ := fair_equal_branch_connect_propagates_successor_level fair
          evC headC brComp (levCompEq.trans hTagEqL1.symm)
          (fun m _ => live m (W.source e')) (fun m _ => live m (W.target e'))
          (woken (W.target e')) (fun m _ => noHalt m (W.target e'))
        have hBad := hBelowB (j' + 1)
        omega
  · -- `W.source core` never reaches `L`.
    have hReachCoreLt : ∀ t, (r.stateAt t (.inl (W.source core))).level < L :=
      fun t => Nat.lt_of_not_ge (fun h => hReachCore ⟨t, h⟩)
    obtain ⟨tag, after, tail, ev, head, complete⟩ := origin.completed
    obtain ⟨l_c, a_c, d_c, t_c, _, _, _, hacLtDc, hdcLtSt, hSendAc, _, _, _, _, hHeadAc⟩ :=
      JoinCompletedAt.wire_origin run origin.completed
    have hTagEq : tag = l_c := by
      rw [head] at hHeadAc
      exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAc).1).2
    obtain ⟨q_c, hqLtAc, act_c, u_c, evQc, absQc, winQc⟩ := sent_connect_has_staging_snapshot run hSendAc
    have hPostQc : r.stateAt (q_c + 1) = u_c := by simp only [Path.stateAt, evQc]
    have hQueQc : (core, Packet.connect l_c) ∈ (u_c (.inl (W.source core))).outbox :=
      hPostQc ▸ (winQc (q_c + 1) (Nat.lt_succ_self q_c) hqLtAc).1
    have hCompRank : completedLevels W r stage (W.source core) = l_c :=
      wave_boundary_connect_pending_no_rank_increase run distinct onePort
        (fun b _ => hCert b) (hForest stage)
        stage le_rfl q_c core l_c act_c u_c (hqLtAc.trans (hacLtDc.trans hdcLtSt))
        evQc absQc hQueQc origin.fresh
    have hTagL1 : tag = L - 1 := by
      have hSucc := origin.successor
      omega
    let u := wake (W.incident (W.target core)) W.weight
      {r.stateAt stage (.inl (W.target core)) with inbox := tail}
    have hWakeLev : u.level = (r.stateAt stage (.inl (W.target core))).level :=
      wake_keeps_level_of_sleep_zero
        (s := {r.stateAt stage (.inl (W.target core)) with inbox := tail})
        (fun asleep => coreless_level_invariant.stateAt run stage (W.target core)
          (sleeping_core_invariant.stateAt run stage (W.target core) asleep))
    have hULe : u.level ≤ L - 1 := by
      have hUp := hUpper stage (W.target core)
      have hEq := origin.equalBelow
      have hSucc := origin.successor
      omega
    have hUGe : L - 1 ≤ u.level := by
      have hLeSt := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
        hSendAc (Nat.le_of_lt (hacLtDc.trans hdcLtSt))
      omega
    have hNotLt : ¬ tag < u.level := by omega
    have hNonBasic : u.status (W.reverse core) ≠ .basic := by
      rcases complete with hAbs | hNb
      · exact (hNotLt hAbs).elim
      · exact hNb
    have hPostS : r.stateAt (stage + 1) = after := by simp only [Path.stateAt, ev]
    have hEff := service_head_effect run.2 ev head
    have hQueued : (W.reverse core, Packet.initiate (u.level + 1) (W.weight (W.reverse core)) .searching) ∈
        (r.stateAt (stage + 1) (.inl (W.source (W.reverse core)))).outbox := by
      rw [W.source_reverse, hPostS, hEff]
      unfold dispatch receiveConnect
      dsimp only
      rw [ite_eq_right hNotLt, ite_eq_right hNonBasic]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    obtain ⟨j', _, hj'Lev⟩ := fair_outbox_initiate_reaches_level_of_woken fair hQueued
      (fun m _ => live m (W.source (W.reverse core)))
      (fun m _ => live m (W.target (W.reverse core)))
      (woken (W.target (W.reverse core)))
      (fun m _ => noHalt m (W.target (W.reverse core)))
    rw [W.target_reverse] at hj'Lev
    have hBad := hReachCoreLt (j' + 1)
    omega

/-- Unconditional fair alignment-or-connectedness theorem: on any finite
connected graph with an MST, distinct weights, and one port per ordered pair,
every live woken fair execution either eventually aligns all installed levels
with `completedLevels` or reaches a preconnected `CompletedJoinGraph`. -/
theorem fair_alignment_or_connected_global
    [Fintype Node] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j x, (r.stateAt j (.inl x)).stopped = false)
    (woken : ∀ x, ∃ wk, (r.stateAt wk (.inl x)).phase ≠ .asleep) :
    (∃ a, ∀ k ≥ a, ∀ x, (r.stateAt k (.inl x)).level = completedLevels W r k x) ∨
      (∃ k, (CompletedJoinGraph W r k).Preconnected) := by
  by_cases hHalt : ∃ k x, (r.stateAt k (.inl x)).phase = .halted
  · obtain ⟨k, x, hx⟩ := hHalt
    exact Or.inr ⟨k, haltImpliesConnected_global fair.1 networkConnected minimum distinct onePort k x hx⟩
  · exact Or.inl (fair_alignment_of_no_halt_global fair minimum distinct onePort live woken
      (fun k x hx => hHalt ⟨k, x, hx⟩))


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryOriginsElim
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStagingReduction
import DistributedAlgorithms.IOA.AsyncGHSPendingStagingCertificate
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem level_mono_le_sc
    (run : r.IsExecution (network W.toLinks)) (x : Node) {a m1 m2 : Nat}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (h12 : m1 ≤ m2) (h2a : m2 ≤ a) :
    (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
  have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
    intro d; induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd
      have hStep := strict_initiate_wave_no_level_drop run
        (hEarlier (m1 + d) (by omega)).wave x
      exact (ih (by omega)).trans hStep
  have hR := hInd (m2 - m1) (by omega)
  have hSub : m1 + (m2 - m1) = m2 := by omega
  rwa [hSub] at hR

private theorem no_installation_of_level_eq_sc
    (run : r.IsExecution (network W.toLinks)) {a m1 m2 : Nat} {x : Node}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (h2a : m2 ≤ a)
    (hLevEq : (r.stateAt m1 (.inl x)).level = (r.stateAt m2 (.inl x)).level) :
    NoInstallation r x m1 m2 := by
  intro m hm1 hm2 u q L f mode tl hEv hHd
  have hStrict : (r.stateAt m (.inl x)).level < L :=
    strict_initiate_wave_strict_install run (hEarlier m (hm2.trans_le h2a)).wave hHd
  have hPost : (r.stateAt (m + 1) (.inl x)).level = L := by
    have hP : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
    rw [hP, service_head_effect run.2 hEv hHd]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have h1 := level_mono_le_sc run x hEarlier hm1 (hm2.le.trans h2a)
  have h2 := level_mono_le_sc run x hEarlier (Nat.succ_le_of_lt hm2) h2a
  change (r.stateAt (m + 1) (.inl x)).level ≤ _ at h2
  omega

private theorem best_hop_implies_core_pos_sc
    (run : r.IsExecution (network W.toLinks)) {a n : Nat} {x : Node} {p : Port}
    (hna : n ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hBest : (r.stateAt n (.inl x)).bestHop = some p) :
    (r.stateAt n (.inl x)).core ≠ none ∧ 0 < (r.stateAt n (.inl x)).level := by
  have hCorePos : (r.stateAt n (.inl x)).core ≠ none := by
    obtain ⟨j, hjLt, t, tl, hEvJ, _, hArm⟩ := best_hop_has_uninterrupted_origin run hBest
    rcases hArm with ⟨hHd, _⟩ | ⟨v, hHd, hNotPar, _⟩
    · have hC := inbox_reply_receiver_has_core run (hHd ▸ List.mem_cons_self ..) (Or.inl rfl)
      exact core_present_persists run (i := x) hjLt.le hC
    · have hDeb : ChildReportDebit r x j := ⟨p, some v, t, tl, hEvJ, hHd, hNotPar⟩
      obtain ⟨orig⟩ := (hEarlier j (hjLt.trans_le hna)).ext.boundary.origins x hDeb
      obtain ⟨e_cs, l_cs, f_cs, t_cs, hSendCs, hSrcCs, _⟩ := orig.counted
      have hReq := orig.epoch.sendEvent
      rw [hReq] at hSendCs
      injection hSendCs with hP; injection hP with hA _
      injection hA with hE _
      have hSentAtLt : orig.epoch.requestSend < j := orig.before
      rcases sent_initiate_has_seed run hReq with hSeed
      -- `x` sent an `Initiate` at `orig.epoch.requestSend < j`, so either `x` already had a core or announced at `level + 1`:
      -- actually `orig.counted` means `level(requestSend, x) = orig.epoch.level` and `0 < orig.epoch.level`!
      have hInstIn : (r.stateAt orig.epoch.installation (.inl (W.target orig.debit.port))).inbox =
          (W.reverse orig.debit.port, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
            orig.epoch.installationLabels.map Prod.snd := by
        have hEr := (inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation).symm
        rw [orig.epoch.installationHead, List.map_cons] at hEr; exact hEr
      have hlPos : 0 < orig.epoch.level := by
        have hS := strict_initiate_wave_strict_install run
          (hEarlier orig.epoch.installation (by
            have h1 := orig.epoch.beforeReport
            have h2 := orig.debit.sendBeforeDelivery
            have h3 := orig.debit.deliveryBeforeService
            omega)).wave hInstIn
        omega
      have hLevReq : (r.stateAt orig.epoch.requestSend (.inl x)).level = orig.epoch.level := by
        obtain ⟨_, _, _, _, hS2, _, hL2⟩ := orig.counted
        rw [hReq] at hS2; injection hS2 with hP2; injection hP2 with hA2 _
        injection hA2 with _ hPkt2; injection hPkt2 with hL2' _ _
        rw [← hL2, ← hL2']
      have hCReq : (r.stateAt orig.epoch.requestSend (.inl x)).core ≠ none := by
        intro hNone
        have hZ := coreless_level_invariant.stateAt run orig.epoch.requestSend x hNone
        omega
      exact core_present_persists run (i := x) (hSentAtLt.trans hjLt).le hCReq
  refine ⟨hCorePos, ?_⟩
  cases hC : (r.stateAt n (.inl x)).core with
  | none => exact (hCorePos hC).elim
  | some f =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC
    omega

/-- `ChangeRootFromParentAt W r a` holds at the boundary step `a` itself under
`WaveBoundaryCertificate < a` and acyclic `BranchGraph` at `a`. -/
theorem wave_boundary_changeRoot_from_parent_at_boundary
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a : Nat}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ChangeRootFromParentAt W r a :=
  (wave_boundary_trigger_at_boundary run distinct onePort hEarlier forestA).1

/-- Helper: staging `(e, .connect l)` at `st` with `0 < l` must come from a
`ChangeRootTrigger` (`followBest`) on `W.source e` with `bestHop = some e`,
`status e ≠ .branch`, and `level = l`. -/
private theorem connect_staging_positive_is_trigger
    (run : r.IsExecution (network W.toLinks)) {st l : Nat} {e : Port} {act : Action Node Port}
    {u : Config Node Port}
    (hlPos : 0 < l)
    (ev : r.events.get? st = some (act, u))
    (hAbs : (e, Packet.connect l) ∉ (r.stateAt st (.inl (W.source e))).outbox)
    (hQue : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox) :
    ∃ p m tl, act = .internal (W.source e) () ∧
      (r.stateAt st (.inl (W.source e))).inbox = (p, m) :: tl ∧
      ChangeRootTrigger (r.stateAt st (.inl (W.source e))) p m ∧
      (r.stateAt st (.inl (W.source e))).bestHop = some e ∧
      (r.stateAt st (.inl (W.source e))).status e ≠ .branch ∧
      (r.stateAt st (.inl (W.source e))).level = l := by
  rcases actual_connect_generation run ev hAbs hQue with
    ⟨_, hWake⟩ | ⟨p, pkt, tl, hAct, hHd, hCause⟩
  · exfalso; have h0 := hWake.2.2; omega
  · cases hCause with
    | wakingConnect hWake => exfalso; have h0 := hWake.2.2; omega
    | wakingTest hWake => exfalso; have h0 := hWake.2.2; omega
    | changeRoot hFol =>
      exact ⟨p, .changeRoot, tl, hAct, hHd, Or.inl rfl, hFol.1, hFol.2.1, hFol.2.2.symm⟩
    | parentReport hFol hPar hNotS hImp =>
      exact ⟨p, .report _, tl, hAct, hHd, Or.inr ⟨_, rfl, hPar, hNotS, hImp⟩, hFol.1, hFol.2.1, hFol.2.2.symm⟩

/-- Helper: staging `(e, .connect 0)` at `st < a` must be a wake cause (`least`),
so any two `Connect 0` stagings at the same source node use the same port. -/
private theorem connect_staging_zero_port_unique_sc
    (run : r.IsExecution (network W.toLinks)) {a st1 st2 : Nat} {e1 e2 : Port}
    {act1 act2 : Action Node Port} {u1 u2 : Config Node Port}
    (hst1 : st1 ≤ a) (hst2 : st2 ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSrc : W.source e1 = W.source e2)
    (ev1 : r.events.get? st1 = some (act1, u1))
    (hAbs1 : (e1, Packet.connect 0) ∉ (r.stateAt st1 (.inl (W.source e1))).outbox)
    (hQue1 : (e1, Packet.connect 0) ∈ (u1 (.inl (W.source e1))).outbox)
    (ev2 : r.events.get? st2 = some (act2, u2))
    (hAbs2 : (e2, Packet.connect 0) ∉ (r.stateAt st2 (.inl (W.source e2))).outbox)
    (hQue2 : (e2, Packet.connect 0) ∈ (u2 (.inl (W.source e2))).outbox) :
    e1 = e2 := by
  have hWakeOf : ∀ {st e act u}, st ≤ a →
      r.events.get? st = some (act, u) →
      (e, Packet.connect 0) ∉ (r.stateAt st (.inl (W.source e))).outbox →
      (e, Packet.connect 0) ∈ (u (.inl (W.source e))).outbox →
      least W.weight (W.incident (W.source e)) = some e := by
    intro st e act u hstLe ev hAbs hQue
    rcases actual_connect_generation run ev hAbs hQue with
      ⟨_, hWake⟩ | ⟨p, pkt, tl, _, _, hCause⟩
    · exact hWake.2.1
    · cases hCause with
      | wakingConnect hWake => exact hWake.2.1
      | wakingTest hWake => exact hWake.2.1
      | changeRoot hFol =>
        exfalso
        have hPos := (best_hop_implies_core_pos_sc run hstLe hEarlier hFol.1).2
        have h0 := hFol.2.2; dsimp only at h0; omega
      | parentReport hFol _ _ _ =>
        exfalso
        have hPos := (best_hop_implies_core_pos_sc run hstLe hEarlier hFol.1).2
        have h0 := hFol.2.2; dsimp only at h0; omega
  have h1 := hWakeOf hst1 ev1 hAbs1 hQue1
  have h2 := hWakeOf hst2 ev2 hAbs2 hQue2
  rw [hSrc] at h1
  rw [h1] at h2
  injection h2

private structure StagingEpochTrigger (r : Path (Config Node Port) (Action Node Port))
    (l f : Nat) (x : Node) (st : Nat) : Type where
  postState : Config Node Port
  port : Port
  packet : Packet
  tail : List (Port × Packet)
  event : r.events.get? st = some (.internal x (), postState)
  head : (r.stateAt st (.inl x)).inbox = (port, packet) :: tail
  trigger : ChangeRootTrigger (r.stateAt st (.inl x)) port packet
  levelEq : (r.stateAt st (.inl x)).level = l
  coreEq : (r.stateAt st (.inl x)).core = some f

private theorem stagingEpochTrigger_outbox_unique
    (run : r.IsExecution (network W.toLinks)) {l f x st}
    (et : StagingEpochTrigger r l f x st) {e1 e2 : Port} {pkt1 pkt2 : Packet}
    (h1 : (e1, pkt1) ∈ (et.postState (.inl x)).outbox)
    (h2 : (e2, pkt2) ∈ (et.postState (.inl x)).outbox) :
    e1 = e2 ∧ pkt1 = pkt2 := by
  have hEmpty : (r.stateAt st (.inl x)).outbox = [] := by
    have hP := (run.2 st (.internal x ()) et.postState et.event).2 (.inl x)
    unfold Participates at hP; split at hP
    · rename_i hAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
    · exact hP.2.2.2.2.1
  have hPost : (et.postState (.inl x)).outbox =
      (dispatch (W.incident x) W.weight {r.stateAt st (.inl x) with inbox := et.tail} et.port et.packet).outbox := by
    rw [service_head_effect run.2 et.event et.head]
  rw [hPost] at h1 h2
  have hFollow : ∀ (s : State Port), s.outbox = [] →
      (e1, pkt1) ∈ (followBest s).outbox → (e2, pkt2) ∈ (followBest s).outbox →
      e1 = e2 ∧ pkt1 = pkt2 := by
    intro s hE hm1 hm2
    dsimp [followBest] at hm1 hm2
    cases hB : s.bestHop with
    | none => rw [hB] at hm1; dsimp only at hm1; rw [hE] at hm1; cases hm1
    | some q =>
      rw [hB] at hm1 hm2; dsimp only at hm1 hm2
      by_cases hBr : s.status q = .branch
      · simp only [hBr, ↓reduceIte, emit, hE, List.nil_append, List.mem_singleton, Prod.mk.injEq] at hm1 hm2
        exact ⟨hm1.1.trans hm2.1.symm, hm1.2.trans hm2.2.symm⟩
      · simp only [hBr, ↓reduceIte, emit, select, hE, List.nil_append, List.mem_singleton, Prod.mk.injEq] at hm1 hm2
        exact ⟨hm1.1.trans hm2.1.symm, hm1.2.trans hm2.2.symm⟩
  rcases et.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
  · rw [hCR] at h1 h2; dsimp [dispatch] at h1 h2; exact hFollow {r.stateAt st (.inl x) with inbox := et.tail} hEmpty h1 h2
  · rw [hRep] at h1 h2
    dsimp [dispatch, receiveReport] at h1 h2
    have hNN : ¬ (r.stateAt st (.inl x)).parent ≠ some et.port := not_not.mpr hPar
    simp only [hNN, hNotS, hImp, ↓reduceIte] at h1 h2
    exact hFollow {r.stateAt st (.inl x) with inbox := et.tail} hEmpty h1 h2

private theorem stagingEpochTrigger_unique_at_node
    (run : r.IsExecution (network W.toLinks)) {a l f x st1 st2}
    (hst1 : st1 < a) (hst2 : st2 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hNoDouble : ∀ k < a, NoDoubleTriggerAt r k)
    (et1 : StagingEpochTrigger r l f x st1) (et2 : StagingEpochTrigger r l f x st2) :
    st1 = st2 := by
  rcases lt_trichotomy st1 st2 with hLt | hEq | hGt
  · exfalso
    have hNoI : NoInstallation r x (st1 + 1) st2 := by
      have hLevPost : (r.stateAt (st1 + 1) (.inl x)).level = l := by
        have hP : r.stateAt (st1 + 1) = et1.postState := by simp only [Path.stateAt, et1.event]
        rw [hP, service_head_effect run.2 et1.event et1.head]
        rcases et1.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
        · rw [hCR]; dsimp [dispatch, followBest]
          cases (r.stateAt st1 (.inl x)).bestHop with
          | none => exact et1.levelEq
          | some q => by_cases hBr : (r.stateAt st1 (.inl x)).status q = .branch <;> (simp only [hBr, ↓reduceIte, emit, select]; exact et1.levelEq)
        · rw [hRep]; dsimp [dispatch, receiveReport]
          have hNN : ¬ (r.stateAt st1 (.inl x)).parent ≠ some et1.port := not_not.mpr hPar
          simp only [hNN, hNotS, hImp, ↓reduceIte]; dsimp [followBest]
          cases (r.stateAt st1 (.inl x)).bestHop with
          | none => exact et1.levelEq
          | some q => by_cases hBr : (r.stateAt st1 (.inl x)).status q = .branch <;> (simp only [hBr, ↓reduceIte, emit, select]; exact et1.levelEq)
      exact no_installation_of_level_eq_sc run hEarlier hst2.le (hLevPost.trans et2.levelEq.symm)
    exact hNoDouble st2 hst2 x st1 et1.postState et1.port et1.packet et1.tail
      et2.postState et2.port et2.packet et2.tail hLt hNoI et1.event et1.head et1.trigger et2.event et2.head et2.trigger
  · exact hEq
  · exfalso
    have hNoI : NoInstallation r x (st2 + 1) st1 := by
      have hLevPost : (r.stateAt (st2 + 1) (.inl x)).level = l := by
        have hP : r.stateAt (st2 + 1) = et2.postState := by simp only [Path.stateAt, et2.event]
        rw [hP, service_head_effect run.2 et2.event et2.head]
        rcases et2.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
        · rw [hCR]; dsimp [dispatch, followBest]
          cases (r.stateAt st2 (.inl x)).bestHop with
          | none => exact et2.levelEq
          | some q => by_cases hBr : (r.stateAt st2 (.inl x)).status q = .branch <;> (simp only [hBr, ↓reduceIte, emit, select]; exact et2.levelEq)
        · rw [hRep]; dsimp [dispatch, receiveReport]
          have hNN : ¬ (r.stateAt st2 (.inl x)).parent ≠ some et2.port := not_not.mpr hPar
          simp only [hNN, hNotS, hImp, ↓reduceIte]; dsimp [followBest]
          cases (r.stateAt st2 (.inl x)).bestHop with
          | none => exact et2.levelEq
          | some q => by_cases hBr : (r.stateAt st2 (.inl x)).status q = .branch <;> (simp only [hBr, ↓reduceIte, emit, select]; exact et2.levelEq)
      exact no_installation_of_level_eq_sc run hEarlier hst1.le (hLevPost.trans et1.levelEq.symm)
    exact hNoDouble st1 hst1 x st2 et2.postState et2.port et2.packet et2.tail
      et1.postState et1.port et1.packet et1.tail hGt hNoI et2.event et2.head et2.trigger et1.event et1.head et1.trigger

/-- Backward step for `StagingEpochTrigger r l f x st` with `st ≤ a`, returning
either `WinningParentReportAt r x st` or a parent `StagingEpochTrigger r l f y st_y`
(`st_y < st`) with `(CompletedJoinGraph W r a).Adj y x` and exact numerical
`bestWeight` monotonicity (NO `ChangeRootWeightObstruction`!). -/
private theorem stagingEpochTrigger_backward_step
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f x st} (hstLe : st ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hCRPar : ∀ k ≤ a, ChangeRootFromParentAt W r k)
    (et : StagingEpochTrigger r l f x st) :
    WinningParentReportAt r x st ∨
      ∃ y st_y, st_y < st ∧ ∃ _ : StagingEpochTrigger r l f y st_y,
        ∃ e, W.source e = y ∧ W.target e = x ∧
          (e, Packet.changeRoot) ∈ (r.stateAt (st_y + 1) (.inl y)).outbox ∧
          (CompletedJoinGraph W r a).Adj y x ∧
          candidateWeight (r.stateAt st (.inl x)).bestWeight ≤
            candidateWeight (r.stateAt st_y (.inl y)).bestWeight := by
  rcases et.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
  · right
    have hHdCR : (r.stateAt st (.inl x)).inbox = (et.port, .changeRoot) :: et.tail := hCR ▸ et.head
    obtain ⟨_, orig_cr, hWireCr, _, s_rep, d_rep, a_bh, st_y, u_rep, _, u_a, u_y, v,
      tail_a, _, p_y, m_y, tail_y, hsLtD, hdLtA, haLtSty, hstyLtScr, hscrLtSt,
      hNoInstX, hNoInstY, hSendRep, _, hMatchRep, hEvA, hOccA, hHdA, hNonParA, hEvY, hHdY, hTrigY, hWinY⟩ :=
      hCRPar st hstLe x et.port et.postState et.tail et.event hHdCR
    set y := W.target et.port
    set e := W.reverse et.port
    have hSrcPort : W.source et.port = x := (inbox_packet_has_receive run st (et.head ▸ List.mem_cons_self ..)).1
    have hSrcE : W.source e = y := W.source_reverse et.port
    have hTgtE : W.target e = x := by rw [W.target_reverse, hSrcPort]
    have hDebA : ChildReportDebit r y a_bh := ⟨e, some v, u_a, tail_a, hEvA, hHdA, hNonParA⟩
    obtain ⟨orig⟩ := (hEarlier a_bh (by omega)).ext.boundary.origins y hDebA
    have hErA := (inbox_occurrences_erase W.toLinks run y a_bh).symm
    rw [orig.debit.head, List.map_cons, hHdA] at hErA
    injection hErA with hPairA _
    have hPortA : orig.debit.port = e := (congrArg Prod.fst hPairA).symm
    have hReqLtA0 : orig.epoch.requestSend < a_bh := orig.before
    have hAdjYX : (CompletedJoinGraph W r a).Adj y x := by
      have hEvS := orig.epoch.sendEvent
      have hA1 := (hEarlier orig.epoch.requestSend (by omega)).ext.boundary.completedInitiate
        orig.debit.port _ _ _ _ hEvS
      rw [hPortA, hSrcE, hTgtE] at hA1
      exact completed_join_graph_mono W (by omega) hA1
    have hMetaX := metadata_preserved_without_installation run (by omega : s_rep ≤ st) hNoInstX
    have hLevSrep : (r.stateAt s_rep (.inl x)).level = l := hMetaX.2.1.symm.trans et.levelEq
    have hCoreSrep : (r.stateAt s_rep (.inl x)).core = some f := hMetaX.1.symm.trans et.coreEq
    have hSrepEq : orig.debit.sentAt = s_rep := by
      have hL1 := orig.debit.head; rw [hOccA] at hL1
      injection hL1 with hPair _
      have hDelEq : orig.debit.deliveredAt = d_rep := (Prod.mk.inj hPair).1.symm
      have hOrd1 := orig.debit.matchOrdinal
      rw [hPortA, W.reverse_reverse, hDelEq] at hOrd1
      have hSend1 := orig.debit.sendEvent
      rw [hPortA, W.reverse_reverse] at hSend1
      exact wire_occurrence_send_unique hSend1 hSendRep hOrd1 hMatchRep
    -- `orig.epoch` has `(l, f)` since `x` installed `orig.epoch` and had `NoInstallation` up to `s_rep`.
    have hTgtPort : W.target orig.debit.port = x := by rw [hPortA, hTgtE]
    have hStabX : NoInstallation r x (orig.epoch.installation + 1) s_rep := by
      have h := orig.epoch.stable; rwa [hSrepEq, hTgtPort] at h
    have hInstPost : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by
      have hE := orig.epoch.installationEvent; simp only [Path.stateAt, hE]
    have hInstEvX : r.events.get? orig.epoch.installation = some (.internal x (), orig.epoch.installedState) := by
      have h := orig.epoch.installationEvent; rwa [hTgtPort] at h
    have hInstInX : (r.stateAt orig.epoch.installation (.inl x)).inbox =
        (et.port, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
          orig.epoch.installationLabels.map Prod.snd := by
      have hEr := (inbox_occurrences_erase W.toLinks run x orig.epoch.installation).symm
      have hOcc := orig.epoch.installationHead
      rw [hTgtPort, hPortA, W.reverse_reverse] at hOcc
      rw [hOcc, List.map_cons] at hEr; exact hEr
    have hMetaInst := metadata_preserved_without_installation run
      (Nat.succ_le_of_lt (hSrepEq ▸ orig.epoch.beforeReport)) hStabX
    have hEpochL : orig.epoch.level = l := by
      have hL1 : (r.stateAt (orig.epoch.installation + 1) (.inl x)).level = orig.epoch.level := by
        rw [hInstPost, service_head_effect run.2 hInstEvX hInstInX]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      rw [← hL1, ← hMetaInst.2.1, hLevSrep]
    have hEpochF : orig.epoch.core = f := by
      have hC1 : (r.stateAt (orig.epoch.installation + 1) (.inl x)).core = some orig.epoch.core := by
        rw [hInstPost, service_head_effect run.2 hInstEvX hInstInX]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
      have hEq : some orig.epoch.core = some f := by rw [← hC1, ← hMetaInst.1, hCoreSrep]
      injection hEq
    -- `y` at `orig.epoch.requestSend` has `(l, some f)`!
    set s_req := orig.epoch.requestSend
    have hsReqLtA : s_req < a_bh := orig.before
    obtain ⟨e_cs, l_cs, f_cs, t_cs, hSendCs, hSrcCs, hLevCs⟩ := orig.counted
    have hReqSend := orig.epoch.sendEvent
    rw [hReqSend] at hSendCs
    injection hSendCs with hPairCs; injection hPairCs with hActCs _
    injection hActCs with hECs hPktCs; injection hPktCs with hLCs _ hModeCs
    have hLevReq : (r.stateAt s_req (.inl y)).level = l := by rw [← hLevCs, ← hLCs, hEpochL]
    have hCoreReq : (r.stateAt s_req (.inl y)).core = some f := by
      rw [hModeCs] at hReqSend
      rcases sent_initiate_advertises_current_tag_or_successor run hReqSend with ⟨hC, _⟩ | ⟨hSucc, _⟩
      · have hSrc : W.source orig.debit.port = y := by rw [hECs]; exact hSrcCs
        rw [hEpochF, hSrc] at hC; exact hC
      · have hSrc : W.source orig.debit.port = y := by rw [hECs]; exact hSrcCs
        rw [hSrc] at hSucc; omega
    -- Prove `NoInstallation r y s_req a_bh` (if `y` installed before `a_bh`, `y` exited `(l, some f)`, contradicting earlier GHS!).
    have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
    have hNoDouble : ∀ k < a, NoDoubleTriggerAt r k := fun k hk => (hMaster k hk).1
    have hCRParLt : ∀ k < a, ChangeRootFromParentAt W r k := fun k hk => (hMaster k hk).2.1
    have hFreshAll : ∀ k < a, FreshWinningPeerReportAt W r k := fun k hk => (hMaster k hk).2.2
    have hInstLtSrep : orig.epoch.installation < s_rep := hSrepEq ▸ orig.epoch.beforeReport
    have hlPos : 0 < l := by
      have hStr := strict_initiate_wave_strict_install run (hEarlier orig.epoch.installation (by omega)).wave hInstInX
      omega
    have hNoInstReqA : NoInstallation r y s_req a_bh := by
      classical
      by_contra hHasY
      have hExY : ∃ z_y, s_req ≤ z_y ∧ z_y < a_bh ∧
          ∃ u_zy q_zy l_zy f_zy m_zy tl_zy,
            r.events.get? z_y = some (.internal y (), u_zy) ∧
            (r.stateAt z_y (.inl y)).inbox = (q_zy, .initiate l_zy f_zy m_zy) :: tl_zy := by
        unfold NoInstallation at hHasY; push Not at hHasY; exact hHasY
      let z_y := Nat.find hExY
      obtain ⟨hsLeZy, hzyLtA, u_zy, q_zy, l_zy, f_zy, m_zy, tl_zy, hEvZy, hHdZy⟩ := Nat.find_spec hExY
      have hNoInstSZy : NoInstallation r y s_req z_y := fun k hk1 hk2 u' q' l' f' m' tl' hE hH =>
        Nat.find_min hExY hk2 ⟨hk1, by omega, u', q', l', f', m', tl', hE, hH⟩
      have hMetaZy := metadata_preserved_without_installation run hsLeZy hNoInstSZy
      have hLevZy : (r.stateAt z_y (.inl y)).level = l := hMetaZy.2.1.trans hLevReq
      have hCoreZy : (r.stateAt z_y (.inl y)).core = some f := hMetaZy.1.trans hCoreReq
      obtain ⟨_, _, _, _, s_c', _, _, hSrcMin', hSendC', hCoreC'⟩ :=
        wave_boundary_fragment_exit_at_connect run distinct onePort (le_refl a) (by omega : z_y < a) hlPos
          hEarlier forestA hNoDouble hCRParLt hFreshAll hLevZy hCoreZy hEvZy hHdZy
      obtain ⟨k_w', _, x_w', hWin', hLevW', hCoreW'⟩ :=
        wave_boundary_connect_has_earlier_winning_report run (le_refl a) (by omega : s_c' < a) hlPos
          hEarlier hCRParLt hSendC' (by rwa [hSrcMin'])
      exact wave_boundary_winning_report_excludes_counted_debit run distinct onePort (le_refl a)
        (by omega : k_w' < a) (by omega : a_bh < a) (by omega : k_w' ≤ a_bh) hlPos
        hEarlier forestA hNoDouble hCRParLt hFreshAll hWin' hLevW' hCoreW' orig hEpochL hEpochF
    have hNoInstReqSty : NoInstallation r y s_req st_y := fun k hk1 hk2 => by
      by_cases hkA : k < a_bh
      · exact hNoInstReqA k hk1 hkA
      · exact hNoInstY k (by omega) hk2
    have hMetaSty := metadata_preserved_without_installation run (by omega : s_req ≤ st_y) hNoInstReqSty
    have hLevSty : (r.stateAt st_y (.inl y)).level = l := hMetaSty.2.1.trans hLevReq
    have hCoreSty : (r.stateAt st_y (.inl y)).core = some f := hMetaSty.1.trans hCoreReq
    have hPostSty : r.stateAt (st_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
    have hOutSty : (e, Packet.changeRoot) ∈ (r.stateAt (st_y + 1) (.inl y)).outbox :=
      hWinY (st_y + 1) (Nat.lt_succ_self st_y) hstyLtScr
    -- Now prove the exact numerical `bestWeight` bound: `bestWeight(st, x) ≤ bestWeight(st_y, y)`!
    have hBestSty : (r.stateAt st_y (.inl y)).bestHop = some e := by
      have hEmptyY : (r.stateAt st_y (.inl y)).outbox = [] := by
        have hP := (run.2 st_y (.internal y ()) u_y hEvY).2 (.inl y)
        unfold Participates at hP; split at hP
        · rename_i hAbs
          simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
        · exact hP.2.2.2.2.1
      have hOutU : (e, Packet.changeRoot) ∈ (u_y (.inl y)).outbox := hPostSty ▸ hOutSty
      rw [service_head_effect run.2 hEvY hHdY] at hOutU
      have hF : ∀ (s : State Port), s.outbox = [] → (e, Packet.changeRoot) ∈ (followBest s).outbox → s.bestHop = some e := by
        intro s hE hm; dsimp [followBest] at hm
        cases hB : s.bestHop with
        | none => rw [hB] at hm; dsimp only at hm; rw [hE] at hm; cases hm
        | some q =>
          rw [hB] at hm; dsimp only at hm
          by_cases hBr : s.status q = .branch
          · simp only [hBr, ↓reduceIte, emit, hE, List.nil_append, List.mem_singleton, Prod.mk.injEq] at hm
            rw [hm.1]
          · simp only [hBr, ↓reduceIte, emit, select, hE, List.nil_append, List.mem_singleton, Prod.mk.injEq] at hm
            cases hm.2
      rcases hTrigY with hCRy | ⟨vy, hRepy, hPary, hNotSy, hImpy⟩
      · rw [hCRy] at hOutU; dsimp [dispatch] at hOutU; exact hF {r.stateAt st_y (.inl y) with inbox := tail_y} hEmptyY hOutU
      · rw [hRepy] at hOutU; dsimp [dispatch, receiveReport] at hOutU
        have hNN : ¬ (r.stateAt st_y (.inl y)).parent ≠ some p_y := not_not.mpr hPary
        simp only [hNN, hNotSy, hImpy, ↓reduceIte] at hOutU
        exact hF {r.stateAt st_y (.inl y) with inbox := tail_y} hEmptyY hOutU
    have hWeightLe : candidateWeight (r.stateAt st (.inl x)).bestWeight ≤
        candidateWeight (r.stateAt st_y (.inl y)).bestWeight := by
      obtain ⟨j_bh, hjbhLt, u_bh, tl_bh, hEvBh, hNoInstBh, hArmBh⟩ :=
        best_hop_has_uninterrupted_origin run hBestSty
      rcases hArmBh with ⟨hHdAcc, _⟩ | ⟨v', hHdRep', hNonPar', hBwEq⟩
      · -- Accept arm on `e` at `j_bh < st_y`: impossible since `e` has `orig` in `(l, some f)`.
        exfalso
        have hMemAcc : (e, Packet.accept) ∈ (r.stateAt j_bh (.inl y)).inbox := hHdAcc ▸ List.mem_cons_self ..
        have hSlotAcc : (r.stateAt j_bh (.inl y)).testing = some e :=
          (buffered_test_reply_matches W.toLinks run j_bh hMemAcc rfl (hEarlier j_bh (by omega)).ext.boundary.counts).2
        have hMetaBh := metadata_preserved_without_installation run hjbhLt.le hNoInstBh
        have hLevBh : (r.stateAt j_bh (.inl y)).level = l := hMetaBh.2.1.symm.trans hLevSty
        have hCoreBh : (r.stateAt j_bh (.inl y)).core = some f := hMetaBh.1.symm.trans hCoreSty
        -- Show `e` is unrejected for all `k ≤ j_bh`!
        have hUnrejBh : ∀ k ≤ j_bh, (r.stateAt k (.inl y)).status e ≠ .rejected := by
          by_cases hBrBh : (r.stateAt j_bh (.inl y)).status e = .branch
          · obtain ⟨promo⟩ := active_branch_has_live_promotion run j_bh y e hSlotAcc hBrBh
            intro k hk
            by_cases hGe : promo.index ≤ k
            · exact active_port_unrejected_invariant.stateAt run k y e (promo.liveThrough k hGe hk)
            · have hBasicP : (r.stateAt promo.index (.inl y)).status e = .basic := by
                cases hSt : (r.stateAt promo.index (.inl y)).status e with
                | basic => rfl
                | branch => exact (promo.beforeBranch hSt).elim
                | rejected =>
                  exact (active_port_unrejected_invariant.stateAt run promo.index y e
                    (promo.liveThrough promo.index (le_refl _) promo.prior.le) hSt).elim
              intro hRej
              exact nonbasic_persists run.2 (by omega : k ≤ promo.index) (by rw [hRej]; simp) hBasicP
          · have hBasicBh : (r.stateAt j_bh (.inl y)).status e = .basic := by
              cases hSt : (r.stateAt j_bh (.inl y)).status e with
              | basic => rfl
              | branch => exact (hBrBh hSt).elim
              | rejected => exact (active_port_unrejected_invariant.stateAt run j_bh y e hSlotAcc hSt).elim
            intro k hk hRej
            exact nonbasic_persists run.2 hk (by rw [hRej]; simp) hBasicBh
        obtain ⟨xchg, _, hLiveX, _⟩ := buffered_unrejected_accept_has_live_exchange run hMemAcc hUnrejBh
          (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
        have hNoInstXA : NoInstallation r y xchg.testSend j_bh := by
          intro k hlo hhi u_k q_k l_k f_k mode_k tl_k evK hdK
          have hSlotK := hLiveX k hlo hhi.le
          cases mode_k with
          | settled =>
            have hQ := (hEarlier k (by omega)).ext.quietWave y q_k l_k f_k u_k tl_k evK hdK
            rw [hSlotK] at hQ; cases hQ.1
          | searching =>
            have hPostK : r.stateAt (k + 1) = u_k := by simp only [Path.stateAt, evK]
            have hBefore := (hEarlier k (by omega)).ext.boundary.counts
            have hAfter : ProbeMessageInvariant W.toLinks u_k := hPostK ▸ (hEarlier (k + 1) (by omega)).ext.boundary.counts
            exact (searching_initiate_preserves_iff_no_owned_slot W.toLinks run evK hdK hBefore).1
              hAfter e hSrcE hSlotK
        have hEqXA : (r.stateAt j_bh (.inl y)).level = xchg.testLevel ∧
            (r.stateAt j_bh (.inl y)).core = xchg.testCore := by
          by_contra hNe
          have hChg : (r.stateAt j_bh (.inl y)).level ≠ xchg.testLevel ∨
              (r.stateAt j_bh (.inl y)).core ≠ xchg.testCore := by
            by_cases hl : (r.stateAt j_bh (.inl y)).level = xchg.testLevel
            · exact Or.inr (fun hc => hNe ⟨hl, hc⟩)
            · exact Or.inl hl
          obtain ⟨k, hlo, hhi, u, q, l_k, f_k, mode_k, tail, ev, head⟩ := xchg.tag_change_requires_installation run hChg
          exact hNoInstXA k hlo hhi u q l_k f_k mode_k tail ev head
        have hTL : xchg.testLevel = l := hEqXA.1.symm.trans hLevBh
        have hTC : xchg.testCore = some f := hEqXA.2.symm.trans hCoreBh
        have hWakeLevRep : (wake (W.incident x) W.weight
            {r.stateAt xchg.replyService (.inl x) with inbox := xchg.replyTail}).level =
            (r.stateAt xchg.replyService (.inl x)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run xchg.replyService x
              (sleeping_core_invariant.stateAt run xchg.replyService x hAsl))
        have hWakeCoreRep : (wake (W.incident x) W.weight
            {r.stateAt xchg.replyService (.inl x) with inbox := xchg.replyTail}).core =
            (r.stateAt xchg.replyService (.inl x)).core := by
          unfold wake; split; · cases least _ _ <;> rfl
          · rfl
        have hReplyReady : l ≤ (r.stateAt xchg.replyService (.inl x)).level := by
          have hR := xchg.replyReady; rw [hTgtE, hWakeLevRep, hTL] at hR; exact hR
        have hReplyForeign : (r.stateAt xchg.replyService (.inl x)).core ≠ some f := by
          have hF := xchg.replyForeign; rw [hTgtE, hWakeCoreRep, hTC] at hF; exact Ne.symm hF
        have hRepLtSt : xchg.replyService < st := by
          have h1 := xchg.timeSend; have h2 := xchg.timeDelivery; have h3 := xchg.timeBuffered; omega
        by_cases hBeforeInst : xchg.replyService ≤ orig.epoch.installation
        · have hStrict := strict_initiate_wave_strict_install run
            (hEarlier orig.epoch.installation (by omega)).wave hInstInX
          have hMono := level_mono_le_sc run x hEarlier hBeforeInst (by omega)
          omega
        · have hNoInstX2 : NoInstallation r x (orig.epoch.installation + 1) st := fun z hz1 hz2 => by
            by_cases hzS : z < s_rep
            · exact hStabX z hz1 hzS
            · exact hNoInstX z (by omega) hz2
          have hMetaRep := metadata_preserved_without_installation run
            (by omega : orig.epoch.installation + 1 ≤ xchg.replyService)
            (fun z hz1 hz2 => hNoInstX2 z hz1 (by omega))
          have hCoreRep : (r.stateAt xchg.replyService (.inl x)).core = some f := by
            have hC1 : (r.stateAt (orig.epoch.installation + 1) (.inl x)).core = some f := by
              rw [hInstPost, service_head_effect run.2 hInstEvX hInstInX]
              have hD := dispatch_initiate_stores_core (W.incident x) W.weight
                {r.stateAt orig.epoch.installation (.inl x) with inbox := orig.epoch.installationLabels.map Prod.snd}
                et.port orig.epoch.level orig.epoch.core orig.epoch.mode
              exact hD.trans (by rw [hEpochF])
            exact hMetaRep.1.trans hC1
          exact hReplyForeign hCoreRep
      · -- Report arm: `y` serviced `(e, .report (some v'))` at `j_bh < st_y` with `NoInstallation r y j_bh st_y` and `bestWeight(st_y, y) = some v'`.
        have hDeb' : ChildReportDebit r y j_bh := ⟨e, some v', u_bh, tl_bh, hEvBh, hHdRep', hNonPar'⟩
        obtain ⟨orig'⟩ := (hEarlier j_bh (by omega)).ext.boundary.origins y hDeb'
        have hEr' := (inbox_occurrences_erase W.toLinks run y j_bh).symm
        rw [orig'.debit.head, List.map_cons, hHdRep'] at hEr'
        injection hEr' with hPair' _
        have hPort' : orig'.debit.port = e := (congrArg Prod.fst hPair').symm
        have hVal' : orig'.debit.value = some v' := by
          have h := (congrArg Prod.snd hPair').symm; injection h
        have hSent' := orig'.debit.sendEvent
        rw [hPort', W.reverse_reverse, hVal'] at hSent'
        have hSnap' := sent_report_has_ready_minimum run hSent'
        rw [hSrcPort] at hSnap'
        have hBwSrep' : (r.stateAt orig'.debit.sentAt (.inl x)).bestWeight = some v' := hSnap'.1
        have hMetaBh := metadata_preserved_without_installation run hjbhLt.le hNoInstBh
        have hLevBh : (r.stateAt j_bh (.inl y)).level = l := hMetaBh.2.1.symm.trans hLevSty
        -- Show `NoInstallation r y orig'.epoch.requestSend j_bh` via the preceding GHS lemma + earlier GHS!
        have hReq' := orig'.epoch.sendEvent
        obtain ⟨e_cs', l_cs', f_cs', t_cs', hS2', hSrcCs', hL2'⟩ := orig'.counted
        rw [hReq'] at hS2'
        injection hS2' with hP2'; injection hP2' with hA2' _
        injection hA2' with hECs' hPkt2'; injection hPkt2' with hL2'' _ hMode2'
        have hLevReq' : (r.stateAt orig'.epoch.requestSend (.inl y)).level = orig'.epoch.level := by rw [← hL2', ← hL2'']
        have hCoreReq' : (r.stateAt orig'.epoch.requestSend (.inl y)).core = some orig'.epoch.core := by
          rw [hMode2'] at hReq'
          rcases sent_initiate_advertises_current_tag_or_successor run hReq' with ⟨hC, _⟩ | ⟨hSucc, _⟩
          · have hSrc : W.source orig'.debit.port = y := by rw [hECs']; exact hSrcCs'
            rw [hSrc] at hC; exact hC
          · have hSrc : W.source orig'.debit.port = y := by rw [hECs']; exact hSrcCs'
            rw [hSrc] at hSucc; omega
        have hInstIn' : (r.stateAt orig'.epoch.installation (.inl x)).inbox =
            (et.port, .initiate orig'.epoch.level orig'.epoch.core orig'.epoch.mode) ::
              orig'.epoch.installationLabels.map Prod.snd := by
          have hEr := (inbox_occurrences_erase W.toLinks run x orig'.epoch.installation).symm
          have hOcc := orig'.epoch.installationHead
          have hTgtP' : W.target orig'.debit.port = x := by rw [hPort', hTgtE]
          rw [hTgtP', hPort', W.reverse_reverse] at hOcc
          rw [hOcc, List.map_cons] at hEr; exact hEr
        have hlPos' : 0 < orig'.epoch.level := by
          have hStr := strict_initiate_wave_strict_install run
            (hEarlier orig'.epoch.installation (by
              have h1 := orig'.epoch.beforeReport
              have h2 := orig'.debit.sendBeforeDelivery
              have h3 := orig'.debit.deliveryBeforeService
              omega)).wave hInstIn'
          omega
        have hNoInstReq' : NoInstallation r y orig'.epoch.requestSend j_bh := by
          classical
          by_contra hHasY
          have hExY : ∃ z_y, orig'.epoch.requestSend ≤ z_y ∧ z_y < j_bh ∧
              ∃ u_zy q_zy l_zy f_zy m_zy tl_zy,
                r.events.get? z_y = some (.internal y (), u_zy) ∧
                (r.stateAt z_y (.inl y)).inbox = (q_zy, .initiate l_zy f_zy m_zy) :: tl_zy := by
            unfold NoInstallation at hHasY; push Not at hHasY; exact hHasY
          let z_y := Nat.find hExY
          obtain ⟨hsLeZy, hzyLtJ, u_zy, q_zy, l_zy, f_zy, m_zy, tl_zy, hEvZy, hHdZy⟩ := Nat.find_spec hExY
          have hNoInstSZy : NoInstallation r y orig'.epoch.requestSend z_y := fun k hk1 hk2 u' q' l' f' m' tl' hE hH =>
            Nat.find_min hExY hk2 ⟨hk1, by omega, u', q', l', f', m', tl', hE, hH⟩
          have hMetaZy := metadata_preserved_without_installation run hsLeZy hNoInstSZy
          have hLevZy : (r.stateAt z_y (.inl y)).level = orig'.epoch.level := hMetaZy.2.1.trans hLevReq'
          have hCoreZy : (r.stateAt z_y (.inl y)).core = some orig'.epoch.core := hMetaZy.1.trans hCoreReq'
          obtain ⟨_, _, _, _, s_c', _, _, hSrcMin', hSendC', hCoreC'⟩ :=
            wave_boundary_fragment_exit_at_connect run distinct onePort (le_refl a) (by omega : z_y < a) hlPos'
              hEarlier forestA hNoDouble hCRParLt hFreshAll hLevZy hCoreZy hEvZy hHdZy
          obtain ⟨k_w', _, x_w', hWin', hLevW', hCoreW'⟩ :=
            wave_boundary_connect_has_earlier_winning_report run (le_refl a) (by omega : s_c' < a) hlPos'
              hEarlier hCRParLt hSendC' (by rwa [hSrcMin'])
          exact wave_boundary_winning_report_excludes_counted_debit run distinct onePort (le_refl a)
            (by omega : k_w' < a) (by omega : j_bh < a) (by omega : k_w' ≤ j_bh) hlPos'
            hEarlier forestA hNoDouble hCRParLt hFreshAll hWin' hLevW' hCoreW' orig' rfl rfl
        have hEpochL' : orig'.epoch.level = l := by
          have hM := metadata_preserved_without_installation run orig'.before.le hNoInstReq'
          rw [← hLevReq', ← hM.2.1, hLevBh]
        have hTgtP' : W.target orig'.debit.port = x := by rw [hPort', hTgtE]
        have hStabX' : NoInstallation r x (orig'.epoch.installation + 1) orig'.debit.sentAt := by
          have h := orig'.epoch.stable; rwa [hTgtP'] at h
        have hInstPost' : r.stateAt (orig'.epoch.installation + 1) = orig'.epoch.installedState := by
          have hE := orig'.epoch.installationEvent; simp only [Path.stateAt, hE]
        have hInstEvX' : r.events.get? orig'.epoch.installation = some (.internal x (), orig'.epoch.installedState) := by
          have h := orig'.epoch.installationEvent; rwa [hTgtP'] at h
        have hLevSrep' : (r.stateAt orig'.debit.sentAt (.inl x)).level = l := by
          have hM := metadata_preserved_without_installation run (Nat.succ_le_of_lt orig'.epoch.beforeReport) hStabX'
          have hL1 : (r.stateAt (orig'.epoch.installation + 1) (.inl x)).level = orig'.epoch.level := by
            rw [hInstPost', service_head_effect run.2 hInstEvX' hInstIn']; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
          rw [hM.2.1, hL1, hEpochL']
        have hsRep'LeSt : orig'.debit.sentAt ≤ st := by
          have h1 := orig'.debit.sendBeforeDelivery
          have h2 := orig'.debit.deliveryBeforeService
          omega
        have hNoInstX' := no_installation_of_level_eq_sc run hEarlier hstLe (hLevSrep'.trans et.levelEq.symm)
        have hBound := local_minimum_persists_without_installation run.2 hsRep'LeSt hNoInstX'
        rw [hBwSrep', ← hBwEq] at hBound
        exact hBound
    exact ⟨y, st_y, by omega, ⟨u_y, p_y, m_y, tail_y, hEvY, hHdY, hTrigY, hLevSty, hCoreSty⟩,
      e, hSrcE, hTgtE, hOutSty, hAdjYX, hWeightLe⟩
  · left
    exact ⟨et.port, v, et.postState, et.tail, et.event, hRep ▸ et.head, hPar, hNotS, hImp⟩

private inductive StagingTriggerChain
    (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (a l f : Nat) : Node → Nat → Prop where
  | root {u st} (hstLe : st ≤ a) (et : StagingEpochTrigger r l f u st)
      (hWin : WinningParentReportAt r u st) : StagingTriggerChain W r a l f u st
  | step {y st_y x st_x e} (hPrev : StagingTriggerChain W r a l f y st_y)
      (hstLe : st_x ≤ a) (hLt : st_y < st_x)
      (et_y : StagingEpochTrigger r l f y st_y) (et_x : StagingEpochTrigger r l f x st_x)
      (hSrc : W.source e = y) (hTgt : W.target e = x)
      (hOut : (e, Packet.changeRoot) ∈ (et_y.postState (.inl y)).outbox)
      (hAdj : (CompletedJoinGraph W r a).Adj y x)
      (hWeightLe : candidateWeight (r.stateAt st_x (.inl x)).bestWeight ≤
        candidateWeight (r.stateAt st_y (.inl y)).bestWeight) :
      StagingTriggerChain W r a l f x st_x

private theorem stagingEpochTrigger_has_chain
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hCRPar : ∀ k ≤ a, ChangeRootFromParentAt W r k) :
    ∀ st x, st ≤ a → StagingEpochTrigger r l f x st → StagingTriggerChain W r a l f x st := by
  intro st
  induction st using Nat.strong_induction_on with
  | ind st ih =>
    intro x hstLe et
    rcases stagingEpochTrigger_backward_step run distinct onePort hstLe hEarlier forestA hCRPar et with
      hWin | ⟨y, st_y, hLt, et_y, e, hSrc, hTgt, hOut, hAdj, hWLe⟩
    · exact .root hstLe et hWin
    · have hPostY : r.stateAt (st_y + 1) = et_y.postState := by simp only [Path.stateAt, et_y.event]
      exact .step (ih st_y hLt y (by omega) et_y) hstLe hLt et_y et hSrc hTgt (hPostY ▸ hOut) hAdj hWLe

omit [DecidableEq Node] in
private theorem stagingTriggerChain_to_list {a l f u st}
    (hCh : StagingTriggerChain W r a l f u st) :
    ∃ L : List (Node × Nat),
      ∃ u0 st0, L.head? = some (u0, st0) ∧ st0 ≤ a ∧
        Nonempty (StagingEpochTrigger r l f u0 st0) ∧ WinningParentReportAt r u0 st0 ∧
        L.getLast? = some (u, st) ∧
        (CompletedJoinGraph W r a).Reachable u0 u ∧
        candidateWeight (r.stateAt st (.inl u)).bestWeight ≤
          candidateWeight (r.stateAt st0 (.inl u0)).bestWeight ∧
        (∀ idx, idx + 1 < L.length →
          ∃ u1 st1 u2 st2 e,
            L[idx]? = some (u1, st1) ∧ L[idx + 1]? = some (u2, st2) ∧
            st1 < st2 ∧ st2 ≤ a ∧
            ∃ (et1 : StagingEpochTrigger r l f u1 st1) (_ : StagingEpochTrigger r l f u2 st2),
              W.source e = u1 ∧ W.target e = u2 ∧
              (e, Packet.changeRoot) ∈ (et1.postState (.inl u1)).outbox) := by
  induction hCh with
  | @root u st hstLe et hWin =>
    refine ⟨[(u, st)], u, st, rfl, hstLe, ⟨et⟩, hWin, rfl, SimpleGraph.Reachable.refl u, le_refl _, ?_⟩
    intro idx hLt; simp at hLt
  | @step y st_y x st_x e _ hstLe hLt et_y et_x hSrc hTgt hOut hAdj hWLe ih =>
    obtain ⟨L, u0, st0, hHd, hSt0Le, hEt0, hWin0, hLast, hReach0, hW0, hAdjL⟩ := ih
    have hLNe : L ≠ [] := by intro h; rw [h] at hHd; cases hHd
    refine ⟨L ++ [(x, st_x)], u0, st0, ?_, hSt0Le, hEt0, hWin0, ?_, hReach0.trans hAdj.reachable, hWLe.trans hW0, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hLNe]; exact hHd
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · intro idx hIdxLt
      rw [List.length_append, List.length_singleton] at hIdxLt
      by_cases hIn : idx + 1 < L.length
      · obtain ⟨u1, st1, u2, st2, e', h1, h2, hlt', hs2, et1', et2', hS', hT', hO'⟩ := hAdjL idx hIn
        refine ⟨u1, st1, u2, st2, e', ?_, ?_, hlt', hs2, et1', et2', hS', hT', hO'⟩
        · rw [List.getElem?_append_left (by omega)]; exact h1
        · rw [List.getElem?_append_left hIn]; exact h2
      · have hIdxEq : idx = L.length - 1 := by omega
        have hLastElem : L[idx]? = some (y, st_y) := by
          rw [hIdxEq, ← List.getLast?_eq_getElem?]; exact hLast
        have hNextElem : (L ++ [(x, st_x)])[idx + 1]? = some (x, st_x) := by
          rw [List.getElem?_append_right (by omega)]
          have hZero : idx + 1 - L.length = 0 := by omega
          rw [hZero]; rfl
        have hPrevElem : (L ++ [(x, st_x)])[idx]? = some (y, st_y) := by
          rw [List.getElem?_append_left (by omega)]; exact hLastElem
        exact ⟨y, st_y, x, st_x, e, hPrevElem, hNextElem, hLt, hstLe, et_y, et_x, hSrc, hTgt, hOut⟩

/-- Under `distinct`, `onePort`, `WaveBoundaryCertificate < a`, and acyclic
`BranchGraph` at `a`, for any positive level `l > 0` and core `f`, at most one
`(e, .connect l)` staging with sender core `some f` can occur strictly before `a`. -/
theorem wave_boundary_at_most_one_connect_staging_before
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f st1 st2 : Nat} {e1 e2 : Port} {act1 act2 : Action Node Port} {u1 u2 : Config Node Port}
    (hst1 : st1 < a) (hst2 : st2 < a) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (ev1 : r.events.get? st1 = some (act1, u1))
    (hAbs1 : (e1, Packet.connect l) ∉ (r.stateAt st1 (.inl (W.source e1))).outbox)
    (hQue1 : (e1, Packet.connect l) ∈ (u1 (.inl (W.source e1))).outbox)
    (hCore1 : (r.stateAt st1 (.inl (W.source e1))).core = some f)
    (ev2 : r.events.get? st2 = some (act2, u2))
    (hAbs2 : (e2, Packet.connect l) ∉ (r.stateAt st2 (.inl (W.source e2))).outbox)
    (hQue2 : (e2, Packet.connect l) ∈ (u2 (.inl (W.source e2))).outbox)
    (hCore2 : (r.stateAt st2 (.inl (W.source e2))).core = some f) :
    st1 = st2 ∧ e1 = e2 := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDouble : ∀ k < a, NoDoubleTriggerAt r k := fun k hk => (hMaster k hk).1
  have hFreshAll : ∀ k < a, FreshWinningPeerReportAt W r k := fun k hk => (hMaster k hk).2.2
  have hCRParAll : ∀ k ≤ a, ChangeRootFromParentAt W r k := fun k hk => by
    by_cases hLt : k < a
    · exact (hMaster k hLt).2.1
    · have hEq : k = a := by omega
      subst hEq
      exact wave_boundary_changeRoot_from_parent_at_boundary run distinct onePort hEarlier forestA
  obtain ⟨p1, m1, tl1, hAct1, hHd1, hTrig1, _, _, hLev1⟩ := connect_staging_positive_is_trigger run hlPos ev1 hAbs1 hQue1
  obtain ⟨p2, m2, tl2, hAct2, hHd2, hTrig2, _, _, hLev2⟩ := connect_staging_positive_is_trigger run hlPos ev2 hAbs2 hQue2
  subst hAct1; subst hAct2
  let et1 : StagingEpochTrigger r l f (W.source e1) st1 := ⟨u1, p1, m1, tl1, ev1, hHd1, hTrig1, hLev1, hCore1⟩
  let et2 : StagingEpochTrigger r l f (W.source e2) st2 := ⟨u2, p2, m2, tl2, ev2, hHd2, hTrig2, hLev2, hCore2⟩
  have hCh1 := stagingEpochTrigger_has_chain run distinct onePort hEarlier forestA hCRParAll st1 (W.source e1) hst1.le et1
  have hCh2 := stagingEpochTrigger_has_chain run distinct onePort hEarlier forestA hCRParAll st2 (W.source e2) hst2.le et2
  obtain ⟨L1, u0, st0, hHdL1, _, ⟨et0⟩, hWin0, hLast1, _, _, hAdj1⟩ := stagingTriggerChain_to_list hCh1
  obtain ⟨L2, v0, tt0, hHdL2, _, ⟨etv0⟩, hWinv0, hLast2, _, _, hAdj2⟩ := stagingTriggerChain_to_list hCh2
  have hSt0Lt : st0 < a := by
    have hLe : st0 ≤ st1 := by
      have hMono : ∀ k, k < L1.length → ∀ w t, L1[k]? = some (w, t) → st0 ≤ t := by
        intro k; induction k with
        | zero =>
          intro _ w t hEq; rw [← List.head?_eq_getElem?, hHdL1] at hEq
          injection hEq with hP; injection hP with _ ht; omega
        | succ k ih =>
          intro hk w t hEq
          obtain ⟨u1', s1', u2', s2', _, h1, h2, hlt', _, _, _, _, _, _⟩ := hAdj1 k hk
          rw [h2] at hEq; injection hEq with hP; injection hP with _ ht
          have hPrev := ih (by omega) u1' s1' h1; omega
      have hPos : 0 < L1.length := by cases L1 with | nil => simp at hHdL1 | cons _ _ => simp
      exact hMono (L1.length - 1) (by omega) (W.source e1) st1 (by rw [← List.getLast?_eq_getElem?]; exact hLast1)
    omega
  have hTt0Lt : tt0 < a := by
    have hLe : tt0 ≤ st2 := by
      have hMono : ∀ k, k < L2.length → ∀ w t, L2[k]? = some (w, t) → tt0 ≤ t := by
        intro k; induction k with
        | zero =>
          intro _ w t hEq; rw [← List.head?_eq_getElem?, hHdL2] at hEq
          injection hEq with hP; injection hP with _ ht; omega
        | succ k ih =>
          intro hk w t hEq
          obtain ⟨u1', s1', u2', s2', _, h1, h2, hlt', _, _, _, _, _, _⟩ := hAdj2 k hk
          rw [h2] at hEq; injection hEq with hP; injection hP with _ ht
          have hPrev := ih (by omega) u1' s1' h1; omega
      have hPos : 0 < L2.length := by cases L2 with | nil => simp at hHdL2 | cons _ _ => simp
      exact hMono (L2.length - 1) (by omega) (W.source e2) st2 (by rw [← List.getLast?_eq_getElem?]; exact hLast2)
    omega
  have hL1Lt : ∀ k, k < L1.length → ∀ w t, L1[k]? = some (w, t) → t < a := by
    intro k hk w t hEq
    have hTailLe : ∀ d, k + d < L1.length → ∀ w' t', L1[k + d]? = some (w', t') → t ≤ t' := by
      intro d; induction d with
      | zero => intro _ w' t' hE'; rw [Nat.add_zero, hEq] at hE'; injection hE' with hP; injection hP with _ ht; omega
      | succ d ih =>
        intro hd w' t' hE'
        obtain ⟨u1', s1', u2', s2', _, h1, h2, hlt', _, _, _, _, _, _⟩ := hAdj1 (k + d) (by omega)
        rw [← Nat.add_assoc] at hE'; rw [h2] at hE'; injection hE' with hP; injection hP with _ ht
        have hPrev := ih (by omega) u1' s1' h1; omega
    have hPos : 0 < L1.length := by omega
    have hLe := hTailLe (L1.length - 1 - k) (by omega) (W.source e1) st1
      (by rw [show k + (L1.length - 1 - k) = L1.length - 1 by omega, ← List.getLast?_eq_getElem?]; exact hLast1)
    omega
  have hL2Lt : ∀ k, k < L2.length → ∀ w t, L2[k]? = some (w, t) → t < a := by
    intro k hk w t hEq
    have hTailLe : ∀ d, k + d < L2.length → ∀ w' t', L2[k + d]? = some (w', t') → t ≤ t' := by
      intro d; induction d with
      | zero => intro _ w' t' hE'; rw [Nat.add_zero, hEq] at hE'; injection hE' with hP; injection hP with _ ht; omega
      | succ d ih =>
        intro hd w' t' hE'
        obtain ⟨u1', s1', u2', s2', _, h1, h2, hlt', _, _, _, _, _, _⟩ := hAdj2 (k + d) (by omega)
        rw [← Nat.add_assoc] at hE'; rw [h2] at hE'; injection hE' with hP; injection hP with _ ht
        have hPrev := ih (by omega) u1' s1' h1; omega
    have hPos : 0 < L2.length := by omega
    have hLe := hTailLe (L2.length - 1 - k) (by omega) (W.source e2) st2
      (by rw [show k + (L2.length - 1 - k) = L2.length - 1 by omega, ← List.getLast?_eq_getElem?]; exact hLast2)
    omega
  have hHeadMatch : u0 = v0 ∧ st0 = tt0 :=
    wave_boundary_at_most_one_winning_report_per_core run distinct onePort
      hSt0Lt hTt0Lt hEarlier forestA (hFreshAll st0 hSt0Lt) (hFreshAll tt0 hTt0Lt)
      hWin0 hWinv0 et0.levelEq etv0.levelEq et0.coreEq etv0.coreEq
  have hPrefixEq : ∀ k, k < L1.length → k < L2.length → L1[k]? = L2[k]? := by
    intro k; induction k with
    | zero =>
      intro _ _
      rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?, hHdL1, hHdL2, hHeadMatch.1, hHeadMatch.2]
    | succ k ih =>
      intro h1 h2
      have hPrev := ih (by omega) (by omega)
      obtain ⟨u1', s1', u2', s2', e1', h1k, h1s, _, _, et1', et2', hS1', hT1', hO1'⟩ := hAdj1 k h1
      obtain ⟨v1', t1', v2', t2', e2', h2k, h2s, _, _, et3', et4', hS2', hT2', hO2'⟩ := hAdj2 k h2
      rw [h1k, h2k] at hPrev
      injection hPrev with hPair; injection hPair with huEq hsEq
      subst huEq; subst hsEq
      have hPostEq : et1'.postState = et3'.postState := by
        have h := et1'.event.symm.trans et3'.event; injection h with hP; injection hP with _ hPost
      rw [hPostEq] at hO1'
      have hEEq : e1' = e2' := (stagingEpochTrigger_outbox_unique run et3' hO1' hO2').1
      have hU2Eq : u2' = v2' := by rw [← hT1', hEEq, hT2']
      subst hU2Eq
      have hs2Lt : s2' < a := hL1Lt (k + 1) h1 u2' s2' h1s
      have ht2Lt : t2' < a := hL2Lt (k + 1) h2 u2' t2' h2s
      have hSt2Eq : s2' = t2' := stagingEpochTrigger_unique_at_node run hs2Lt ht2Lt hEarlier hNoDouble et2' et4'
      rw [h1s, h2s, hSt2Eq]
  have hL1Pos : 0 < L1.length := by cases L1 with | nil => simp at hHdL1 | cons _ _ => simp
  have hL2Pos : 0 < L2.length := by cases L2 with | nil => simp at hHdL2 | cons _ _ => simp
  have hLenEq : L1.length = L2.length := by
    rcases lt_trichotomy L1.length L2.length with hLt | hEq | hGt
    · exfalso
      have hAtEnd := hPrefixEq (L1.length - 1) (by omega) (by omega)
      have hLast1' : L1[L1.length - 1]? = some (W.source e1, st1) := by rw [← List.getLast?_eq_getElem?]; exact hLast1
      obtain ⟨v1', t1', _, _, e2', h2k, _, _, _, et3', _, _, _, hO2'⟩ := hAdj2 (L1.length - 1) (by omega)
      rw [hLast1', h2k] at hAtEnd
      injection hAtEnd with hPair; injection hPair with huEq hsEq; subst huEq; subst hsEq
      have hPostEq : et3'.postState = et1.postState := by
        have h := et3'.event.symm.trans et1.event; injection h with hP; injection hP with _ hPost
      rw [hPostEq] at hO2'
      cases (stagingEpochTrigger_outbox_unique run et1 hQue1 hO2').2
    · exact hEq
    · exfalso
      have hAtEnd := hPrefixEq (L2.length - 1) (by omega) (by omega)
      have hLast2' : L2[L2.length - 1]? = some (W.source e2, st2) := by rw [← List.getLast?_eq_getElem?]; exact hLast2
      obtain ⟨u1', s1', _, _, e1', h1k, _, _, _, et1', _, _, _, hO1'⟩ := hAdj1 (L2.length - 1) (by omega)
      rw [hLast2', h1k] at hAtEnd
      injection hAtEnd with hPair; injection hPair with huEq hsEq; subst huEq; subst hsEq
      have hPostEq : et1'.postState = et2.postState := by
        have h := et1'.event.symm.trans et2.event; injection h with hP; injection hP with _ hPost
      rw [hPostEq] at hO1'
      cases (stagingEpochTrigger_outbox_unique run et2 hQue2 hO1').2
  have hLastEq : some (W.source e1, st1) = some (W.source e2, st2) := by
    rw [← hLast1, ← hLast2, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, hLenEq]
    exact hPrefixEq (L2.length - 1) (by omega) (by omega)
  injection hLastEq with hPair; injection hPair with hSrcEq hStEq
  subst hStEq
  have hPostEq : et1.postState = et2.postState := by
    have h := et1.event.symm.trans et2.event; injection h with hP; injection hP with _ hPost
  have hOut1' : (e1, Packet.connect l) ∈ (et2.postState (.inl (W.source e2))).outbox := by
    have hCast : et1.postState (.inl (W.source e1)) = et2.postState (.inl (W.source e2)) := by rw [hPostEq, hSrcEq]
    exact hCast ▸ hQue1
  exact ⟨rfl, (stagingEpochTrigger_outbox_unique run et2 hOut1' hQue2).1⟩

/-- Helper: if `completedLevels W r j x = 0`, then `x` is isolated in
`CompletedJoinGraph W r j` (any node reachable from `x` equals `x`). -/
private theorem completed_level_zero_isolated_sc
    {j : Nat} {x y : Node}
    (hZero : completedLevels W r j x = 0)
    (hReach : (CompletedJoinGraph W r j).Reachable x y) : x = y := by
  by_contra hNe
  have hHasAdj : ∃ z, (CompletedJoinGraph W r j).Adj x z := by
    obtain ⟨w⟩ := hReach
    cases w with
    | nil => exact (hNe rfl).elim
    | @cons _ z _ hAdj _ => exact ⟨z, hAdj⟩
  obtain ⟨z, hAdj⟩ := hHasAdj
  -- `hAdj` means some edge incident to `x` completed at `k < j`, pushing `completedLevels` at `k + 1` to ≥ 1!
  have hPos : 0 < completedLevels W r j x := by
    have hExK : ∃ k < j, completedLevels W r (k + 1) x > 0 := by
      -- Walk back to the earliest `k < j` where `(CompletedJoinGraph W r (k + 1)).Adj x z`:
      have hEx : ∃ k, k < j ∧ (CompletedJoinGraph W r (k + 1)).Adj x z := by
        rcases hAdj with ⟨e, hS, hT, k, hkLt, hDone⟩ | ⟨e, hS, hT, k, hkLt, hDone⟩
        · exact ⟨k, hkLt, Or.inl ⟨e, hS, hT, k, Nat.lt_succ_self k, hDone⟩⟩
        · exact ⟨k, hkLt, Or.inr ⟨e, hS, hT, k, Nat.lt_succ_self k, hDone⟩⟩
      classical
      let k0 := Nat.find hEx
      obtain ⟨hk0Lt, hAdj1⟩ := Nat.find_spec hEx
      have hNot0 : ¬ (CompletedJoinGraph W r k0).Adj x z := by
        intro hA0
        rcases hA0 with ⟨e, hS, hT, k', hk'Lt, hDone⟩ | ⟨e, hS, hT, k', hk'Lt, hDone⟩
        · exact Nat.find_min hEx hk'Lt ⟨hk'Lt.trans hk0Lt, Or.inl ⟨e, hS, hT, k', Nat.lt_succ_self k', hDone⟩⟩
        · exact Nat.find_min hEx hk'Lt ⟨hk'Lt.trans hk0Lt, Or.inr ⟨e, hS, hT, k', Nat.lt_succ_self k', hDone⟩⟩
      rcases completed_join_graph_step W (r := r) (n := k0) with hSame | ⟨e, hDone, hFresh, hStep⟩
      · rw [hSame] at hAdj1; exact (hNot0 hAdj1).elim
      · have hEqEnd : (x = W.source e ∧ z = W.target e) ∨ (x = W.target e ∧ z = W.source e) := by
          rw [hStep] at hAdj1
          rcases hAdj1 with hOld | hNew
          · exact (hNot0 hOld).elim
          · simp [edge] at hNew; exact hNew.1
        have hLev1 : completedLevels W r (k0 + 1) x =
            joinedLevel (completedLevels W r k0 (W.source e)) (completedLevels W r k0 (W.target e)) := by
          rw [completedLevels_at_fresh_join W hDone hFresh]; unfold joinedLevels
          rcases hEqEnd with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · simp
          · simp
        have hPosJL : ∀ a b, 0 < joinedLevel a b := by
          intro a b; unfold joinedLevel; split <;> omega
        exact ⟨k0, hk0Lt, by rw [hLev1]; exact hPosJL _ _⟩
    obtain ⟨k, hkLt, hPosK⟩ := hExK
    have hM := completedLevels_mono W (r := r) (Nat.succ_le_of_lt hkLt) x
    exact Nat.lt_of_lt_of_le hPosK hM
  omega

/-- Under `WaveBoundaryCertificate < a` and acyclic `BranchGraph` at `a`, if
`W.source p` stages `(p, .connect L)` at `st < m ≤ a` and `p` is still not
completed in `CompletedJoinGraph W r m`, then `completedLevels W r m (W.source p) = L`. -/
theorem wave_boundary_connect_pending_no_rank_increase
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a : Nat}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ∀ m, m ≤ a → ∀ st p L act u, st < m →
      r.events.get? st = some (act, u) →
      (p, Packet.connect L) ∉ (r.stateAt st (.inl (W.source p))).outbox →
      (p, Packet.connect L) ∈ (u (.inl (W.source p))).outbox →
      ¬ (CompletedJoinGraph W r m).Adj (W.source p) (W.target p) →
      completedLevels W r m (W.source p) = L := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmLe st p L act u hstLtM evSt hAbsSt hQueSt hNotAdjM
    have hstLtA : st < a := hstLtM.trans_le hmLe
    have hNotAdjSt : ¬ (CompletedJoinGraph W r st).Adj (W.source p) (W.target p) :=
      fun hA => hNotAdjM (completed_join_graph_mono W hstLtM.le hA)
    have hFreshSt : FreshConnectStaging W r p L st := ⟨act, u, evSt, hAbsSt, hQueSt, hNotAdjSt⟩
    have hRankSt : completedLevels W r st (W.source p) = L :=
      ((hEarlier st hstLtA).ext.boundary.staging p L hFreshSt).2.symm
    have hLevSt : (r.stateAt st (.inl (W.source p))).level = L := by
      rcases actual_connect_generation run evSt hAbsSt hQueSt with
        ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
      · have h0 := hWake.2.2
        have hAsl := hWake.1
        have hC := sleeping_core_invariant.stateAt run st (W.source p) hAsl
        have hL0 := coreless_level_invariant.stateAt run st (W.source p) hC
        omega
      · cases hCause with
        | wakingConnect hWake =>
          have h0 := hWake.2.2
          have hC := sleeping_core_invariant.stateAt run st (W.source p) hWake.1
          have hL0 := coreless_level_invariant.stateAt run st (W.source p) hC
          omega
        | wakingTest hWake =>
          have h0 := hWake.2.2
          have hC := sleeping_core_invariant.stateAt run st (W.source p) hWake.1
          have hL0 := coreless_level_invariant.stateAt run st (W.source p) hC
          omega
        | changeRoot hFol => exact hFol.2.2.symm
        | parentReport hFol _ _ _ => exact hFol.2.2.symm
    have hMonoStM : L ≤ completedLevels W r m (W.source p) := by
      rw [← hRankSt]; exact completedLevels_mono W hstLtM.le (W.source p)
    by_contra hNe
    have hGt : L < completedLevels W r m (W.source p) := by omega
    -- Find the earliest `j ∈ [st, m)` where `completedLevels W r (j + 1) (W.source p) > L`.
    have hExJ : ∃ j, st ≤ j ∧ j < m ∧ L < completedLevels W r (j + 1) (W.source p) := by
      by_contra hAll
      push Not at hAll
      have hInd : ∀ d, st + d ≤ m → completedLevels W r (st + d) (W.source p) ≤ L := by
        intro d; induction d with
        | zero => intro _; rw [Nat.add_zero, hRankSt]
        | succ d _ => intro hd; rw [← Nat.add_assoc]; exact hAll (st + d) (by omega) (by omega)
      have hLe := hInd (m - st) (by omega)
      rw [show st + (m - st) = m by omega] at hLe; omega
    classical
    let j := Nat.find hExJ
    obtain ⟨hstLeJ, hjLtM, hGtJ1⟩ := Nat.find_spec hExJ
    have hjLtA : j < a := hjLtM.trans_le hmLe
    have hRankJ : completedLevels W r j (W.source p) = L := by
      have hGe : L ≤ completedLevels W r j (W.source p) := by
        rw [← hRankSt]; exact completedLevels_mono W hstLeJ (W.source p)
      by_cases hEq : j = st
      · rw [hEq, hRankSt]
      · have hPrev := Nat.find_min hExJ (by omega : j - 1 < j)
        have hLe : completedLevels W r j (W.source p) ≤ L := by
          by_contra hG; exact hPrev ⟨by omega, by omega, by rw [show j - 1 + 1 = j by omega]; omega⟩
        omega
    -- Extract the fresh `JoinCompletedAt W.toLinks r e_0 j` that increased `completedLevels` at `j`.
    rcases completed_join_graph_step W (r := r) (n := j) with hSame | ⟨e_0, hDone0, hFresh0, _⟩
    · rw [completedLevels_at_unchanged_graph W hSame, hRankJ] at hGtJ1; omega
    · have hReach0 : (CompletedJoinGraph W r j).Reachable (W.source e_0) (W.source p) ∨
          (CompletedJoinGraph W r j).Reachable (W.target e_0) (W.source p) := by
        by_contra hNotR
        have hEqJ1 : completedLevels W r (j + 1) (W.source p) = completedLevels W r j (W.source p) := by
          rw [completedLevels_at_fresh_join W hDone0 hFresh0]; unfold joinedLevels
          simp [hNotR]
        rw [hEqJ1, hRankJ] at hGtJ1; omega
      have hJL : joinedLevel (completedLevels W r j (W.source e_0))
          (completedLevels W r j (W.target e_0)) = completedLevels W r (j + 1) (W.source p) := by
        rw [completedLevels_at_fresh_join W hDone0 hFresh0]; unfold joinedLevels
        simp [hReach0]
      have hNeP : e_0 ≠ p := by
        intro hEq; subst hEq
        exact hNotAdjM (Or.inl ⟨e_0, rfl, rfl, j, hjLtM, hDone0⟩)
      have hNeRevP : W.reverse e_0 ≠ p := by
        intro hEq
        have hAdjM : (CompletedJoinGraph W r m).Adj (W.source p) (W.target p) := by
          rw [← hEq, W.source_reverse, W.target_reverse]
          exact Or.inr ⟨e_0, rfl, rfl, j, hjLtM, hDone0⟩
        exact hNotAdjM hAdjM
      -- Extract the `Connect k_0` send & staging of `e_0` before `j`, and apply strong IH at `j < m`!
      obtain ⟨k_0, u_j, tl_j, evJ, hdJ, hCompJ⟩ := hDone0
      obtain ⟨_, s_0, hs0LtJ, u_s0, hSend0, _, _⟩ :=
        inbox_connect_has_level_witness run (hdJ ▸ List.mem_cons_self ..)
      rw [W.reverse_reverse] at hSend0
      obtain ⟨st_0, hst0LtS0, act_0, u_0, ev0, hAbs0, hWin0⟩ :=
        sent_connect_has_staging_snapshot run hSend0
      have hPost0 : r.stateAt (st_0 + 1) = u_0 := by simp only [Path.stateAt, ev0]
      have hQue0 : (e_0, Packet.connect k_0) ∈ (u_0 (.inl (W.source e_0))).outbox :=
        hPost0 ▸ (hWin0 (st_0 + 1) (Nat.lt_succ_self st_0) (Nat.succ_le_of_lt hst0LtS0)).1
      have hRankSrc0 : completedLevels W r j (W.source e_0) = k_0 :=
        ih j hjLtM hjLtA.le st_0 e_0 k_0 act_0 u_0 (hst0LtS0.trans hs0LtJ) ev0 hAbs0 hQue0 hFresh0
      -- Split on whether `W.source p` is on `W.source e_0`'s side or `W.target e_0`'s side at `j`.
      rcases hReach0 with hRSrc | hRTgt
      · -- Side 1: `W.source e_0` is in `W.source p`'s component at `j`, so `k_0 = L`!
        have hk0EqL : k_0 = L := by
          rw [← hRankSrc0, completedLevels_eq_of_reachable W hRSrc, hRankJ]
        rw [hk0EqL] at hAbs0 hQue0
        by_cases hL0 : L = 0
        · subst hL0
          have hSrcEq : W.source e_0 = W.source p :=
            completed_level_zero_isolated_sc (by rw [completedLevels_eq_of_reachable W hRSrc, hRankJ]) hRSrc
          exact hNeP (connect_staging_zero_port_unique_sc run (by omega) hstLtA.le hEarlier hSrcEq
            ev0 hAbs0 hQue0 evSt hAbsSt hQueSt)
        · have hLPos : 0 < L := by omega
          obtain ⟨_, _, _, _, _, _, _, _, hLev0⟩ := connect_staging_positive_is_trigger run hLPos ev0 hAbs0 hQue0
          have hCore0Ne : (r.stateAt st_0 (.inl (W.source e_0))).core ≠ none := by
            intro hN; have := coreless_level_invariant.stateAt run st_0 (W.source e_0) hN; omega
          have hCoreStNe : (r.stateAt st (.inl (W.source p))).core ≠ none := by
            intro hN; have := coreless_level_invariant.stateAt run st (W.source p) hN; omega
          cases hC0 : (r.stateAt st_0 (.inl (W.source e_0))).core with
          | none => exact (hCore0Ne hC0).elim
          | some f0 =>
            cases hCp : (r.stateAt st (.inl (W.source p))).core with
            | none => exact (hCoreStNe hCp).elim
            | some fp =>
              have hfEq : f0 = fp :=
                wave_boundary_same_completed_rank_same_core run distinct onePort
                  (hst0LtS0.trans hs0LtJ).le hstLeJ hjLtA.le hC0 hCp hLev0 hLevSt hRSrc
                  (by rw [completedLevels_eq_of_reachable W hRSrc, hRankJ]) hEarlier forestA
              subst hfEq
              exact hNeP (wave_boundary_at_most_one_connect_staging_before run distinct onePort
                (by omega) hstLtA hLPos hEarlier forestA ev0 hAbs0 hQue0 hC0 evSt hAbsSt hQueSt hCp).2
      · -- Side 2: `W.target e_0` is in `W.source p`'s component at `j`, so `completedLevels W r j (W.target e_0) = L`.
        have hRankTgt0 : completedLevels W r j (W.target e_0) = L :=
          (completedLevels_eq_of_reachable W hRTgt).trans hRankJ
        have hk0GeL : L ≤ k_0 := by
          rw [hRankSrc0, hRankTgt0] at hJL; unfold joinedLevel at hJL
          change L < completedLevels W r (j + 1) (W.source p) at hGtJ1
          by_cases hEq : k_0 = L
          · omega
          · simp only [hEq, ↓reduceIte] at hJL
            rcases le_total k_0 L with hLe | hGe
            · have hM : max k_0 L = L := Nat.max_eq_right hLe
              rw [hM] at hJL; omega
            · exact hGe
        have hLevTgtLe : (r.stateAt j (.inl (W.target e_0))).level ≤ L := by
          rw [← hRankTgt0]; exact (hEarlier j hjLtA).ext.boundary.upper (W.target e_0)
        have hReadyJ : (r.stateAt j (.inl (W.target e_0))).level ≤ k_0 := hLevTgtLe.trans hk0GeL
        have hk0EqLev : k_0 = (r.stateAt j (.inl (W.target e_0))).level := by
          have h := wave_boundary_announce_tag_eq run distinct onePort hjLtA hEarlier forestA
            (by rw [W.source_reverse]; exact evJ) (by rw [W.source_reverse]; exact hdJ)
            (by rw [W.source_reverse]; exact hCompJ) (by rw [W.source_reverse]; exact hReadyJ)
          rwa [W.source_reverse] at h
        have hk0EqL : k_0 = L := by omega
        have hLevTgtEqL : (r.stateAt j (.inl (W.target e_0))).level = L := by omega
        have hNotBasicW : (wake (W.incident (W.target e_0)) W.weight
            {r.stateAt j (.inl (W.target e_0)) with inbox := tl_j}).status (W.reverse e_0) ≠ .basic := by
          rcases hCompJ with hLt | hNB
          · exfalso
            have hWL : (wake (W.incident (W.target e_0)) W.weight
                {r.stateAt j (.inl (W.target e_0)) with inbox := tl_j}).level =
                (r.stateAt j (.inl (W.target e_0))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run j (W.target e_0)
                  (sleeping_core_invariant.stateAt run j (W.target e_0) hAsl))
            rw [hWL] at hLt; omega
          · exact hNB
        have hForestJ : (BranchGraph W (r.stateAt j)).IsAcyclic :=
          forestA.anti (branch_graph_mono W run.2 hjLtA.le)
        have hLinkedJ : InitiatesUseCompletedLinks W r j :=
          fun z hz => (hEarlier z (hz.trans hjLtA)).ext.boundary.completedInitiate
        have hNotRejJ : (r.stateAt j (.inl (W.target e_0))).status (W.reverse e_0) ≠ .rejected :=
          (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j)
            ⟨k_0, u_j, tl_j, evJ, hdJ, hCompJ⟩ hFresh0 hForestJ hLinkedJ).2
        by_cases hAslJ : (r.stateAt j (.inl (W.target e_0))).phase = .asleep
        · -- Sleeping at `j` → `L = 0`, `W.target e_0 = W.source p`, and wake selects `W.reverse e_0`!
          have hL0 : L = 0 := by
            have hC := sleeping_core_invariant.stateAt run j (W.target e_0) hAslJ
            have hZ := coreless_level_invariant.stateAt run j (W.target e_0) hC
            omega
          subst hL0
          have hTgtEq : W.target e_0 = W.source p :=
            completed_level_zero_isolated_sc hRankTgt0 hRTgt
          have hLstRev : least W.weight (W.incident (W.target e_0)) = some (W.reverse e_0) := by
            dsimp [wake] at hNotBasicW
            simp only [hAslJ, ↓reduceIte] at hNotBasicW
            cases hLst : least W.weight (W.incident (W.target e_0)) with
            | none =>
              rw [hLst] at hNotBasicW
              have hB0 : (r.stateAt j (.inl (W.target e_0))).status (W.reverse e_0) = .basic := by
                by_contra hNB0
                cases hSt : (r.stateAt j (.inl (W.target e_0))).status (W.reverse e_0) with
                | basic => exact hNB0 hSt
                | rejected => exact hNotRejJ hSt
                | branch =>
                  have hC := sleeping_core_invariant.stateAt run j (W.target e_0) hAslJ
                  have hW := coreless_branch_is_wake_choice run hC hSt
                  rw [hLst] at hW; cases hW
              exact (hNotBasicW hB0).elim
            | some q_w =>
              rw [hLst] at hNotBasicW; dsimp [emit, select] at hNotBasicW
              by_cases hEq : W.reverse e_0 = q_w
              · rw [hEq]
              · exfalso
                simp [hEq] at hNotBasicW
                cases hSt : (r.stateAt j (.inl (W.target e_0))).status (W.reverse e_0) with
                | basic => exact hNotBasicW hSt
                | rejected => exact hNotRejJ hSt
                | branch =>
                  have hC := sleeping_core_invariant.stateAt run j (W.target e_0) hAslJ
                  have hW := coreless_branch_is_wake_choice run hC hSt
                  rw [hLst] at hW; injection hW with hQ; exact hEq hQ.symm
          have hLstP : least W.weight (W.incident (W.source p)) = some p := by
            rcases actual_connect_generation run evSt hAbsSt hQueSt with
              ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
            · exact hWake.2.1
            · cases hCause with
              | wakingConnect hWake => exact hWake.2.1
              | wakingTest hWake => exact hWake.2.1
              | changeRoot hFol =>
                exfalso; have hPos := (best_hop_implies_core_pos_sc run hstLtA.le hEarlier hFol.1).2
                have h0 := hFol.2.2; omega
              | parentReport hFol _ _ _ =>
                exfalso; have hPos := (best_hop_implies_core_pos_sc run hstLtA.le hEarlier hFol.1).2
                have h0 := hFol.2.2; omega
          rw [hTgtEq] at hLstRev; rw [hLstRev] at hLstP; injection hLstP with hEq
          exact hNeRevP hEq
        · -- Awake at `j`: `wake` is a no-op, so `status(j, W.target e_0, W.reverse e_0) = .branch`!
          have hWakeId : wake (W.incident (W.target e_0)) W.weight
              {r.stateAt j (.inl (W.target e_0)) with inbox := tl_j} =
              {r.stateAt j (.inl (W.target e_0)) with inbox := tl_j} := by
            dsimp [wake]; exact ite_eq_right_iff.mpr (fun h => (hAslJ h).elim)
          rw [hWakeId] at hNotBasicW
          have hBrJ : HasBranch (r.stateAt j) (W.source (W.reverse e_0)) (W.reverse e_0) := by
            rw [W.source_reverse]
            cases hSt : (r.stateAt j (.inl (W.target e_0))).status (W.reverse e_0) with
            | basic => exact (hNotBasicW hSt).elim
            | rejected => exact (hNotRejJ hSt).elim
            | branch => exact hSt
          have hFreshRev : ¬ (CompletedJoinGraph W r j).Adj (W.source (W.reverse e_0)) (W.target (W.reverse e_0)) := by
            rw [W.source_reverse, W.target_reverse]; exact fun hA => hFresh0 hA.symm
          have hPendRev : PendingJoin W.toLinks (r.stateAt j) (W.reverse e_0) := by
            rcases branch_has_pending_or_completed_join run hBrJ with hP | hC1 | hC2
            · exact hP
            · exfalso; obtain ⟨k', hk', hD'⟩ := hC1
              exact hFreshRev (Or.inl ⟨W.reverse e_0, rfl, rfl, k', hk', hD'⟩)
            · exfalso; obtain ⟨k', hk', hD'⟩ := hC2
              rw [W.reverse_reverse] at hD'
              exact hFresh0 (Or.inl ⟨e_0, rfl, rfl, k', hk', hD'⟩)
          obtain ⟨st_1, hst1LtJ, L_1, act_1, u_1, ev1, hAbs1, hQue1⟩ :=
            PendingJoin.has_earlier_staging run hPendRev
          have hRank1 : completedLevels W r j (W.source (W.reverse e_0)) = L_1 :=
            ih j hjLtM hjLtA.le st_1 (W.reverse e_0) L_1 act_1 u_1 hst1LtJ ev1 hAbs1 hQue1 hFreshRev
          rw [W.source_reverse, hRankTgt0] at hRank1
          subst hRank1
          by_cases hL0 : L = 0
          · subst hL0
            have hTgtEq : W.source (W.reverse e_0) = W.source p := by
              rw [W.source_reverse]; exact completed_level_zero_isolated_sc hRankTgt0 hRTgt
            exact hNeRevP (connect_staging_zero_port_unique_sc run (by omega) hstLtA.le hEarlier hTgtEq
              ev1 hAbs1 hQue1 evSt hAbsSt hQueSt)
          · have hLPos : 0 < L := by omega
            obtain ⟨_, _, _, _, _, _, _, _, hLev1⟩ := connect_staging_positive_is_trigger run hLPos ev1 hAbs1 hQue1
            have hCore1Ne : (r.stateAt st_1 (.inl (W.source (W.reverse e_0)))).core ≠ none := by
              intro hN; have := coreless_level_invariant.stateAt run st_1 (W.source (W.reverse e_0)) hN; omega
            have hCoreStNe : (r.stateAt st (.inl (W.source p))).core ≠ none := by
              intro hN; have := coreless_level_invariant.stateAt run st (W.source p) hN; omega
            cases hC1 : (r.stateAt st_1 (.inl (W.source (W.reverse e_0)))).core with
            | none => exact (hCore1Ne hC1).elim
            | some f1 =>
              cases hCp : (r.stateAt st (.inl (W.source p))).core with
              | none => exact (hCoreStNe hCp).elim
              | some fp =>
                have hfEq : f1 = fp :=
                  wave_boundary_same_completed_rank_same_core run distinct onePort
                    hst1LtJ.le hstLeJ hjLtA.le hC1 hCp hLev1 hLevSt (by rw [W.source_reverse]; exact hRTgt)
                    (by rw [W.source_reverse]; exact hRankTgt0) hEarlier forestA
                subst hfEq
                exact hNeRevP (wave_boundary_at_most_one_connect_staging_before run distinct onePort
                  (by omega) hstLtA hLPos hEarlier forestA ev1 hAbs1 hQue1 hC1 evSt hAbsSt hQueSt hCp).2

/-- Exact staging-chain package for a winning `FreshConnectStaging W r e' tag' a`:
gives `0 < tag'`, `core(a, W.source e') = some f`, NO earlier `Connect tag'`
staging `< a` in `(tag', some f)`, and a clean `WinningParentReportAt` at `k ≤ a`
with `(CompletedJoinGraph W r a).Reachable root (W.source e')` and
`candidateWeight (some (W.weight e')) ≤ candidateWeight (r.stateAt k (.inl root)).bestWeight`
(with NO `ChangeRootWeightObstruction`). -/
theorem wave_boundary_fresh_staging_chain_package
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a tag' : Nat} {e' : Port}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFresh : FreshConnectStaging W r e' tag' a)
    (hWin : WinningConnectAt W r e' a)
    (hLevA : (r.stateAt a (.inl (W.source e'))).level = tag') :
    0 < tag' ∧
      ∃ f, (r.stateAt a (.inl (W.source e'))).core = some f ∧
        (∀ st1 < a, ∀ e1 act1 u1,
          r.events.get? st1 = some (act1, u1) →
          (e1, Packet.connect tag') ∉ (r.stateAt st1 (.inl (W.source e1))).outbox →
          (e1, Packet.connect tag') ∈ (u1 (.inl (W.source e1))).outbox →
          (r.stateAt st1 (.inl (W.source e1))).core ≠ some f) ∧
        (∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
          (r.stateAt k (.inl root)).level = tag' ∧
          (r.stateAt k (.inl root)).core = some f ∧
          (CompletedJoinGraph W r a).Reachable root (W.source e') ∧
          candidateWeight (some (W.weight e')) ≤
            candidateWeight (r.stateAt k (.inl root)).bestWeight) := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDouble : ∀ k < a, NoDoubleTriggerAt r k := fun k hk => (hMaster k hk).1
  have hFreshAll : ∀ k < a, FreshWinningPeerReportAt W r k := fun k hk => (hMaster k hk).2.2
  have hCRParAll : ∀ k ≤ a, ChangeRootFromParentAt W r k := fun k hk => by
    by_cases hLt : k < a
    · exact (hMaster k hLt).2.1
    · have hEq : k = a := by omega
      subst hEq
      exact wave_boundary_changeRoot_from_parent_at_boundary run distinct onePort hEarlier forestA
  have hCorePos := best_hop_implies_core_pos_sc run (le_refl a) hEarlier hWin.1
  have hTagPos : 0 < tag' := hLevA ▸ hCorePos.2
  cases hCoreA : (r.stateAt a (.inl (W.source e'))).core with
  | none => exact (hCorePos.1 hCoreA).elim
  | some f =>
    obtain ⟨actA, uA, evA, hAbsA, hQueA, hNotAdjA⟩ := hFresh
    obtain ⟨pA, mA, tlA, hActA, hHdA, hTrigA, _, _, _⟩ :=
      connect_staging_positive_is_trigger run hTagPos evA hAbsA hQueA
    subst hActA
    let etA : StagingEpochTrigger r tag' f (W.source e') a :=
      ⟨uA, pA, mA, tlA, evA, hHdA, hTrigA, hLevA, hCoreA⟩
    have hLinkedA : InitiatesUseCompletedLinks W r a :=
      fun z hz => (hEarlier z hz).ext.boundary.completedInitiate
    obtain ⟨_, _, _, _, _, _, _, hBwA, _⟩ :=
      best_hop_on_open_link_has_uninterrupted_accept run (le_refl a) hWin.1 hNotAdjA hLinkedA
    have hChA := stagingEpochTrigger_has_chain run distinct onePort hEarlier forestA hCRParAll
      a (W.source e') (le_refl a) etA
    obtain ⟨LA, root, k_w, hHdLA, hkwLeA, ⟨etW⟩, hWinW, hLastLA, hReachW, hWLe, hAdjLA⟩ :=
      stagingTriggerChain_to_list hChA
    rw [hBwA] at hWLe
    refine ⟨hTagPos, f, rfl, ?_, ⟨root, k_w, hkwLeA, hWinW, etW.levelEq, etW.coreEq, hReachW, hWLe⟩⟩
    -- Prove no earlier `Connect tag'` staging at `st1 < a` in `(tag', some f)`!
    intro st1 hst1LtA e1 act1 u1 ev1 hAbs1 hQue1 hCore1
    obtain ⟨p1, m1, tl1, hAct1, hHd1, hTrig1, _, _, hLev1⟩ :=
      connect_staging_positive_is_trigger run hTagPos ev1 hAbs1 hQue1
    subst hAct1
    let et1 : StagingEpochTrigger r tag' f (W.source e1) st1 :=
      ⟨u1, p1, m1, tl1, ev1, hHd1, hTrig1, hLev1, hCore1⟩
    have hCh1 := stagingEpochTrigger_has_chain run distinct onePort hEarlier forestA hCRParAll
      st1 (W.source e1) hst1LtA.le et1
    obtain ⟨L1, v0, tt0, hHdL1, _, ⟨etv0⟩, hWinv0, hLastL1, _, _, hAdj1⟩ := stagingTriggerChain_to_list hCh1
    have hL1Lt : ∀ k, k < L1.length → ∀ w t, L1[k]? = some (w, t) → t < a := by
      intro k hk w t hEq
      have hTailLe : ∀ d, k + d < L1.length → ∀ w' t', L1[k + d]? = some (w', t') → t ≤ t' := by
        intro d; induction d with
        | zero => intro _ w' t' hE'; rw [Nat.add_zero, hEq] at hE'; injection hE' with hP; injection hP with _ ht; omega
        | succ d ih =>
          intro hd w' t' hE'
          obtain ⟨u1', s1', u2', s2', _, h1, h2, hlt', _, _, _, _, _, _⟩ := hAdj1 (k + d) (by omega)
          rw [← Nat.add_assoc] at hE'; rw [h2] at hE'; injection hE' with hP; injection hP with _ ht
          have hPrev := ih (by omega) u1' s1' h1; omega
      have hLe := hTailLe (L1.length - 1 - k) (by omega) (W.source e1) st1
        (by rw [show k + (L1.length - 1 - k) = L1.length - 1 by omega, ← List.getLast?_eq_getElem?]; exact hLastL1)
      omega
    have hTt0Lt : tt0 < a := hL1Lt 0 (by cases L1 with | nil => simp at hHdL1 | cons _ _ => simp) v0 tt0
      (by rw [← List.head?_eq_getElem?]; exact hHdL1)
    -- Split on whether `etA` is `ChangeRoot` or `WinningParentReportAt` at `a`!
    rcases hTrigA with hCRA | ⟨vA, hRepA, hParA, hNotSA, hImpA⟩
    · -- Case 1: `mA = .changeRoot` at `a`: step back ONE hop via `wave_boundary_changeRoot_from_parent_at_boundary` to `st_y < a`!
      obtain ⟨_, orig_cr, hWireCr, hPktCr, s_rep, d_rep, a_bh, st_y, _, _, _, u_y, _, _, _,
        p_y, m_y, tail_y, _, _, _, hstyLtScr, hscrLtA, _, _, _, _, _, _, _, _, _, hEvY, hHdY, hTrigY, hWinY⟩ :=
        hCRParAll a (le_refl a) (W.source e') pA uA tlA evA (hCRA ▸ hHdA)
      -- Both `st_y < a` and `st1 < a` are strictly `< a`!
      have hLA2 : 2 ≤ LA.length := by
        cases hL : LA with
        | nil => simp [hL] at hHdLA
        | cons x0 xs =>
          cases xs with
          | nil =>
            -- If `LA = [(root, k_w)]`, then `k_w = a` and `WinningParentReportAt` at `a`, impossible since `mA = .changeRoot`!
            have h1 := hHdLA; have h2 := hLastLA; rw [hL] at h1 h2
            simp at h1 h2
            obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
            obtain ⟨_, _, _, _, hEvW, hHdW, _, _, _⟩ := hWinW
            rw [evA] at hEvW; injection hEvW with hP; injection hP with _ hU
            rw [hHdA, hCRA] at hHdW; cases hHdW
          | cons _ _ => simp
      -- All nodes of `LA` before the last (`idx < LA.length - 1`) have timestamp `< a`!
      have hLALt : ∀ idx, idx + 1 < LA.length → ∀ w t, LA[idx]? = some (w, t) → t < a := by
        intro idx hIdx w t hEq
        obtain ⟨u1', s1', u2', s2', _, h1, h2, hlt', hs2, _, _, _, _, _⟩ := hAdjLA idx hIdx
        rw [h1] at hEq; injection hEq with hP; injection hP with _ ht; omega
      have hkwLtA : k_w < a := hLALt 0 (by omega) root k_w (by rw [← List.head?_eq_getElem?]; exact hHdLA)
      have hHeadMatch : root = v0 ∧ k_w = tt0 :=
        wave_boundary_at_most_one_winning_report_per_core run distinct onePort
          hkwLtA hTt0Lt hEarlier forestA (hFreshAll k_w hkwLtA) (hFreshAll tt0 hTt0Lt)
          hWinW hWinv0 etW.levelEq etv0.levelEq etW.coreEq etv0.coreEq
      have hPrefixEq : ∀ k, k + 1 < LA.length → k < L1.length → LA[k]? = L1[k]? := by
        intro k; induction k with
        | zero =>
          intro _ _
          rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?, hHdLA, hHdL1, hHeadMatch.1, hHeadMatch.2]
        | succ k ih =>
          intro h1 h2
          have hPrev := ih (by omega) (by omega)
          obtain ⟨u1', s1', u2', s2', e1', h1k, h1s, _, _, et1', et2', hS1', hT1', hO1'⟩ := hAdjLA k (by omega)
          obtain ⟨v1', t1', v2', t2', e2', h2k, h2s, _, _, et3', et4', hS2', hT2', hO2'⟩ := hAdj1 k h2
          rw [h1k, h2k] at hPrev
          injection hPrev with hPair; injection hPair with huEq hsEq; subst huEq; subst hsEq
          have hPostEq : et1'.postState = et3'.postState := by
            have h := et1'.event.symm.trans et3'.event; injection h with hP; injection hP with _ hPost
          rw [hPostEq] at hO1'
          have hEEq : e1' = e2' := (stagingEpochTrigger_outbox_unique run et3' hO1' hO2').1
          have hU2Eq : u2' = v2' := by rw [← hT1', hEEq, hT2']
          subst hU2Eq
          have hs2Lt : s2' < a := hLALt (k + 1) h1 u2' s2' h1s
          have ht2Lt : t2' < a := hL1Lt (k + 1) h2 u2' t2' h2s
          have hSt2Eq : s2' = t2' := stagingEpochTrigger_unique_at_node run hs2Lt ht2Lt hEarlier hNoDouble et2' et4'
          rw [h1s, h2s, hSt2Eq]
      -- `LA.length - 1` cannot exceed `L1.length`: otherwise `L1` terminates in `.connect` at a `.changeRoot` node of `LA`!
      have hLenLe : LA.length ≤ L1.length := by
        by_contra hGt
        have hL1Pos : 0 < L1.length := by cases L1 with | nil => simp at hHdL1 | cons _ _ => simp
        have hAtEnd := hPrefixEq (L1.length - 1) (by omega) (by omega)
        have hLast1' : L1[L1.length - 1]? = some (W.source e1, st1) := by rw [← List.getLast?_eq_getElem?]; exact hLastL1
        obtain ⟨u1', s1', _, _, e1', h1k, _, _, _, et1', _, _, _, hO1'⟩ := hAdjLA (L1.length - 1) (by omega)
        rw [hLast1', h1k] at hAtEnd
        injection hAtEnd with hPair; injection hPair with huEq hsEq; subst huEq; subst hsEq
        have hPostEq : et1'.postState = et1.postState := by
          have h := et1'.event.symm.trans et1.event; injection h with hP; injection hP with _ hPost
        rw [hPostEq] at hO1'
        cases (stagingEpochTrigger_outbox_unique run et1 hQue1 hO1').2
      -- Look at `idx = LA.length - 2`: `LA[idx]` = `L1[idx]` = `(y_prev, st_prev)`, which stages `(e_prev, .changeRoot)` to `W.source e'`!
      -- So `L1[LA.length - 1]` is `(W.source e', st_x)` with `st_x < a`!
      have hPrevEq := hPrefixEq (LA.length - 2) (by omega) (by omega)
      obtain ⟨u1', s1', u2', s2', e1', h1k, h1s, _, _, et1', _, hS1', hT1', hO1'⟩ := hAdjLA (LA.length - 2) (by omega)
      obtain ⟨v1', t1', v2', t2', e2', h2k, h2s, _, _, et3', et4', hS2', hT2', hO2'⟩ := hAdj1 (LA.length - 2) (by omega)
      rw [h1k, h2k] at hPrevEq
      injection hPrevEq with hPair; injection hPair with huEq hsEq; subst huEq; subst hsEq
      have hLastA' : LA[LA.length - 1]? = some (W.source e', a) := by rw [← List.getLast?_eq_getElem?]; exact hLastLA
      rw [show LA.length - 2 + 1 = LA.length - 1 by omega, hLastA'] at h1s
      injection h1s with hPA; injection hPA with hu2Eq hs2Eq; subst hu2Eq; subst hs2Eq
      have hPostEq : et1'.postState = et3'.postState := by
        have h := et1'.event.symm.trans et3'.event; injection h with hP; injection hP with _ hPost
      rw [hPostEq] at hO1'
      have hEEq : e1' = e2' := (stagingEpochTrigger_outbox_unique run et3' hO1' hO2').1
      have hV2Eq : v2' = W.source e' := by rw [← hT2', ← hEEq, hT1']
      subst hV2Eq
      have ht2LtA : t2' < a := hL1Lt (LA.length - 2 + 1) (by omega) (W.source e') t2' h2s
      -- Now `et4'` is a `StagingEpochTrigger r tag' f (W.source e') t2'` with `t2' < a`, AND `etA` is `.changeRoot` at `a`!
      -- `t2' < a` and `a` are BOTH at `W.source e'` with `level = tag'`, so `NoInstallation r (W.source e') t2' a`!
      -- Wait: `et4'` is a `ChangeRootTrigger` at `t2' < a` on `W.source e'`!
      -- If `et4'` is `.changeRoot`: `ChangeRootFromParentAt` at `t2' < a` gives `orig_cr'` sent at `s_cr' < t2' < a` by `y`!
      -- Even simpler: `NoDoubleTriggerAt`? We have `hNoDouble` on `< a`, not at `a`!
      -- Use `wave_boundary_changeRoot_trigger_before_connect_impossible` directly on `st_y < a` and `e1`?
      -- Wait: `st1` might not have sent `(e1, .connect tag')` yet!
      -- Instead, compare `et4'` (`t2' < a`) with `orig_cr` (consumed at `a` from `st_y < a`):
      -- `st_y` has `StagingEpochTrigger r tag' f y st_y` AND `et1'` has `StagingEpochTrigger r tag' f u1' s1'`!
      -- Actually, `et4'.trigger` is EITHER `.changeRoot` (from `parent(t2', x) = parent(a, x) = some pA`!) OR `WinningParentReportAt`!
      -- Wait: if `et4'` is `WinningParentReportAt`, then `t2' = tt0 = k_w` and `L1[0] = (W.source e', t2')`, impossible since `t2'` is at index `LA.length - 1 ≥ 1` (`t1' < t2'`, strict monotone)!
      -- So `et4'` MUST be `.changeRoot` (sent by `v1'` on `e2'` = `e1'` from `t1'`, consumed at `t2' < a`)!
      -- Wait: `et4'` is at index `LA.length - 1 ≥ 1`, so `et4'` came from `et3'` (`v1', t1'`) via `hCRParAll`!
      -- What is `v1'`? `v1'` = `u1'`, `t1'` = `s1'`, and `e1'` was staged at `s1'`!
      -- Wait: `s1'` ONLY stages ONE packet (`(e1', .changeRoot)`), which is sent ONCE at `orig_cr.sentAt` and delivered ONCE at `orig_cr.receivedAt`!
      -- So `orig_cr'` (consumed at `t2' < a`) MUST have `orig_cr'.sentAt` staged at `t1'` (same as `s1'`!) —
      -- hence `orig_cr'.sentAt = orig_cr.sentAt` (a single `outbox` entry can only be sent once!) → `orig_cr'.receivedAt = orig_cr.receivedAt`,
      -- contradicting `consumed_head_label_cannot_recur` since `orig_cr'` was consumed at `t2' < a` while `orig_cr` is at the head at `a`!!
      -- Let's check: we have `et3'` at `t1' < t2' < a` and `etA` at `a`, both in `(tag', some f)`!
      -- Wait: `t2' < a` has `et4'.packet = .changeRoot`? Let's verify `et4'.packet = .changeRoot`:
      rcases et4'.trigger with hCR4 | ⟨v4, hRep4, hPar4, hNotS4, hImp4⟩
      · -- Both `et4'` (at `t2' < a`) and `etA` (at `a`) service `.changeRoot` at `W.source e'` in `(tag', some f)`!
        obtain ⟨hPar4, orig4, hWire4, hPkt4, s_rep4, d_rep4, a_bh4, st_y4, u_rep4, _, u_a4, u_y4, v_4,
          tl_a4, _, p_y4, m_y4, tl_y4, _, _, _, hsty4LtScr4, hscr4LtT2, hNoInstX4, hNoInstY4, hSendRep4, _, hMatchRep4,
          hEvA4, hOccA4, hHdA4, hNonParA4, hEvY4, hHdY4, hTrigY4, hWinY4⟩ :=
          hCRParAll t2' ht2LtA.le (W.source e') et4'.port et4'.postState et4'.tail et4'.event (hCR4 ▸ et4'.head)
        have hNoInstT2A := no_installation_of_level_eq_sc run hEarlier (le_refl a) (et4'.levelEq.trans hLevA.symm)
        have hParEq : (r.stateAt a (.inl (W.source e'))).parent = (r.stateAt t2' (.inl (W.source e'))).parent :=
          (metadata_preserved_without_installation run ht2LtA.le hNoInstT2A).2.2
        have hParA' : (r.stateAt a (.inl (W.source e'))).parent = some pA :=
          (hCRParAll a (le_refl a) (W.source e') pA uA tlA evA (hCRA ▸ hHdA)).1
        rw [hParA', hPar4] at hParEq
        have hPortEq : et4'.port = pA := (Option.some.inj hParEq).symm
        have hSrcPA : W.source pA = W.source e' := (inbox_packet_has_receive run a (hHdA ▸ List.mem_cons_self ..)).1
        have hTgtRevPA : W.target (W.reverse pA) = W.source e' := (W.target_reverse pA).trans hSrcPA
        -- Helper: any `st_y` from `ChangeRootFromParentAt` on `(W.source e', st_x)` in `(tag', some f)` is in `(tag', some f)`.
        have hParentMeta : ∀ {st_x st_y' a_bh' s_rep' d_rep' u_a' u_y' v' tl_a' p_y' m_y' tl_y' u_rep' lb_a'},
            st_x ≤ a → s_rep' < d_rep' → d_rep' < a_bh' → a_bh' < st_y' → st_y' < st_x →
            (r.stateAt st_x (.inl (W.source e'))).level = tag' →
            (r.stateAt st_x (.inl (W.source e'))).core = some f →
            NoInstallation r (W.source e') s_rep' st_x →
            NoInstallation r (W.target pA) a_bh' st_y' →
            r.events.get? s_rep' = some (.send pA (.report (some v')), u_rep') →
            WireOccurrenceMatch r pA s_rep' d_rep' →
            r.events.get? a_bh' = some (.internal (W.target pA) (), u_a') →
            inboxOccurrences W.toLinks r (W.target pA) a_bh' = (d_rep', W.reverse pA, .report (some v')) :: lb_a' →
            (r.stateAt a_bh' (.inl (W.target pA))).inbox = (W.reverse pA, .report (some v')) :: tl_a' →
            (r.stateAt a_bh' (.inl (W.target pA))).parent ≠ some (W.reverse pA) →
            r.events.get? st_y' = some (.internal (W.target pA) (), u_y') →
            (r.stateAt st_y' (.inl (W.target pA))).inbox = (p_y', m_y') :: tl_y' →
            ChangeRootTrigger (r.stateAt st_y' (.inl (W.target pA))) p_y' m_y' →
            Nonempty (StagingEpochTrigger r tag' f (W.target pA) st_y') := by
          intro st_x st_y' a_bh' s_rep' d_rep' u_a' u_y' v' tl_a' p_y' m_y' tl_y' u_rep' lb_a'
            hstxLe hsLtD hdLtA haLtY hyLtX hLx hCx hNoX hNoY hSR hMR hEA hOA hHA hNPA hEY hHY hTY
          have hDeb : ChildReportDebit r (W.target pA) a_bh' := ⟨W.reverse pA, some v', u_a', tl_a', hEA, hHA, hNPA⟩
          obtain ⟨orig⟩ := (hEarlier a_bh' (by omega)).ext.boundary.origins (W.target pA) hDeb
          have hEr := (inbox_occurrences_erase W.toLinks run (W.target pA) a_bh').symm
          rw [orig.debit.head, List.map_cons, hHA] at hEr; injection hEr with hP _
          have hPt : orig.debit.port = W.reverse pA := (congrArg Prod.fst hP).symm
          have hMX := metadata_preserved_without_installation run (by omega : s_rep' ≤ st_x) hNoX
          have hLS : (r.stateAt s_rep' (.inl (W.source e'))).level = tag' := hMX.2.1.symm.trans hLx
          have hCS : (r.stateAt s_rep' (.inl (W.source e'))).core = some f := hMX.1.symm.trans hCx
          have hSEq : orig.debit.sentAt = s_rep' := by
            have hL1 := orig.debit.head; rw [hOA] at hL1; injection hL1 with hPair _
            have hDEq : orig.debit.deliveredAt = d_rep' := (Prod.mk.inj hPair).1.symm
            have hO1 := orig.debit.matchOrdinal
            rw [hPt, W.reverse_reverse, hDEq] at hO1
            have hS1 := orig.debit.sendEvent; rw [hPt, W.reverse_reverse] at hS1
            exact wire_occurrence_send_unique hS1 hSR hO1 hMR
          have hTgtP : W.target orig.debit.port = W.source e' := by rw [hPt, hTgtRevPA]
          have hStab : NoInstallation r (W.source e') (orig.epoch.installation + 1) s_rep' := by
            have h := orig.epoch.stable; rwa [hSEq, hTgtP] at h
          have hIP : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by
            have h := orig.epoch.installationEvent; simp only [Path.stateAt, h]
          have hIE : r.events.get? orig.epoch.installation = some (.internal (W.source e') (), orig.epoch.installedState) := by
            have h := orig.epoch.installationEvent; rwa [hTgtP] at h
          have hII : (r.stateAt orig.epoch.installation (.inl (W.source e'))).inbox =
              (pA, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) :: orig.epoch.installationLabels.map Prod.snd := by
            have hE := (inbox_occurrences_erase W.toLinks run (W.source e') orig.epoch.installation).symm
            have hO := orig.epoch.installationHead; rw [hTgtP, hPt, W.reverse_reverse] at hO
            rw [hO, List.map_cons] at hE; exact hE
          have hMI := metadata_preserved_without_installation run (Nat.succ_le_of_lt (hSEq ▸ orig.epoch.beforeReport)) hStab
          have hEL : orig.epoch.level = tag' := by
            have h1 : (r.stateAt (orig.epoch.installation + 1) (.inl (W.source e'))).level = orig.epoch.level := by
              rw [hIP, service_head_effect run.2 hIE hII]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
            rw [← h1, ← hMI.2.1, hLS]
          have hEF : orig.epoch.core = f := by
            have h1 : (r.stateAt (orig.epoch.installation + 1) (.inl (W.source e'))).core = some orig.epoch.core := by
              rw [hIP, service_head_effect run.2 hIE hII]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
            have hEq : some orig.epoch.core = some f := by rw [← h1, ← hMI.1, hCS]
            injection hEq
          obtain ⟨e_cs, _, _, _, hSCs, hSrcCs, hLCs⟩ := orig.counted
          have hReq := orig.epoch.sendEvent; rw [hReq] at hSCs
          injection hSCs with hP1; injection hP1 with hA1 _; injection hA1 with hECs hPkt1; injection hPkt1 with hL1 _ hMode1
          have hLR : (r.stateAt orig.epoch.requestSend (.inl (W.target pA))).level = tag' := by rw [← hLCs, ← hL1, hEL]
          have hCR : (r.stateAt orig.epoch.requestSend (.inl (W.target pA))).core = some f := by
            rw [hMode1] at hReq
            rcases sent_initiate_advertises_current_tag_or_successor run hReq with ⟨hC, _⟩ | ⟨hS, _⟩
            · have hSrc : W.source orig.debit.port = W.target pA := by rw [hECs]; exact hSrcCs
              rw [hEF, hSrc] at hC; exact hC
            · have hSrc : W.source orig.debit.port = W.target pA := by rw [hECs]; exact hSrcCs
              rw [hSrc] at hS; omega
          have hNoRA : NoInstallation r (W.target pA) orig.epoch.requestSend a_bh' := by
            classical
            by_contra hHas
            have hEx : ∃ z, orig.epoch.requestSend ≤ z ∧ z < a_bh' ∧ ∃ uz qz lz fz mz tlz,
                r.events.get? z = some (.internal (W.target pA) (), uz) ∧
                (r.stateAt z (.inl (W.target pA))).inbox = (qz, .initiate lz fz mz) :: tlz := by
              unfold NoInstallation at hHas; push Not at hHas; exact hHas
            let z := Nat.find hEx; obtain ⟨hz1, hz2, uz, qz, lz, fz, mz, tlz, hEz, hHz⟩ := Nat.find_spec hEx
            have hNoZ : NoInstallation r (W.target pA) orig.epoch.requestSend z := fun k hk1 hk2 u' q' l' f' m' tl' hE hH =>
              Nat.find_min hEx hk2 ⟨hk1, by omega, u', q', l', f', m', tl', hE, hH⟩
            have hMZ := metadata_preserved_without_installation run hz1 hNoZ
            obtain ⟨_, _, _, _, sc', _, _, hSm', hSc', hCc'⟩ :=
              wave_boundary_fragment_exit_at_connect run distinct onePort (le_refl a) (by omega : z < a) hTagPos
                hEarlier forestA hNoDouble (fun k hk => (hMaster k hk).2.1) hFreshAll
                (hMZ.2.1.trans hLR) (hMZ.1.trans hCR) hEz hHz
            obtain ⟨kw', _, xw', hWw', hLw', hCw'⟩ :=
              wave_boundary_connect_has_earlier_winning_report run (le_refl a) (by omega : sc' < a) hTagPos
                hEarlier (fun k hk => (hMaster k hk).2.1) hSc' (by rwa [hSm'])
            exact wave_boundary_winning_report_excludes_counted_debit run distinct onePort (le_refl a)
              (by omega : kw' < a) (by omega : a_bh' < a) (by omega : kw' ≤ a_bh') hTagPos
              hEarlier forestA hNoDouble (fun k hk => (hMaster k hk).2.1) hFreshAll hWw' hLw' hCw' orig hEL hEF
          have hNoRY : NoInstallation r (W.target pA) orig.epoch.requestSend st_y' := fun k hk1 hk2 => by
            by_cases hkA : k < a_bh'
            · exact hNoRA k hk1 hkA
            · exact hNoY k (by omega) hk2
          have hReqLtA' : orig.epoch.requestSend < a_bh' := orig.before
          have hMY := metadata_preserved_without_installation run (by omega : orig.epoch.requestSend ≤ st_y') hNoRY
          exact ⟨⟨u_y', p_y', m_y', tl_y', hEY, hHY, hTY, hMY.2.1.trans hLR, hMY.1.trans hCR⟩⟩
        -- Extract `et_y` at `st_y` (from `etA`) and `et_y4` at `st_y4` (from `et4'`), both `< a`!
        obtain ⟨_, orig_cr', hWireCr', hPktCr', s_rep', d_rep', a_bh', st_y', u_rep', _, u_a', u_y', v',
          tl_a', lb_a', p_y', m_y', tl_y', hsLtD', hdLtA', haLtY', hyLtScr', hscrLtA', hNoX', hNoY',
          hSR', _, hMR', hEA', hOA', hHA', hNPA', hEY', hHY', hTY', hWinY'⟩ :=
          hCRParAll a (le_refl a) (W.source e') pA uA tlA evA (hCRA ▸ hHdA)
        obtain ⟨hEtY⟩ := hParentMeta (le_refl a) hsLtD' hdLtA' haLtY' (hyLtScr'.trans hscrLtA') hLevA hCoreA
          hNoX' hNoY' hSR' hMR' hEA' hOA' hHA' hNPA' hEY' hHY' hTY'
        rw [hPortEq] at hNoInstY4 hSendRep4 hMatchRep4 hEvA4 hOccA4 hHdA4 hNonParA4 hEvY4 hHdY4 hTrigY4 hWinY4
        obtain ⟨hEtY4⟩ := hParentMeta ht2LtA.le ‹_› ‹_› ‹_› (hsty4LtScr4.trans hscr4LtT2) et4'.levelEq et4'.coreEq
          hNoInstX4 hNoInstY4 hSendRep4 hMatchRep4 hEvA4 hOccA4 hHdA4 hNonParA4 hEvY4 hHdY4 hTrigY4
        have hStyEq : st_y' = st_y4 :=
          stagingEpochTrigger_unique_at_node run (hyLtScr'.trans hscrLtA') (by omega) hEarlier hNoDouble hEtY hEtY4
        subst hStyEq
        -- `st_y'` had `outbox = []` before `st_y'` and staged ONLY `[(W.reverse pA, .changeRoot)]` at `st_y' + 1`,
        -- so `orig_cr'.sentAt = orig4.sentAt`!
        have hOutSingleton : (r.stateAt (st_y' + 1) (.inl (W.target pA))).outbox = [(W.reverse pA, Packet.changeRoot)] := by
          have hEmpty : (r.stateAt st_y' (.inl (W.target pA))).outbox = [] := by
            have hP := (run.2 st_y' (.internal (W.target pA) ()) u_y' hEY').2 (.inl (W.target pA))
            unfold Participates at hP; split at hP
            · rename_i hAbs
              simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
            · exact hP.2.2.2.2.1
          have hPost : r.stateAt (st_y' + 1) = u_y' := by simp only [Path.stateAt, hEY']
          have hIn1 := hWinY' (st_y' + 1) (Nat.lt_succ_self st_y') hyLtScr'
          rw [hPost, service_head_effect run.2 hEY' hHY'] at hIn1 ⊢
          have hF : ∀ (s : State Port), s.outbox = [] → (W.reverse pA, Packet.changeRoot) ∈ (followBest s).outbox →
              (followBest s).outbox = [(W.reverse pA, Packet.changeRoot)] := by
            intro s hE hm; dsimp [followBest] at hm ⊢
            cases hB : s.bestHop with
            | none => rw [hB] at hm; dsimp only at hm; rw [hE] at hm; cases hm
            | some q =>
              rw [hB] at hm; dsimp only at hm ⊢
              by_cases hBr : s.status q = .branch
              · simp only [hBr, ↓reduceIte, emit, hE, List.nil_append, List.mem_singleton] at hm ⊢
                injection hm with h1 _; rw [h1]
              · simp only [hBr, ↓reduceIte, emit, select, hE, List.nil_append, List.mem_singleton] at hm
                injection hm with _ h2; cases h2
          rcases hTY' with hCRy | ⟨vy, hRepy, hPary, hNotSy, hImpy⟩
          · rw [hCRy] at hIn1 ⊢; dsimp [dispatch] at hIn1 ⊢; exact hF _ hEmpty hIn1
          · rw [hRepy] at hIn1 ⊢; dsimp [dispatch, receiveReport] at hIn1 ⊢
            have hNN : ¬ (r.stateAt st_y' (.inl (W.target pA))).parent ≠ some p_y' := not_not.mpr hPary
            simp only [hNN, hNotSy, hImpy, ↓reduceIte] at hIn1 ⊢; exact hF _ hEmpty hIn1
        have hSendEq : orig_cr'.sentAt = orig4.sentAt := by
          have hSendA : r.events.get? orig_cr'.sentAt = some (.send (W.reverse pA) .changeRoot, orig_cr'.sendState) := by
            have h := orig_cr'.sent; rwa [hWireCr', hPktCr'] at h
          have hSend4 : r.events.get? orig4.sentAt = some (.send (W.reverse pA) .changeRoot, orig4.sendState) := by
            have h := orig4.sent; rwa [hWire4, hPortEq, hPkt4] at h
          -- Any send of `(W.reverse pA, .changeRoot)` inside an outbox window starting from a singleton outbox MUST be the first send!
          have hNoEarlierSend : ∀ {s1 s2 u1}, st_y' < s1 → s1 < s2 →
              r.events.get? s1 = some (.send (W.reverse pA) .changeRoot, u1) →
              (∀ k, st_y' < k → k ≤ s2 → (W.reverse pA, Packet.changeRoot) ∈ (r.stateAt k (.inl (W.target pA))).outbox) →
              False := by
            intro s1 s2 u1 hs1Gt hs1Lt hS1 hWin2
            -- On `[st_y' + 1, s1]`, outbox stays `[(W.reverse pA, .changeRoot)]`!
            have hStay : ∀ d, st_y' + 1 + d ≤ s1 →
                (r.stateAt (st_y' + 1 + d) (.inl (W.target pA))).outbox = [(W.reverse pA, Packet.changeRoot)] := by
              intro d; induction d with
              | zero => intro _; exact hOutSingleton
              | succ d ih =>
                intro hd
                have hPrev := ih (by omega)
                cases hEv : r.events.get? (st_y' + 1 + d) with
                | none =>
                  have hEq : r.stateAt (st_y' + 1 + d + 1) = r.stateAt (st_y' + 1 + d) := by simp [Path.stateAt, hEv]
                  rw [← Nat.add_assoc, hEq]; exact hPrev
                | some next =>
                  obtain ⟨act, u⟩ := next
                  have hPost : r.stateAt (st_y' + 1 + d + 1) = u := by simp only [Path.stateAt, hEv]
                  rw [← Nat.add_assoc, hPost]
                  have hP := (run.2 (st_y' + 1 + d) act u hEv).2 (.inl (W.target pA))
                  unfold Participates at hP; split at hP
                  · rw [hP]; exact hPrev
                  · cases act with
                    | receive _ _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
                    | respond _ y => cases y
                    | stop _ => rcases hP with ⟨_, hEqU⟩; rw [hEqU]; exact hPrev
                    | internal _ _ =>
                      exfalso; rcases hP with ⟨rfl, _, _, _, hE, _⟩; rw [hPrev] at hE; cases hE
                    | invoke _ _ =>
                      rcases hP with ⟨_, hEqU⟩; rw [hEqU]; unfold wakeInput
                      by_cases hSt : (r.stateAt (st_y' + 1 + d) (.inl (W.target pA))).stopped = true
                      · simp [hSt, hPrev]
                      · simp [hSt]
                        have hNotA : (r.stateAt (st_y' + 1 + d) (.inl (W.target pA))).phase ≠ .asleep := fun hA => by
                          have hQ := (sleeping_quiet_at run (st_y' + 1 + d) (W.target pA) hA).1
                          rw [hPrev] at hQ; cases hQ
                        dsimp [wake]; simp [hNotA, hPrev]
                    | send e_s pkt_s =>
                      exfalso; rcases hP with ⟨_, _, _, hOut, hEqU⟩
                      rw [hOut] at hPrev; injection hPrev with _ hTl
                      have hInNext := hWin2 (st_y' + 1 + d + 1) (by omega) (by omega)
                      rw [hPost, hEqU] at hInNext; dsimp only [] at hInNext; rw [hTl] at hInNext; cases hInNext
            have hAtS1 := hStay (s1 - (st_y' + 1)) (by omega)
            rw [show st_y' + 1 + (s1 - (st_y' + 1)) = s1 by omega] at hAtS1
            have hPS1 := (run.2 s1 (.send (W.reverse pA) .changeRoot) u1 hS1).2 (.inl (W.target pA))
            unfold Participates at hPS1; split at hPS1
            · rename_i hAbs
              simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process, W.source_reverse] at hAbs
            · rcases hPS1 with ⟨_, _, _, hOut, hEqU⟩
              rw [hOut] at hAtS1; injection hAtS1 with _ hTl
              have hPostS1 : r.stateAt (s1 + 1) = u1 := by simp only [Path.stateAt, hS1]
              have hInNext := hWin2 (s1 + 1) (by omega) (by omega)
              rw [hPostS1, hEqU] at hInNext; dsimp only [] at hInNext; rw [hTl] at hInNext; cases hInNext
          rcases lt_trichotomy orig_cr'.sentAt orig4.sentAt with hLt | hEq | hGt
          · exact (hNoEarlierSend hyLtScr' hLt hSendA hWinY4).elim
          · exact hEq
          · exact (hNoEarlierSend hsty4LtScr4 hGt hSend4 hWinY').elim
        -- Now `orig_cr'.receivedAt = orig4.receivedAt`, contradicting `consumed_head_label_cannot_recur`!
        have hRecvEq : orig_cr'.receivedAt = orig4.receivedAt := by
          have hO1 : WireOccurrenceMatch r (W.reverse pA) orig_cr'.sentAt orig_cr'.receivedAt := by
            have h := orig_cr'.ordinal; rwa [hWireCr'] at h
          have hO2 : WireOccurrenceMatch r (W.reverse pA) orig_cr'.sentAt orig4.receivedAt := by
            have h := orig4.ordinal; rwa [hWire4, hPortEq, ← hSendEq] at h
          have hR1 := orig_cr'.received; rw [hWireCr', hPktCr'] at hR1
          have hR2 := orig4.received; rw [hWire4, hPortEq, hPkt4] at hR2
          rcases lt_trichotomy orig_cr'.receivedAt orig4.receivedAt with hLt | hEq | hGt
          · have := wire_occurrence_send_lt_of_receive_lt hLt hR1 hO1 hO2; omega
          · exact hEq
          · have := wire_occurrence_send_lt_of_receive_lt hGt hR2 hO2 hO1; omega
        have hHd4 : inboxOccurrences W.toLinks r (W.source e') t2' =
            (orig_cr'.receivedAt, pA, .changeRoot) :: orig4.labels := by
          have h := orig4.head; rw [hWire4, hPortEq, W.reverse_reverse, hTgtRevPA, hPkt4, ← hRecvEq] at h; exact h
        have hPop4 : (orig4.serviceState (.inl (W.source e'))).inbox = orig4.labels.map Prod.snd := by
          have h := orig4.popped; rw [hWire4, hPortEq, hTgtRevPA] at h; exact h
        have hEv4' : r.events.get? t2' = some (.internal (W.source e') (), orig4.serviceState) := by
          have h := orig4.handled; rw [hWire4, hPortEq, hTgtRevPA] at h; exact h
        have hNotInA := consumed_head_label_cannot_recur hEv4' hHd4 hPop4 ht2LtA
        apply hNotInA
        have hHdA' : inboxOccurrences W.toLinks r (W.source e') a =
            (orig_cr'.receivedAt, pA, .changeRoot) :: orig_cr'.labels := by
          have h := orig_cr'.head; rw [hWireCr', W.reverse_reverse, hTgtRevPA, hPktCr'] at h; exact h
        unfold inboxDeliveryLabels; rw [hHdA']; exact List.mem_cons_self ..
      · -- `et4'` is `WinningParentReportAt` at `t2' < a` on `W.source e'` in `(tag', some f)`!
        have hWin4 : WinningParentReportAt r (W.source e') t2' :=
          ⟨et4'.port, v4, et4'.postState, et4'.tail, et4'.event, hRep4 ▸ et4'.head, hPar4, hNotS4, hImp4⟩
        have hMatch4 := wave_boundary_at_most_one_winning_report_per_core run distinct onePort
          ht2LtA hTt0Lt hEarlier forestA (hFreshAll t2' ht2LtA) (hFreshAll tt0 hTt0Lt)
          hWin4 hWinv0 et4'.levelEq etv0.levelEq et4'.coreEq etv0.coreEq
        -- Then `t2' = tt0`, contradicting `tt0 ≤ s1' < t2'`!
        have hTt0LeT1 : tt0 ≤ s1' := by
          have hMono : ∀ k, k < L1.length → ∀ w t, L1[k]? = some (w, t) → tt0 ≤ t := by
            intro k; induction k with
            | zero =>
              intro _ w t hEq; rw [← List.head?_eq_getElem?, hHdL1] at hEq
              injection hEq with hP; injection hP with _ ht; omega
            | succ k ih =>
              intro hk w t hEq
              obtain ⟨u1'', s1'', u2'', s2'', _, h1, h2, hlt', _, _, _, _, _, _⟩ := hAdj1 k hk
              rw [h2] at hEq; injection hEq with hP; injection hP with _ ht
              have hPrev := ih (by omega) u1'' s1'' h1; omega
          exact hMono (LA.length - 2) (by omega) u1' s1' h2k
        obtain ⟨_, _, _, _, _, _, _, hlt12, _, _, _, _, _, _⟩ := hAdj1 (LA.length - 2) (by omega)
        -- `s1' < t2'` from `hAdj1`!
        have hT1LtT2 : s1' < t2' := by
          obtain ⟨u1'', s1'', u2'', s2'', _, h1, h2, hlt', _, _, _, _, _, _⟩ := hAdj1 (LA.length - 2) (by omega)
          have hP1 := Option.some.inj (h1.symm.trans h2k)
          have hP2 := Option.some.inj (h2.symm.trans h2s)
          have hs1 : s1'' = s1' := (Prod.mk.inj hP1).2
          have hs2 : s2'' = t2' := (Prod.mk.inj hP2).2
          omega
        omega
    · -- Case 2: `etA` is `WinningParentReportAt r (W.source e') a`, while `v0` had `WinningParentReportAt r v0 tt0` at `tt0 < a`!
      have hWinA : WinningParentReportAt r (W.source e') a := ⟨pA, vA, uA, tlA, evA, hRepA ▸ hHdA, hParA, hNotSA, hImpA⟩
      have hFreshA : FreshWinningPeerReportAt W r a :=
        (wave_boundary_trigger_at_boundary run distinct onePort hEarlier forestA).2
      have hEq := wave_boundary_at_most_one_winning_report_per_core_le run distinct onePort
        hTt0Lt.le (le_refl a) hEarlier forestA (hFreshAll tt0 hTt0Lt) hFreshA
        hWinv0 hWinA etv0.levelEq hLevA etv0.coreEq hCoreA
      omega

/-- Unconditional elimination of Subarm 3A (`tag' < completedLevels W r a (W.source e')`):
any winning `FreshConnectStaging W r e' tag' a` with `level(a, W.source e') = tag'`
cannot lag its completed component rank. -/
theorem wave_boundary_staging_rank_lag_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a tag' : Nat} {e' : Port}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hFresh : FreshConnectStaging W r e' tag' a)
    (hWin : WinningConnectAt W r e' a)
    (hLevA : (r.stateAt a (.inl (W.source e'))).level = tag')
    (hLag : tag' < completedLevels W r a (W.source e')) : False := by
  obtain ⟨hTagPos, f, hCoreA, hNoEarlierStg, _⟩ :=
    wave_boundary_fresh_staging_chain_package run distinct onePort hEarlier forestA hFresh hWin hLevA
  obtain ⟨p_f, stage_f, hWf, hStageLtA, hOrigF, hReachF⟩ :=
    wave_boundary_stored_core_has_completed_rank_origin run distinct onePort
      (le_refl a) (le_refl a) hCoreA hEarlier forestA
  rw [hLevA] at hOrigF
  have hRankPf1 : completedLevels W r (stage_f + 1) (W.source p_f) = tag' :=
    hOrigF.rank_at_source
  have hRankPfA : completedLevels W r a (W.source p_f) = completedLevels W r a (W.source e') :=
    (completedLevels_eq_of_reachable W hReachF).symm
  -- Find the earliest `j_0 ∈ [stage_f + 1, a)` where `completedLevels W r (j_0 + 1) (W.source p_f) > tag'`.
  have hExJ : ∃ j, stage_f + 1 ≤ j ∧ j < a ∧ tag' < completedLevels W r (j + 1) (W.source p_f) := by
    by_contra hAll; push Not at hAll
    have hInd : ∀ d, stage_f + 1 + d ≤ a → completedLevels W r (stage_f + 1 + d) (W.source p_f) ≤ tag' := by
      intro d; induction d with
      | zero => intro _; rw [Nat.add_zero, hRankPf1]
      | succ d _ => intro hd; rw [← Nat.add_assoc]; exact hAll (stage_f + 1 + d) (by omega) (by omega)
    have hLe := hInd (a - (stage_f + 1)) (by omega)
    rw [show stage_f + 1 + (a - (stage_f + 1)) = a by omega, hRankPfA] at hLe; omega
  classical
  let j_0 := Nat.find hExJ
  obtain ⟨hStgLeJ, hj0LtA, hGtJ1⟩ := Nat.find_spec hExJ
  have hRankJ0 : completedLevels W r j_0 (W.source p_f) = tag' := by
    have hGe : tag' ≤ completedLevels W r j_0 (W.source p_f) := by
      rw [← hRankPf1]; exact completedLevels_mono W hStgLeJ (W.source p_f)
    by_cases hEq : j_0 = stage_f + 1
    · rw [hEq, hRankPf1]
    · have hPrev := Nat.find_min hExJ (by omega : j_0 - 1 < j_0)
      have hLe : completedLevels W r j_0 (W.source p_f) ≤ tag' := by
        by_contra hG; exact hPrev ⟨by omega, by omega, by rw [show j_0 - 1 + 1 = j_0 by omega]; omega⟩
      omega
  rcases completed_join_graph_step W (r := r) (n := j_0) with hSame | ⟨e_0, hDone0, hFresh0, _⟩
  · rw [completedLevels_at_unchanged_graph W hSame, hRankJ0] at hGtJ1; omega
  · have hReach0 : (CompletedJoinGraph W r j_0).Reachable (W.source e_0) (W.source p_f) ∨
        (CompletedJoinGraph W r j_0).Reachable (W.target e_0) (W.source p_f) := by
      by_contra hNotR
      have hEqJ1 : completedLevels W r (j_0 + 1) (W.source p_f) = completedLevels W r j_0 (W.source p_f) := by
        rw [completedLevels_at_fresh_join W hDone0 hFresh0]; unfold joinedLevels; simp [hNotR]
      rw [hEqJ1, hRankJ0] at hGtJ1; omega
    have hJL : joinedLevel (completedLevels W r j_0 (W.source e_0))
        (completedLevels W r j_0 (W.target e_0)) = completedLevels W r (j_0 + 1) (W.source p_f) := by
      rw [completedLevels_at_fresh_join W hDone0 hFresh0]; unfold joinedLevels; simp [hReach0]
    obtain ⟨k_0, u_j, tl_j, evJ, hdJ, hCompJ⟩ := hDone0
    obtain ⟨_, s_0, hs0LtJ, u_s0, hSend0, _, _⟩ :=
      inbox_connect_has_level_witness run (hdJ ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hSend0
    obtain ⟨st_0, hst0LtS0, act_0, u_0, ev0, hAbs0, hWin0⟩ := sent_connect_has_staging_snapshot run hSend0
    have hPost0 : r.stateAt (st_0 + 1) = u_0 := by simp only [Path.stateAt, ev0]
    have hQue0 : (e_0, Packet.connect k_0) ∈ (u_0 (.inl (W.source e_0))).outbox :=
      hPost0 ▸ (hWin0 (st_0 + 1) (Nat.lt_succ_self st_0) (Nat.succ_le_of_lt hst0LtS0)).1
    have hRankSrc0 : completedLevels W r j_0 (W.source e_0) = k_0 :=
      wave_boundary_connect_pending_no_rank_increase run distinct onePort hEarlier forestA
        j_0 hj0LtA.le st_0 e_0 k_0 act_0 u_0 (hst0LtS0.trans hs0LtJ) ev0 hAbs0 hQue0 hFresh0
    rcases hReach0 with hRSrc | hRTgt
    · -- Case 1: `W.source e_0` is in `W.source p_f`'s component at `j_0`, so `k_0 = tag'`!
      have hk0Eq : k_0 = tag' := by rw [← hRankSrc0, completedLevels_eq_of_reachable W hRSrc, hRankJ0]
      rw [hk0Eq] at hAbs0 hQue0
      obtain ⟨_, _, _, _, _, _, _, _, hLev0⟩ := connect_staging_positive_is_trigger run hTagPos ev0 hAbs0 hQue0
      have hCore0Ne : (r.stateAt st_0 (.inl (W.source e_0))).core ≠ none := by
        intro hN; have := coreless_level_invariant.stateAt run st_0 (W.source e_0) hN; omega
      cases hC0 : (r.stateAt st_0 (.inl (W.source e_0))).core with
      | none => exact (hCore0Ne hC0).elim
      | some f0 =>
        obtain ⟨p_0, h_0, hW0, hh0Lt, hOrig0, hReachP0⟩ :=
          wave_boundary_stored_core_has_completed_rank_origin run distinct onePort
            (hst0LtS0.trans hs0LtJ).le hj0LtA.le hC0 hEarlier forestA
        rw [hLev0] at hOrig0
        have hf0Eq : f0 = f := by
          have hForestJ : (BranchGraph W (r.stateAt j_0)).IsAcyclic :=
            forestA.anti (branch_graph_mono W run.2 hj0LtA.le)
          have hOrigEq := completed_rank_origin_unique run hForestJ hRankJ0
            hOrig0 hh0Lt hOrigF (by omega : stage_f < j_0) (hRSrc.symm.trans hReachP0) (SimpleGraph.Reachable.refl _)
          rw [← hW0, hOrigEq.2, hWf]
        exact hNoEarlierStg st_0 (by omega) e_0 act_0 u_0 ev0 hAbs0 hQue0 (hf0Eq ▸ hC0)
    · -- Case 2: `W.target e_0` is in `W.source p_f`'s component at `j_0`.
      have hRankTgt0 : completedLevels W r j_0 (W.target e_0) = tag' :=
        (completedLevels_eq_of_reachable W hRTgt).trans hRankJ0
      have hk0Ge : tag' ≤ k_0 := by
        rw [hRankSrc0, hRankTgt0] at hJL; unfold joinedLevel at hJL
        change tag' < completedLevels W r (j_0 + 1) (W.source p_f) at hGtJ1
        by_cases hEq : k_0 = tag'
        · omega
        · simp only [hEq, ↓reduceIte] at hJL
          rcases le_total k_0 tag' with hLe | hGe
          · have hM : max k_0 tag' = tag' := Nat.max_eq_right hLe
            rw [hM] at hJL; omega
          · exact hGe
      have hLevTgtLe : (r.stateAt j_0 (.inl (W.target e_0))).level ≤ tag' := by
        rw [← hRankTgt0]; exact (hEarlier j_0 hj0LtA).ext.boundary.upper (W.target e_0)
      have hReadyJ : (r.stateAt j_0 (.inl (W.target e_0))).level ≤ k_0 := hLevTgtLe.trans hk0Ge
      have hk0EqLev : k_0 = (r.stateAt j_0 (.inl (W.target e_0))).level := by
        have h := wave_boundary_announce_tag_eq run distinct onePort hj0LtA hEarlier forestA
          (by rw [W.source_reverse]; exact evJ) (by rw [W.source_reverse]; exact hdJ)
          (by rw [W.source_reverse]; exact hCompJ) (by rw [W.source_reverse]; exact hReadyJ)
        rwa [W.source_reverse] at h
      have hk0Eq : k_0 = tag' := by omega
      have hLevTgtEq : (r.stateAt j_0 (.inl (W.target e_0))).level = tag' := by omega
      have hNotAsl : (r.stateAt j_0 (.inl (W.target e_0))).phase ≠ .asleep := by
        intro hAsl
        have hC := sleeping_core_invariant.stateAt run j_0 (W.target e_0) hAsl
        have hZ := coreless_level_invariant.stateAt run j_0 (W.target e_0) hC
        omega
      have hNotBasicW : (wake (W.incident (W.target e_0)) W.weight
          {r.stateAt j_0 (.inl (W.target e_0)) with inbox := tl_j}).status (W.reverse e_0) ≠ .basic := by
        rcases hCompJ with hLt | hNB
        · exfalso
          have hWL : (wake (W.incident (W.target e_0)) W.weight
              {r.stateAt j_0 (.inl (W.target e_0)) with inbox := tl_j}).level =
              (r.stateAt j_0 (.inl (W.target e_0))).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl => (hNotAsl hAsl).elim)
          omega
        · exact hNB
      have hWakeId : wake (W.incident (W.target e_0)) W.weight
          {r.stateAt j_0 (.inl (W.target e_0)) with inbox := tl_j} =
          {r.stateAt j_0 (.inl (W.target e_0)) with inbox := tl_j} := by
        dsimp [wake]; exact ite_eq_right_iff.mpr (fun h => (hNotAsl h).elim)
      rw [hWakeId] at hNotBasicW
      have hForestJ : (BranchGraph W (r.stateAt j_0)).IsAcyclic :=
        forestA.anti (branch_graph_mono W run.2 hj0LtA.le)
      have hLinkedJ : InitiatesUseCompletedLinks W r j_0 :=
        fun z hz => (hEarlier z (hz.trans hj0LtA)).ext.boundary.completedInitiate
      have hNotRejJ : (r.stateAt j_0 (.inl (W.target e_0))).status (W.reverse e_0) ≠ .rejected :=
        (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j_0)
          ⟨k_0, u_j, tl_j, evJ, hdJ, hCompJ⟩ hFresh0 hForestJ hLinkedJ).2
      have hBrJ : HasBranch (r.stateAt j_0) (W.source (W.reverse e_0)) (W.reverse e_0) := by
        rw [W.source_reverse]
        cases hSt : (r.stateAt j_0 (.inl (W.target e_0))).status (W.reverse e_0) with
        | basic => exact (hNotBasicW hSt).elim
        | rejected => exact (hNotRejJ hSt).elim
        | branch => exact hSt
      have hFreshRev : ¬ (CompletedJoinGraph W r j_0).Adj (W.source (W.reverse e_0)) (W.target (W.reverse e_0)) := by
        rw [W.source_reverse, W.target_reverse]; exact fun hA => hFresh0 hA.symm
      have hPendRev : PendingJoin W.toLinks (r.stateAt j_0) (W.reverse e_0) := by
        rcases branch_has_pending_or_completed_join run hBrJ with hP | hC1 | hC2
        · exact hP
        · exfalso; obtain ⟨k', hk', hD'⟩ := hC1
          exact hFreshRev (Or.inl ⟨W.reverse e_0, rfl, rfl, k', hk', hD'⟩)
        · exfalso; obtain ⟨k', hk', hD'⟩ := hC2
          rw [W.reverse_reverse] at hD'
          exact hFresh0 (Or.inl ⟨e_0, rfl, rfl, k', hk', hD'⟩)
      obtain ⟨st_1, hst1LtJ, L_1, act_1, u_1, ev1, hAbs1, hQue1⟩ :=
        PendingJoin.has_earlier_staging run hPendRev
      have hRank1 : completedLevels W r j_0 (W.source (W.reverse e_0)) = L_1 :=
        wave_boundary_connect_pending_no_rank_increase run distinct onePort hEarlier forestA
          j_0 hj0LtA.le st_1 (W.reverse e_0) L_1 act_1 u_1 hst1LtJ ev1 hAbs1 hQue1 hFreshRev
      rw [W.source_reverse, hRankTgt0] at hRank1
      subst hRank1
      obtain ⟨_, _, _, _, _, _, _, _, hLev1⟩ := connect_staging_positive_is_trigger run hTagPos ev1 hAbs1 hQue1
      have hCore1Ne : (r.stateAt st_1 (.inl (W.source (W.reverse e_0)))).core ≠ none := by
        intro hN; have := coreless_level_invariant.stateAt run st_1 (W.source (W.reverse e_0)) hN; omega
      cases hC1 : (r.stateAt st_1 (.inl (W.source (W.reverse e_0)))).core with
      | none => exact (hCore1Ne hC1).elim
      | some f1 =>
        obtain ⟨p_1, h_1, hW1, hh1Lt, hOrig1, hReachP1⟩ :=
          wave_boundary_stored_core_has_completed_rank_origin run distinct onePort
            hst1LtJ.le hj0LtA.le hC1 hEarlier forestA
        rw [hLev1] at hOrig1
        have hf1Eq : f1 = f := by
          have hOrigEq := completed_rank_origin_unique run hForestJ hRankJ0
            hOrig1 hh1Lt hOrigF (by omega : stage_f < j_0)
            (by rw [W.source_reverse] at hReachP1; exact hRTgt.symm.trans hReachP1) (SimpleGraph.Reachable.refl _)
          rw [← hW1, hOrigEq.2, hWf]
        exact hNoEarlierStg st_1 (by omega) (W.reverse e_0) act_1 u_1 ev1 hAbs1 hQue1 (hf1Eq ▸ hC1)

/-- Any positive-level `Connect l` staging at `a` in `(l, some f)` traces back to a
`WinningParentReportAt r root k` (`k ≤ a`) in the same `(l, some f)`. -/
theorem wave_boundary_positive_connect_staging_has_winning_report
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f : Nat} {e : Port} {act : Action Node Port} {u : Config Node Port}
    (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (ev : r.events.get? a = some (act, u))
    (hAbs : (e, Packet.connect l) ∉ (r.stateAt a (.inl (W.source e))).outbox)
    (hQue : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox)
    (hCore : (r.stateAt a (.inl (W.source e))).core = some f) :
    ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
      (r.stateAt k (.inl root)).level = l ∧ (r.stateAt k (.inl root)).core = some f := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hCRParAll : ∀ k ≤ a, ChangeRootFromParentAt W r k := fun k hk => by
    by_cases hLt : k < a
    · exact (hMaster k hLt).2.1
    · have hEq : k = a := by omega
      subst hEq
      exact wave_boundary_changeRoot_from_parent_at_boundary run distinct onePort hEarlier forestA
  obtain ⟨pA, mA, tlA, hActA, hHdA, hTrigA, _, _, hLevA⟩ :=
    connect_staging_positive_is_trigger run hlPos ev hAbs hQue
  subst hActA
  let etA : StagingEpochTrigger r l f (W.source e) a :=
    ⟨u, pA, mA, tlA, ev, hHdA, hTrigA, hLevA, hCore⟩
  have hChA := stagingEpochTrigger_has_chain run distinct onePort hEarlier forestA hCRParAll
    a (W.source e) (le_refl a) etA
  obtain ⟨_, root, k_w, _, hkwLeA, ⟨etW⟩, hWinW, _, _, _, _⟩ :=
    stagingTriggerChain_to_list hChA
  exact ⟨root, k_w, hkwLeA, hWinW, etW.levelEq, etW.coreEq⟩


end DistributedAlgorithms.GHS.Protocol


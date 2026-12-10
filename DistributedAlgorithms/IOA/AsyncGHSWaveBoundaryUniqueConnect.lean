import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryUniqueWinning
import DistributedAlgorithms.IOA.AsyncGHSConnectOnce
import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrenceOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A `ChangeRootTrigger` execution at node `u` and step `st` while `u` is at
level `l` and core `some f`. -/
private structure EpochTrigger
    (r : Path (Config Node Port) (Action Node Port))
    (l f : Nat) (u : Node) (st : Nat) where
  postState : Config Node Port
  port : Port
  msg : Packet
  tail : List (Port × Packet)
  event : r.events.get? st = some (.internal u (), postState)
  head : (r.stateAt st (.inl u)).inbox = (port, msg) :: tail
  trigger : ChangeRootTrigger (r.stateAt st (.inl u)) port msg
  levelEq : (r.stateAt st (.inl u)).level = l
  coreEq : (r.stateAt st (.inl u)).core = some f

/-- Every `EpochTrigger` drains `u`'s empty outbox into `followBest`, so its
post-state outbox contains at most one packet. -/
private theorem epochTrigger_outbox_unique
    (run : r.IsExecution (network W.toLinks)) {l f u st}
    (et : EpochTrigger r l f u st) {e1 e2 : Port} {pkt1 pkt2 : Packet}
    (h1 : (e1, pkt1) ∈ (et.postState (.inl u)).outbox)
    (h2 : (e2, pkt2) ∈ (et.postState (.inl u)).outbox) :
    e1 = e2 ∧ pkt1 = pkt2 := by
  have hStep := run.2 st _ et.postState et.event
  have hLocal : localStep W.toLinks u (r.stateAt st (.inl u)) (.internal u ()) (et.postState (.inl u)) := by
    have hP := hStep.2 (.inl u)
    unfold Participates at hP; split at hP
    · rename_i hAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
    · exact hP
  have hOutEmpty : (r.stateAt st (.inl u)).outbox = [] := hLocal.2.2.2.2.1
  rw [service_head_effect run.2 et.event et.head] at h1 h2
  rcases et.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
  · rw [hCR] at h1 h2
    simp only [dispatch, followBest] at h1 h2
    cases hBest : (r.stateAt st (.inl u)).bestHop with
    | none => rw [hBest] at h1; simp [hOutEmpty] at h1
    | some e =>
      rw [hBest] at h1 h2
      by_cases hBr : (r.stateAt st (.inl u)).status e = .branch
      · simp only [hBr, ↓reduceIte, emit, hOutEmpty, List.nil_append, List.mem_singleton] at h1 h2
        exact Prod.mk.inj (h1.trans h2.symm)
      · simp only [hBr, ↓reduceIte, emit, select, hOutEmpty, List.nil_append, List.mem_singleton] at h1 h2
        exact Prod.mk.inj (h1.trans h2.symm)
  · rw [hRep] at h1 h2
    simp only [dispatch, receiveReport, hPar, ne_eq, not_true_eq_false, ↓reduceIte, hNotS, hImp, followBest] at h1 h2
    cases hBest : (r.stateAt st (.inl u)).bestHop with
    | none => rw [hBest] at h1; simp [hOutEmpty] at h1
    | some e =>
      rw [hBest] at h1 h2
      by_cases hBr : (r.stateAt st (.inl u)).status e = .branch
      · simp only [hBr, ↓reduceIte, emit, hOutEmpty, List.nil_append, List.mem_singleton] at h1 h2
        exact Prod.mk.inj (h1.trans h2.symm)
      · simp only [hBr, ↓reduceIte, emit, select, hOutEmpty, List.nil_append, List.mem_singleton] at h1 h2
        exact Prod.mk.inj (h1.trans h2.symm)

/-- Under `WaveBoundaryCertificate < a` and `NoDoubleTriggerAt (< j)` (`j ≤ a`),
any two `EpochTrigger r l f u` steps before `j` at the same node `u` and level `l`
must coincide. -/
private theorem epochTrigger_unique_at_node
    (run : r.IsExecution (network W.toLinks)) {a j l f u st1 st2}
    (hjLe : j ≤ a) (h1Lt : st1 < j) (h2Lt : st2 < j)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (et1 : EpochTrigger r l f u st1) (et2 : EpochTrigger r l f u st2) :
    st1 = st2 := by
  have hNoDrop : ∀ z < a, ∀ v, (r.stateAt z (.inl v)).level ≤ (r.stateAt (z + 1) (.inl v)).level :=
    fun z hz v => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave v
  have hMono : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 < a →
      (r.stateAt m1 (.inl v)).level ≤ (r.stateAt m2 (.inl v)).level := by
    intro m1 m2 v h12 h2a
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl v)).level ≤ (r.stateAt (m1 + d) (.inl v)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) v)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  have hNoInstOfEq : ∀ {m1 m2}, m1 < m2 → m2 < a →
      (r.stateAt m1 (.inl u)).level = l → (r.stateAt m2 (.inl u)).level = l →
      NoInstallation r u (m1 + 1) m2 := by
    intro m1 m2 hLt hM2a hL1 hL2 z hz1 hz2 t q l' f' mode' tl' hEvZ hHdZ
    have hStr := strict_initiate_wave_strict_install run (hEarlier z (by omega)).wave hHdZ
    have hPostZ : r.stateAt (z + 1) = t := by simp only [Path.stateAt, hEvZ]
    have hLevZ1 : (r.stateAt (z + 1) (.inl u)).level = l' := by
      rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hM1 := hMono u (by omega : m1 ≤ z) (by omega)
    have hM2 := hMono u (by omega : z + 1 ≤ m2) hM2a
    omega
  rcases lt_trichotomy st1 st2 with hLt | hEq | hGt
  · exfalso
    exact hNoDouble st2 h2Lt u st1 et1.postState et1.port et1.msg et1.tail
      et2.postState et2.port et2.msg et2.tail hLt
      (hNoInstOfEq hLt (by omega) et1.levelEq et2.levelEq)
      et1.event et1.head et1.trigger et2.event et2.head et2.trigger
  · exact hEq
  · exfalso
    exact hNoDouble st1 h1Lt u st2 et2.postState et2.port et2.msg et2.tail
      et1.postState et1.port et1.msg et1.tail hGt
      (hNoInstOfEq hGt (by omega) et2.levelEq et1.levelEq)
      et2.event et2.head et2.trigger et1.event et1.head et1.trigger

/-- Every physical `(e, .connect l)` send at `s` with `0 < l` and sender core
`some f` was staged at an earlier `EpochTrigger r l f (W.source e) st` whose
post-state outbox contains `(e, .connect l)`. -/
private theorem sent_connect_has_epochTrigger
    (run : r.IsExecution (network W.toLinks)) {s l f : Nat} {e : Port} {t : Config Node Port}
    (hlPos : 0 < l)
    (hSend : r.events.get? s = some (.send e (.connect l), t))
    (hCore : (r.stateAt s (.inl (W.source e))).core = some f) :
    ∃ st < s, ∃ et : EpochTrigger r l f (W.source e) st,
      (e, Packet.connect l) ∈ (et.postState (.inl (W.source e))).outbox := by
  obtain ⟨st, hstLt, act, u_st, hEvSt, hAbsSt, hWinSt⟩ := sent_connect_has_staging_snapshot run hSend
  have hPostSt : r.stateAt (st + 1) = u_st := by simp only [Path.stateAt, hEvSt]
  have hInSt : (e, Packet.connect l) ∈ (u_st (.inl (W.source e))).outbox :=
    hPostSt ▸ (hWinSt (st + 1) (Nat.lt_succ_self st) hstLt).1
  rcases actual_connect_generation run hEvSt hAbsSt hInSt with
    ⟨_, hW⟩ | ⟨p, pkt, tl, hActEq, hHdSt, hCauseSt⟩
  · have := hW.2.2; omega
  · subst act
    have hTrig : ChangeRootTrigger (r.stateAt st (.inl (W.source e))) p pkt ∧
        l = (r.stateAt st (.inl (W.source e))).level := by
      cases hCauseSt with
      | wakingConnect hW => have := hW.2.2; omega
      | wakingTest hW => have := hW.2.2; omega
      | changeRoot hF => exact ⟨Or.inl rfl, hF.2.2⟩
      | parentReport hF hPar hNotS hImp => exact ⟨Or.inr ⟨_, rfl, hPar, hNotS, hImp⟩, hF.2.2⟩
    have hNoInst : NoInstallation r (W.source e) (st + 1) s := by
      intro z hz1 hz2 u_z q l' f' mode' tl' hEvZ _
      have hStepZ := run.2 z _ u_z hEvZ
      have hLocalZ : localStep W.toLinks (W.source e) (r.stateAt z (.inl (W.source e)))
          (.internal (W.source e) ()) (u_z (.inl (W.source e))) := by
        have hP := hStepZ.2 (.inl (W.source e))
        unfold Participates at hP; split at hP
        · rename_i hAbs
          simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
        · exact hP
      have hInZ := (hWinSt z (by omega) hz2.le).1
      rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
    have hCoreSt1 : (r.stateAt (st + 1) (.inl (W.source e))).core = (r.stateAt st (.inl (W.source e))).core := by
      rw [hPostSt, service_head_effect run.2 hEvSt hHdSt]
      rcases hTrig.1 with rfl | ⟨v, rfl, hPar, hNotS, hImp⟩
      · simp only [dispatch, followBest]
        cases (r.stateAt st (.inl (W.source e))).bestHop with
        | none => rfl
        | some q => by_cases hBr : (r.stateAt st (.inl (W.source e))).status q = .branch <;>
            simp [hBr, emit, select]
      · simp only [dispatch, receiveReport, hPar, ne_eq, not_true_eq_false, ↓reduceIte, hNotS, hImp, followBest]
        cases (r.stateAt st (.inl (W.source e))).bestHop with
        | none => rfl
        | some q => by_cases hBr : (r.stateAt st (.inl (W.source e))).status q = .branch <;>
            simp [hBr, emit, select]
    have hCoreEq : (r.stateAt st (.inl (W.source e))).core = some f := by
      have hMeta := (metadata_preserved_without_installation run (by omega : st + 1 ≤ s) hNoInst).1
      rw [← hCoreSt1, ← hMeta, hCore]
    exact ⟨st, hstLt, ⟨u_st, p, pkt, tl, hEvSt, hHdSt, hTrig.1, hTrig.2.symm, hCoreEq⟩, hInSt⟩

/-- Helper: when an `Initiate` is installed at `y` from `q_inst ≠ e` while
`status e = .branch` and `W.source e = y`, `receiveInitiate` queues
`(e, .initiate l_inst f_inst mode_inst)` in `y`'s post-state outbox. -/
private theorem receiveInitiate_queues_branch_child
    (s : State Port) (ports : List Port) (w : Port → Nat)
    {q_inst e : Port} {l f : Nat} {mode : Mode}
    (hMem : e ∈ ports) (hNe : e ≠ q_inst) (hBr : s.status e = .branch) :
    (e, Packet.initiate l f mode) ∈ (receiveInitiate ports w s q_inst l f mode).outbox := by
  have hInChild : e ∈ ports.filter (fun r => r != q_inst && s.status r == .branch) := by
    simp [List.mem_filter, hMem, hNe, hBr]
  have hInNext : (e, Packet.initiate l f mode) ∈
      s.outbox ++ (ports.filter (fun r => r != q_inst && s.status r == .branch)).map
        (fun r => (r, Packet.initiate l f mode)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨e, hInChild, rfl⟩)
  unfold receiveInitiate
  cases mode with
  | searching =>
    simp only [↓reduceIte]
    unfold probe
    split
    · unfold relayReport
      split
      · split
        · exact hInNext
        · simp only [emit, List.mem_append]; exact Or.inl (List.mem_append.mp hInNext)
      · exact hInNext
    · simp only [emit, List.mem_append]; exact Or.inl (List.mem_append.mp hInNext)
  | settled =>
    simp only [reduceCtorEq, ↓reduceIte]
    exact hInNext

/-- Helper: a `CountedSearchSend` `Initiate` send has `.branch` status on its
outgoing port at the send step. -/
private theorem counted_search_send_uses_branch
    (run : r.IsExecution (network W.toLinks)) {s l f : Nat} {e : Port} {t : Config Node Port}
    (hSend : r.events.get? s = some (.send e (.initiate l f .searching), t))
    (hLev : l = (r.stateAt s (.inl (W.source e))).level) :
    (r.stateAt s (.inl (W.source e))).status e = .branch := by
  obtain ⟨c, hcLt, u_c, hEvC, _, hCause⟩ := sent_initiate_handler_cases_with_branch run hSend
  rcases hCause with ⟨_, hBr, _, _, _, _⟩ | ⟨tag, tl, hHd, _, hAbsOrAnn⟩
  · exact branch_persists run.2 hcLt.le hBr
  · rcases hAbsOrAnn with ⟨hLow, _⟩ | ⟨_, hSucc, _, _⟩
    · have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
      have hBr1 : (r.stateAt (c + 1) (.inl (W.source e))).status e = .branch := by
        rw [hPostC, service_head_effect run.2 hEvC hHd]
        simp only [dispatch, receiveConnect]
        rw [ite_eq_left hLow]
        split
        · simp [select, Function.update]
        · split <;> simp [emit, select, Function.update]
      exact branch_persists run.2 hcLt hBr1
    · omega

/-- Backward step from an `EpochTrigger r l f x st` (`st < j ≤ a`): either
`WinningParentReportAt r x st` holds, or `ChangeRootFromParentAt W r st` yields a
strictly earlier `EpochTrigger r l f y st_y` (`st_y < st`) whose post-state outbox
stages `(e, .changeRoot)` on a port `e` from `y` to `x`. -/
private theorem epochTrigger_backward_step
    (run : r.IsExecution (network W.toLinks)) {a j l f x st}
    (hjLe : j ≤ a) (hstLt : st < j)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (et : EpochTrigger r l f x st) :
    WinningParentReportAt r x st ∨
      ∃ y st_y, st_y < st ∧ ∃ et_y : EpochTrigger r l f y st_y,
        ∃ e, W.source e = y ∧ W.target e = x ∧
          (e, Packet.changeRoot) ∈ (et_y.postState (.inl y)).outbox := by
  rcases et.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
  · right
    have hHeadCR : (r.stateAt st (.inl x)).inbox = (et.port, .changeRoot) :: et.tail := hCR ▸ et.head
    obtain ⟨_, orig_cr, hWireCR, hPktCR, s_rep, d_rep, a_bh, st_y, u_rep, u_drep, u_a, u_y,
      v_r, tl_a, labels_a, p_y, m_y, tl_y,
      hsLtD, hdLtA, haLtJy, hjyLtScr, hScrLtSt, hNoInstS, hNoInstY,
      hSendRep, hRecvRep, hMatchRep, hEvA, hOccA, hHdA, hNotParA, hEvY, hHdY, hTrigY, hWinY⟩ :=
      hCRPar st hstLt x et.port et.postState et.tail et.event hHeadCR
    set y := W.target et.port
    have hSrcPort : W.source et.port = x := by
      have h := inbox_packet_has_receive run st (hHeadCR ▸ List.mem_cons_self ..)
      exact h.1
    -- 1. Extract `CountedDebitOrigin` at `a_bh` and match its debit to `(s_rep, d_rep)`.
    have hDebA : ChildReportDebit r y a_bh :=
      ⟨W.reverse et.port, some v_r, u_a, tl_a, hEvA, hHdA, hNotParA⟩
    obtain ⟨orig⟩ := (hEarlier a_bh (by omega)).ext.boundary.origins y hDebA
    have hHeadEq := orig.debit.head.symm.trans hOccA
    injection hHeadEq with hEntry _
    have hDelEq : orig.debit.deliveredAt = d_rep := congrArg Prod.fst hEntry
    have hPortEq : orig.debit.port = W.reverse et.port := congrArg (Prod.fst ∘ Prod.snd) hEntry
    have hSendEq : orig.debit.sentAt = s_rep := by
      have hS1 := orig.debit.sendEvent
      have hM1 := orig.debit.matchOrdinal
      rw [hPortEq, W.reverse_reverse] at hS1 hM1
      rw [hDelEq] at hM1
      exact wire_occurrence_send_unique hS1 hSendRep hM1 hMatchRep
    -- 2. Match `orig.epoch` to `(l, f)` at `(x, st)`.
    have hTgtPort : W.target orig.debit.port = x := by
      rw [hPortEq, W.target_reverse, hSrcPort]
    have hNoInstInstSt : NoInstallation r x (orig.epoch.installation + 1) st := by
      have hStab := orig.epoch.stable
      rw [hTgtPort, hSendEq] at hStab
      intro z hz1 hz2
      by_cases hzLt : z < s_rep
      · exact hStab z hz1 hzLt
      · exact hNoInstS z (by omega) hz2
    have hInstPost : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by
      have hEv := orig.epoch.installationEvent; simp only [Path.stateAt, hEv]
    have hInstInbox : (r.stateAt orig.epoch.installation (.inl x)).inbox =
        (W.reverse orig.debit.port, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
          orig.epoch.installationLabels.map Prod.snd := by
      have hEr := (inbox_occurrences_erase W.toLinks run x orig.epoch.installation).symm
      have hOcc := orig.epoch.installationHead; rw [hTgtPort] at hOcc
      rw [hOcc, List.map_cons] at hEr; exact hEr
    have hInstEvX : r.events.get? orig.epoch.installation = some (.internal x (), orig.epoch.installedState) := by
      have h := orig.epoch.installationEvent; rwa [hTgtPort] at h
    have hInstLtSt : orig.epoch.installation < st := by
      have h1 := orig.epoch.beforeReport; rw [hSendEq] at h1; omega
    have hMetaInstSt := metadata_preserved_without_installation run (by omega : orig.epoch.installation + 1 ≤ st) hNoInstInstSt
    have hEpochLev : orig.epoch.level = l := by
      have hL1 : (r.stateAt (orig.epoch.installation + 1) (.inl x)).level = orig.epoch.level := by
        rw [hInstPost, service_head_effect run.2 hInstEvX hInstInbox]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      rw [← hL1, ← hMetaInstSt.2.1, et.levelEq]
    have hEpochCore : orig.epoch.core = f := by
      have hC1 : (r.stateAt (orig.epoch.installation + 1) (.inl x)).core = some orig.epoch.core := by
        rw [hInstPost, service_head_effect run.2 hInstEvX hInstInbox]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
      have hEq : some orig.epoch.core = some f := by rw [← hC1, ← hMetaInstSt.1, et.coreEq]
      exact Option.some.inj hEq
    -- 3. Match `orig.epoch.requestSend` at `y` to `(l, some f)` and `.branch`.
    have hReqSend : r.events.get? orig.epoch.requestSend =
        some (.send (W.reverse et.port) (.initiate l f orig.epoch.mode), orig.epoch.sendState) := by
      have h := orig.epoch.sendEvent; rwa [hPortEq, hEpochLev, hEpochCore] at h
    obtain ⟨e_cs, l_cs, f_cs, t_cs, hSendCs, hSrcCs, hLevCs⟩ := orig.counted
    rw [hReqSend] at hSendCs
    injection hSendCs with hPairCs; injection hPairCs with hActCs _
    injection hActCs with hECs hPktCs; injection hPktCs with hLCs _ hModeCs
    have hModeEq : orig.epoch.mode = .searching := hModeCs
    rw [hModeEq] at hReqSend
    have hLevReq : (r.stateAt orig.epoch.requestSend (.inl y)).level = l := by
      rw [hLCs, hLevCs]
    have hCoreReq : (r.stateAt orig.epoch.requestSend (.inl y)).core = some f := by
      rcases sent_initiate_advertises_current_tag_or_successor run hReqSend with ⟨hC, _⟩ | ⟨hS, _⟩
      · rwa [W.source_reverse] at hC
      · rw [W.source_reverse] at hS
        change l = (r.stateAt orig.epoch.requestSend (.inl y)).level + 1 at hS
        omega
    have hBrReq : (r.stateAt orig.epoch.requestSend (.inl y)).status (W.reverse et.port) = .branch := by
      have h := counted_search_send_uses_branch run hReqSend (by rw [W.source_reverse]; exact hLevReq.symm)
      rwa [W.source_reverse] at h
    -- 4. Prove `NoInstallation r y (orig.epoch.requestSend + 1) a_bh` via FIFO.
    have hNoInstReqA : NoInstallation r y (orig.epoch.requestSend + 1) a_bh := by
      classical
      by_contra hHasInst
      have hEx : ∃ d, d < a_bh - (orig.epoch.requestSend + 1) ∧
          ∃ u q l' f' m' tl',
            r.events.get? (a_bh - 1 - d) = some (.internal y (), u) ∧
            (r.stateAt (a_bh - 1 - d) (.inl y)).inbox = (q, .initiate l' f' m') :: tl' := by
        unfold NoInstallation at hHasInst
        push Not at hHasInst
        obtain ⟨z, hz1, hz2, u, q, l', f', m', tl', hEvZ, hHdZ⟩ := hHasInst
        refine ⟨a_bh - 1 - z, by omega, u, q, l', f', m', tl', ?_, ?_⟩
        · have hEq : a_bh - 1 - (a_bh - 1 - z) = z := by omega
          rwa [hEq]
        · have hEq : a_bh - 1 - (a_bh - 1 - z) = z := by omega
          rwa [hEq]
      let d := Nat.find hEx
      have hdSpec := Nat.find_spec hEx
      set inst_y := a_bh - 1 - d
      obtain ⟨hdLt, u_iy, q_iy, l_iy, f_iy, m_iy, tl_iy, hEvIy, hHdIy⟩ := hdSpec
      have hReqLtIy : orig.epoch.requestSend < inst_y := by omega
      have hIyLtA : inst_y < a_bh := by omega
      have hNoInstIyA : NoInstallation r y (inst_y + 1) a_bh := by
        intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ hHdZ
        have hDzLt : a_bh - 1 - z < d := by omega
        refine Nat.find_min hEx hDzLt ⟨by omega, u_z, q_z, l_z, f_z, m_z, tl_z, ?_, ?_⟩
        · have hEq : a_bh - 1 - (a_bh - 1 - z) = z := by omega
          rwa [hEq]
        · have hEq : a_bh - 1 - (a_bh - 1 - z) = z := by omega
          rwa [hEq]
      have hNeQ : W.reverse et.port ≠ q_iy := by
        intro hEq
        have hPostIy : r.stateAt (inst_y + 1) = u_iy := by simp only [Path.stateAt, hEvIy]
        have hParIy1 : (r.stateAt (inst_y + 1) (.inl y)).parent = some (W.reverse et.port) := by
          rw [hPostIy, service_head_effect run.2 hEvIy hHdIy, ← hEq]
          simp only [dispatch, receiveInitiate]
          cases m_iy with
          | searching =>
            simp only [↓reduceIte]; unfold probe
            cases least _ _ with
            | none => unfold relayReport; split; · split <;> rfl
                      · rfl
            | some _ => rfl
          | settled => simp only [reduceCtorEq, ↓reduceIte]
        have hMetaIyA := (metadata_preserved_without_installation run (by omega : inst_y + 1 ≤ a_bh) hNoInstIyA).2.2
        exact hNotParA (hMetaIyA.trans hParIy1)
      have hBrIy : (r.stateAt inst_y (.inl y)).status (W.reverse et.port) = .branch :=
        branch_persists run.2 hReqLtIy.le hBrReq
      have hInOutIy1 : (W.reverse et.port, Packet.initiate l_iy f_iy m_iy) ∈
          (r.stateAt (inst_y + 1) (.inl y)).outbox := by
        have hPostIy : r.stateAt (inst_y + 1) = u_iy := by simp only [Path.stateAt, hEvIy]
        rw [hPostIy, service_head_effect run.2 hEvIy hHdIy]
        exact receiveInitiate_queues_branch_child _ _ _
          ((W.incident_exact y (W.reverse et.port)).2 (W.source_reverse et.port)) hNeQ hBrIy
      have hNotInOutA : (W.reverse et.port, Packet.initiate l_iy f_iy m_iy) ∉
          (r.stateAt a_bh (.inl y)).outbox := by
        have hStepA := run.2 a_bh _ u_a hEvA
        have hLocalA : localStep W.toLinks y (r.stateAt a_bh (.inl y)) (.internal y ()) (u_a (.inl y)) := by
          have hP := hStepA.2 (.inl y)
          unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        rw [hLocalA.2.2.2.2.1]; simp
      obtain ⟨s_fwd, hIy1LeSfwd, hSfwdLtA, u_sfwd, hSendFwd⟩ :=
        outgoing_disappearance_has_send run (by omega : inst_y + 1 ≤ a_bh) hInOutIy1 hNotInOutA
      -- FIFO on wire `W.reverse et.port`: `orig.epoch.requestSend < s_fwd < orig_cr.sentAt`.
      have hOrigCrSent : r.events.get? orig_cr.sentAt = some (.send (W.reverse et.port) .changeRoot, orig_cr.sendState) := by
        have h := orig_cr.sent; rwa [hWireCR, hPktCR] at h
      have hOrigCrRecv : r.events.get? orig_cr.receivedAt = some (.receive (W.reverse et.port) .changeRoot, orig_cr.receiveState) := by
        have h := orig_cr.received; rwa [hWireCR, hPktCR] at h
      have hOrigCrOrd : WireOccurrenceMatch r (W.reverse et.port) orig_cr.sentAt orig_cr.receivedAt := by
        have h := orig_cr.ordinal; rwa [hWireCR] at h
      have hOrigCrSentLtRecv : orig_cr.sentAt < orig_cr.receivedAt := by
        obtain ⟨s', hs'Lt, _, hSend', hOrd'⟩ := receive_has_wire_occurrence run hOrigCrRecv
        have hEq := wire_occurrence_send_unique hOrigCrSent hSend' hOrigCrOrd hOrd'
        omega
      obtain ⟨d_fwd, _, hdFwdLtCr, u_dfwd, hRecvFwd, hMatchFwd⟩ :=
        wire_occurrence_earlier_sends_matched run hOrigCrSentLtRecv hOrigCrOrd
          (by omega : s_fwd < orig_cr.sentAt) hSendFwd
      have hReqMatch : WireOccurrenceMatch r (W.reverse et.port) orig.epoch.requestSend orig.epoch.requestDelivery := by
        have h := orig.epoch.matchOrdinal; rwa [hPortEq] at h
      have hReqDelLtFwd : orig.epoch.requestDelivery < d_fwd :=
        wire_occurrence_receive_lt_of_send_lt (by omega : orig.epoch.requestSend < s_fwd) hReqSend hReqMatch hMatchFwd
      have hInstHeadX : inboxOccurrences W.toLinks r x orig.epoch.installation =
          (orig.epoch.requestDelivery, et.port, .initiate l f .searching) :: orig.epoch.installationLabels := by
        have h := orig.epoch.installationHead
        rwa [hTgtPort, hPortEq, W.reverse_reverse, hEpochLev, hEpochCore, hModeEq] at h
      have hCrHeadX : inboxOccurrences W.toLinks r x st =
          (orig_cr.receivedAt, et.port, .changeRoot) :: orig_cr.labels := by
        have h := orig_cr.head
        rwa [hWireCR, W.target_reverse, W.reverse_reverse, hSrcPort, hPktCR] at h
      have hCrRecvLtSt : orig_cr.receivedAt < st := by
        have hMem : orig_cr.receivedAt ∈ inboxDeliveryLabels W.toLinks r x st := by
          simp [inboxDeliveryLabels, hCrHeadX]
        exact inbox_delivery_label_precedes_observation W.toLinks hMem
      have hFwdMem : d_fwd ∈
          inboxDeliveryLabels W.toLinks r x (max (d_fwd + 1) (orig.epoch.installation + 1)) :=
        later_delivery_pending_after_initiate_head W.toLinks run hReqDelLtFwd hInstHeadX
          hRecvFwd (by rw [W.target_reverse, hSrcPort])
      have hMaxLeCr : max (d_fwd + 1) (orig.epoch.installation + 1) ≤ orig_cr.receivedAt := by
        have hInstLtSrep : orig.epoch.installation < s_rep := by
          have h := orig.epoch.beforeReport; rwa [hSendEq] at h
        omega
      have hFwdServiced : ∃ j_fwd, orig.epoch.installation + 1 ≤ j_fwd ∧ j_fwd < st ∧
          ∃ u_f rest_f, r.events.get? j_fwd = some (.internal x (), u_f) ∧
            inboxDeliveryLabels W.toLinks r x j_fwd = d_fwd :: rest_f := by
        rcases label_waits_or_serviced W.toLinks hMaxLeCr hFwdMem with hPres | ⟨j_f, h1, h2, u_f, rest_f, hEvF, hHdF⟩
        · obtain ⟨j_f, h1, h2, u_f, rest_f, hEvF, hHdF⟩ :=
            pending_label_serviced_after_delivery W.toLinks hPres hOrigCrRecv
              (by rw [W.target_reverse, hSrcPort]) hCrRecvLtSt
              (show inboxDeliveryLabels W.toLinks r x st = orig_cr.receivedAt :: orig_cr.labels.map Prod.fst by
                simp [inboxDeliveryLabels, hCrHeadX])
          exact ⟨j_f, by omega, h2, u_f, rest_f, hEvF, hHdF⟩
        · exact ⟨j_f, by omega, by omega, u_f, rest_f, hEvF, hHdF⟩
      obtain ⟨j_fwd, hj1, hj2, u_f, rest_f, hEvF, hHdF⟩ := hFwdServiced
      obtain ⟨tl_f, hInF⟩ := label_head_is_delivered_pair run hRecvFwd hHdF
      exact hNoInstInstSt j_fwd hj1 hj2 u_f (W.reverse (W.reverse et.port)) l_iy f_iy m_iy tl_f hEvF hInF
    -- 5. Combine `NoInstallation r y orig.epoch.requestSend a_bh` and `hNoInstY` to get `(l, f)` at `(y, st_y)`.
    have hNoInstReqJy : NoInstallation r y orig.epoch.requestSend st_y := by
      intro z hz1 hz2
      by_cases hzEq : z = orig.epoch.requestSend
      · intro u q l' f' m' tl' hEvZ _
        rw [hzEq] at hEvZ; rw [hReqSend] at hEvZ; cases hEvZ
      · by_cases hzLt : z < a_bh
        · exact hNoInstReqA z (by omega) hzLt
        · exact hNoInstY z (by omega) hz2
    have hReqLtA : orig.epoch.requestSend < a_bh := orig.before
    have hMetaReqJy := metadata_preserved_without_installation run (by omega : orig.epoch.requestSend ≤ st_y) hNoInstReqJy
    have hLevJy : (r.stateAt st_y (.inl y)).level = l := hMetaReqJy.2.1.trans hLevReq
    have hCoreJy : (r.stateAt st_y (.inl y)).core = some f := hMetaReqJy.1.trans hCoreReq
    have hPostJy : r.stateAt (st_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
    have hInOutJy : (W.reverse et.port, Packet.changeRoot) ∈ (u_y (.inl y)).outbox :=
      hPostJy ▸ hWinY (st_y + 1) (Nat.lt_succ_self st_y) hjyLtScr
    exact ⟨y, st_y, by omega, ⟨u_y, p_y, m_y, tl_y, hEvY, hHdY, hTrigY, hLevJy, hCoreJy⟩,
      W.reverse et.port, W.source_reverse et.port, by rw [W.target_reverse, hSrcPort], hInOutJy⟩
  · left
    exact ⟨et.port, v, et.postState, et.tail, et.event, hRep ▸ et.head, hPar, hNotS, hImp⟩

/-- A forward chain of `EpochTrigger r l f` events starting at a
`WinningParentReportAt` and stepping along staged `.changeRoot` packets. -/
private inductive TriggerChain
    (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (j l f : Nat) : Node → Nat → Prop where
  | root {u st} (hstLt : st < j) (et : EpochTrigger r l f u st)
      (hWin : WinningParentReportAt r u st) : TriggerChain W r j l f u st
  | step {y st_y x st_x e} (hPrev : TriggerChain W r j l f y st_y)
      (hstLt : st_x < j) (hLt : st_y < st_x)
      (et_y : EpochTrigger r l f y st_y) (et_x : EpochTrigger r l f x st_x)
      (hSrc : W.source e = y) (hTgt : W.target e = x)
      (hOut : (e, Packet.changeRoot) ∈ (et_y.postState (.inl y)).outbox) :
      TriggerChain W r j l f x st_x

/-- Every `EpochTrigger r l f x st` with `st < j ≤ a` belongs to a
`TriggerChain W r j l f x st`. -/
private theorem epochTrigger_has_chain
    (run : r.IsExecution (network W.toLinks)) {a j l f}
    (hjLe : j ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k) :
    ∀ st x, st < j → EpochTrigger r l f x st → TriggerChain W r j l f x st := by
  intro st
  induction st using Nat.strong_induction_on with
  | ind st ih =>
    intro x hstLt et
    rcases epochTrigger_backward_step run hjLe hstLt hEarlier hCRPar et with
      hWin | ⟨y, st_y, hLt, et_y, e, hSrc, hTgt, hOut⟩
    · exact .root hstLt et hWin
    · exact .step (ih st_y hLt y (by omega) et_y) hstLt hLt et_y et hSrc hTgt hOut

/-- Under `distinct`, `onePort`, `WaveBoundaryCertificate < a`, acyclic
`BranchGraph`, `NoDoubleTriggerAt (< j)`, `ChangeRootFromParentAt (< j)`, and
`FreshWinningPeerReportAt (< j)` (`j ≤ a`), for any positive level `l > 0` and
core `f`, at most one physical `(e, .connect l)` send with sender core `some f`
can occur before `j`. -/
theorem wave_boundary_at_most_one_connect_per_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l f s1 s2 e1 e2 t1 t2}
    (hjLe : j ≤ a) (hs1Lt : s1 < j) (hs2Lt : s2 < j) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFresh : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hSend1 : r.events.get? s1 = some (.send e1 (.connect l), t1))
    (hSend2 : r.events.get? s2 = some (.send e2 (.connect l), t2))
    (hCore1 : (r.stateAt s1 (.inl (W.source e1))).core = some f)
    (hCore2 : (r.stateAt s2 (.inl (W.source e2))).core = some f) :
    s1 = s2 ∧ e1 = e2 := by
  obtain ⟨st1, hst1LtS, et1, hOut1⟩ := sent_connect_has_epochTrigger run hlPos hSend1 hCore1
  obtain ⟨st2, hst2LtS, et2, hOut2⟩ := sent_connect_has_epochTrigger run hlPos hSend2 hCore2
  have hCh1 := epochTrigger_has_chain run hjLe hEarlier hCRPar st1 (W.source e1) (by omega) et1
  have hCh2 := epochTrigger_has_chain run hjLe hEarlier hCRPar st2 (W.source e2) (by omega) et2
  -- Prove that two `TriggerChain`s at `(l, f)` cannot diverge: one must be a prefix of the other!
  -- Even simpler: every `TriggerChain` has a unique next step (or terminates at a `.connect l` outbox),
  -- so convert `TriggerChain` into its list of `(Node, Nat)` nodes and induct on the lists!
  have hToList : ∀ {u st}, TriggerChain W r j l f u st →
      ∃ L : List (Node × Nat),
        ∃ u0 st0, L.head? = some (u0, st0) ∧ st0 < j ∧
          Nonempty (EpochTrigger r l f u0 st0) ∧ WinningParentReportAt r u0 st0 ∧
          L.getLast? = some (u, st) ∧
          (∀ idx, idx + 1 < L.length →
            ∃ u1 st1 u2 st2 e,
              L[idx]? = some (u1, st1) ∧ L[idx + 1]? = some (u2, st2) ∧
              st1 < j ∧ st2 < j ∧
              ∃ (et1 : EpochTrigger r l f u1 st1) (_ : EpochTrigger r l f u2 st2),
                W.source e = u1 ∧ W.target e = u2 ∧
                (e, Packet.changeRoot) ∈ (et1.postState (.inl u1)).outbox) := by
    intro u st hCh
    induction hCh with
    | @root u st hstLt et hWin =>
      refine ⟨[(u, st)], u, st, rfl, hstLt, ⟨et⟩, hWin, rfl, ?_⟩
      intro idx hLt; simp at hLt
    | @step y st_y x st_x e _ hstLt hLt et_y et_x hSrc hTgt hOut ih =>
      obtain ⟨L, u0, st0, hHd, hSt0Lt, hEt0, hWin0, hLast, hAdj⟩ := ih
      have hLNe : L ≠ [] := by intro h; rw [h] at hHd; cases hHd
      refine ⟨L ++ [(x, st_x)], u0, st0, ?_, hSt0Lt, hEt0, hWin0, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hLNe]; exact hHd
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · intro idx hIdxLt
        rw [List.length_append, List.length_singleton] at hIdxLt
        by_cases hIn : idx + 1 < L.length
        · obtain ⟨u1, st1, u2, st2, e', h1, h2, hs1, hs2, et1', et2', hS', hT', hO'⟩ := hAdj idx hIn
          refine ⟨u1, st1, u2, st2, e', ?_, ?_, hs1, hs2, et1', et2', hS', hT', hO'⟩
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
          have hStyLt : st_y < j := by omega
          exact ⟨y, st_y, x, st_x, e, hPrevElem, hNextElem, hStyLt, hstLt, et_y, et_x, hSrc, hTgt, hOut⟩
  obtain ⟨L1, u0, st0, hHd1, hSt0Lt, ⟨et0⟩, hWin0, hLast1, hAdj1⟩ := hToList hCh1
  obtain ⟨L2, v0, tt0, hHd2, hTt0Lt, ⟨etv0⟩, hWinv0, hLast2, hAdj2⟩ := hToList hCh2
  have hHeadMatch : u0 = v0 ∧ st0 = tt0 :=
    wave_boundary_at_most_one_winning_report_per_core run distinct onePort
      (by omega : st0 < a) (by omega : tt0 < a) hEarlier forestA
      (hFresh st0 hSt0Lt) (hFresh tt0 hTt0Lt)
      hWin0 hWinv0 et0.levelEq etv0.levelEq et0.coreEq etv0.coreEq
  have hPrefixEq : ∀ k, k < L1.length → k < L2.length → L1[k]? = L2[k]? := by
    intro k
    induction k with
    | zero =>
      intro h1 h2
      rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?, hHd1, hHd2, hHeadMatch.1, hHeadMatch.2]
    | succ k ih =>
      intro h1 h2
      have hPrev := ih (by omega) (by omega)
      obtain ⟨u1, s1', u2, s2', e1', h1k, h1s, hs1', hs2', et1', et2', hS1', hT1', hO1'⟩ := hAdj1 k h1
      obtain ⟨v1, t1', v2, t2', e2', h2k, h2s, ht1', ht2', et3', et4', hS2', hT2', hO2'⟩ := hAdj2 k h2
      rw [h1k, h2k] at hPrev
      injection hPrev with hPair; injection hPair with huEq hsEq
      subst huEq; subst hsEq
      have hPostEq : et1'.postState = et3'.postState := by
        have h := et1'.event.symm.trans et3'.event
        injection h with hP; injection hP with _ hPost
      rw [hPostEq] at hO1'
      have hEEq : e1' = e2' := (epochTrigger_outbox_unique run et3' hO1' hO2').1
      have hU2Eq : u2 = v2 := by rw [← hT1', hEEq, hT2']
      subst hU2Eq
      have hSt2Eq : s2' = t2' :=
        epochTrigger_unique_at_node run hjLe hs2' ht2' hEarlier hNoDouble et2' et4'
      rw [h1s, h2s, hSt2Eq]
  have hL1Pos : 0 < L1.length := by
    cases L1 with | nil => simp at hHd1 | cons _ _ => simp
  have hL2Pos : 0 < L2.length := by
    cases L2 with | nil => simp at hHd2 | cons _ _ => simp
  have hLenEq : L1.length = L2.length := by
    rcases lt_trichotomy L1.length L2.length with hLt | hEq | hGt
    · exfalso
      have hAtEnd := hPrefixEq (L1.length - 1) (by omega) (by omega)
      have hLast1' : L1[L1.length - 1]? = some (W.source e1, st1) := by
        rw [← List.getLast?_eq_getElem?]; exact hLast1
      obtain ⟨v1, t1', _, _, e2', h2k, _, _, _, et3', _, _, _, hO2'⟩ := hAdj2 (L1.length - 1) (by omega)
      rw [hLast1', h2k] at hAtEnd
      injection hAtEnd with hPair; injection hPair with huEq hsEq
      subst huEq; subst hsEq
      have hPostEq : et3'.postState = et1.postState := by
        have h := et3'.event.symm.trans et1.event
        injection h with hP; injection hP with _ hPost
      rw [hPostEq] at hO2'
      have hPktEq := (epochTrigger_outbox_unique run et1 hOut1 hO2').2
      cases hPktEq
    · exact hEq
    · exfalso
      have hAtEnd := hPrefixEq (L2.length - 1) (by omega) (by omega)
      have hLast2' : L2[L2.length - 1]? = some (W.source e2, st2) := by
        rw [← List.getLast?_eq_getElem?]; exact hLast2
      obtain ⟨u1, s1', _, _, e1', h1k, _, _, _, et1', _, _, _, hO1'⟩ := hAdj1 (L2.length - 1) (by omega)
      rw [hLast2', h1k] at hAtEnd
      injection hAtEnd with hPair; injection hPair with huEq hsEq
      subst huEq; subst hsEq
      have hPostEq : et1'.postState = et2.postState := by
        have h := et1'.event.symm.trans et2.event
        injection h with hP; injection hP with _ hPost
      rw [hPostEq] at hO1'
      have hPktEq := (epochTrigger_outbox_unique run et2 hOut2 hO1').2
      cases hPktEq
  have hLastEq : some (W.source e1, st1) = some (W.source e2, st2) := by
    rw [← hLast1, ← hLast2, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, hLenEq]
    exact hPrefixEq (L2.length - 1) (by omega) (by omega)
  injection hLastEq with hPair; injection hPair with hSrcEq hStEq
  have hPostEq : et1.postState = et2.postState := by
    have h := (congrArg r.events.get? hStEq).symm.trans et1.event
    rw [et2.event] at h
    injection h with hP; injection hP with _ hPost; exact hPost.symm
  have hOut1' : (e1, Packet.connect l) ∈ (et2.postState (.inl (W.source e2))).outbox := by
    have hCast : et1.postState (.inl (W.source e1)) = et2.postState (.inl (W.source e2)) := by
      rw [hPostEq, hSrcEq]
    exact hCast ▸ hOut1
  have hEEq : e1 = e2 := (epochTrigger_outbox_unique run et2 hOut1' hOut2).1
  subst hEEq
  exact ⟨connect_send_index_unique run hSend1 hSend2, rfl⟩


end DistributedAlgorithms.GHS.Protocol


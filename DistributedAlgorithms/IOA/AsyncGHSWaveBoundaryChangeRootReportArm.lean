import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryDoubleWinning
import DistributedAlgorithms.IOA.AsyncGHSBasicAcceptQuietTag
import DistributedAlgorithms.IOA.AsyncGHSBranchPromotion

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Helper: if `y` has `(r.stateAt k (.inl y)).testing = some e` for all
`lo ≤ k ≤ hi` (`hi < a`), then under `∀ b < a, WaveBoundaryCertificate W r b`,
`NoInstallation r y lo hi` holds. -/
private theorem no_installation_of_live_slot
    (run : r.IsExecution (network W.toLinks)) {a lo hi y e}
    (hhiLt : hi < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSrc : W.source e = y)
    (hLive : ∀ k, lo ≤ k → k ≤ hi → (r.stateAt k (.inl y)).testing = some e) :
    NoInstallation r y lo hi := by
  intro k hk1 hk2 u q l f mode tail hEv hHead
  cases mode with
  | searching =>
    have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
    have hBefore := (hEarlier k (by omega)).ext.boundary.counts
    have hAfter : ProbeMessageInvariant W.toLinks u := hPost ▸ (hEarlier (k + 1) (by omega)).ext.boundary.counts
    exact (searching_initiate_preserves_iff_no_owned_slot W.toLinks run hEv hHead hBefore).1
      hAfter e hSrc (hLive k hk1 hk2.le)
  | settled =>
    have hq := (hEarlier k (by omega)).ext.quietWave y q l f u tail hEv hHead
    have hL := hLive k hk1 hk2.le
    rw [hL] at hq
    exact absurd hq.1 (by simp)

/-- Helper: any step changing `i.parent` to `some p` is an `.internal i ()`
servicing `(p, .initiate l f mode) :: tail`. -/
private theorem parent_change_is_initiate_local
    (run : r.IsExecution (network W.toLinks)) {n i p}
    (hOld : (r.stateAt n (.inl i)).parent ≠ some p)
    (hNew : (r.stateAt (n + 1) (.inl i)).parent = some p) :
    ∃ u l f mode tail, r.events.get? n = some (.internal i (), u) ∧
      (r.stateAt n (.inl i)).inbox = (p, .initiate l f mode) :: tail := by
  by_contra hNo
  have hNoInst : ∀ k, n ≤ k → k < n + 1 → ∀ t q l f mode tail,
      r.events.get? k = some (.internal i (), t) →
      (r.stateAt k (.inl i)).inbox ≠ (q, .initiate l f mode) :: tail := by
    intro k hk1 hk2 t q l f mode tail hEv hHead
    have hkn : k = n := by omega
    subst k
    by_cases hqp : q = p
    · subst hqp; exact hNo ⟨t, l, f, mode, tail, hEv, hHead⟩
    · have hPost : r.stateAt (n + 1) = t := by simp only [Path.stateAt, hEv]
      have hParQ : (r.stateAt (n + 1) (.inl i)).parent = some q := by
        rw [hPost, service_head_effect run.2 hEv hHead]
        simp only [dispatch, receiveInitiate]
        cases mode with
        | searching =>
          simp only [↓reduceIte]; unfold probe
          cases least _ _ with
          | none => unfold relayReport; split; · split <;> rfl
                    · rfl
          | some _ => rfl
        | settled => simp only [reduceCtorEq, ↓reduceIte]
      exact hqp (Option.some.inj (hParQ.symm.trans hNew))
  have hEq := (metadata_preserved_without_installation run (Nat.le_succ n) hNoInst).2.2
  exact hOld (hEq.symm.trans hNew)

/-- Helper: under `onePort` and `∀ b < a, WaveBoundaryCertificate W r b`, a
physical `(e, .changeRoot)` send at `s_cr < a` staged at `j_y < s_cr` cannot
come from an `.accept` best-hop origin at `a_bh < j_y` (with `e` unrejected
through `a_bh`) combined with lower-level absorption on `e` at `c_mark < j_y`. -/
private theorem accept_origin_with_absorption_impossible
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a s_cr j_y a_bh c_mark e l_c u_a tail_a u_c tl_c}
    (hcrLt : s_cr < a) (hjyLt : j_y < s_cr) (habhLt : a_bh < j_y) (hcLt : c_mark < j_y)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hNoInstAB : NoInstallation r (W.source e) a_bh j_y)
    (hNoInstCJ : NoInstallation r (W.source e) c_mark j_y)
    (hEvA : r.events.get? a_bh = some (.internal (W.source e) (), u_a))
    (hHeadA : (r.stateAt a_bh (.inl (W.source e))).inbox = (e, .accept) :: tail_a)
    (hUnrejA : ∀ k ≤ a_bh, (r.stateAt k (.inl (W.source e))).status e ≠ .rejected)
    (hEvC : r.events.get? c_mark = some (.internal (W.source e) (), u_c))
    (hHeadC : (r.stateAt c_mark (.inl (W.source e))).inbox = (e, .connect l_c) :: tl_c)
    (hNotBrC : (r.stateAt c_mark (.inl (W.source e))).status e ≠ .branch)
    (hLowC : l_c < (r.stateAt c_mark (.inl (W.source e))).level) : False := by
  classical
  set y := W.source e
  set i := W.target e
  have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
    fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
  have hMono : ∀ {m1 m2} (x : Node), m1 ≤ m2 → m2 < a →
      (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
    intro m1 m2 x h12 h2a
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) x)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  -- At `a_bh`, `e` is unrejected through `a_bh`, yielding a live `AcceptExchange`.
  have hMemA : (e, Packet.accept) ∈ (r.stateAt a_bh (.inl y)).inbox := hHeadA ▸ List.mem_cons_self ..
  obtain ⟨x, _, hLiveX, hFifoX⟩ := buffered_unrejected_accept_has_live_exchange run hMemA hUnrejA
    (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
  have hxTimes : x.testSend < x.replyService ∧ x.replyService < x.acceptSend ∧
      x.acceptSend < x.acceptDelivery ∧ x.acceptDelivery < a_bh :=
    ⟨x.timeTest.trans x.timeReply, x.timeSend, x.timeDelivery, x.timeBuffered⟩
  have hNoInstXA : NoInstallation r y x.testSend a_bh :=
    no_installation_of_live_slot run (by omega : a_bh < a) hEarlier rfl hLiveX
  -- Therefore `level` and `core` of `y` are constant across `[x.testSend, a_bh]`, `[c_mark, j_y]`, and `[a_bh, j_y]`.
  have hEqXA : (r.stateAt a_bh (.inl y)).level = x.testLevel ∧
      (r.stateAt a_bh (.inl y)).core = x.testCore := by
    by_contra hNe
    have hChg : (r.stateAt a_bh (.inl y)).level ≠ x.testLevel ∨
        (r.stateAt a_bh (.inl y)).core ≠ x.testCore := by
      by_cases hl : (r.stateAt a_bh (.inl y)).level = x.testLevel
      · exact Or.inr (fun hc => hNe ⟨hl, hc⟩)
      · exact Or.inl hl
    obtain ⟨k, hlo, hhi, u, q, l, f, mode, tail, ev, head⟩ := x.tag_change_requires_installation run hChg
    exact hNoInstXA k hlo hhi u q l f mode tail ev head
  have hMetaAB := metadata_preserved_without_installation run habhLt.le hNoInstAB
  have hMetaCJ := metadata_preserved_without_installation run hcLt.le hNoInstCJ
  have hLevCEq : (r.stateAt c_mark (.inl y)).level = x.testLevel := by
    rw [← hMetaCJ.2.1, hMetaAB.2.1, hEqXA.1]
  have hCoreCEq : (r.stateAt c_mark (.inl y)).core = x.testCore := by
    rw [← hMetaCJ.1, hMetaAB.1, hEqXA.2]
  -- `i` sent `(W.reverse e, .connect l_c)` at `s_ci < c_mark` with `level(s_ci, i) = l_c < x.testLevel ≤ level(x.replyService, i)`.
  obtain ⟨_, s_ci, hsciLt, u_ci, hSendCi, hLevSci, hBrSci⟩ :=
    inbox_connect_has_level_witness run (hHeadC ▸ List.mem_cons_self ..)
  have hWakeLevRep : (wake (W.incident i) W.weight
      {r.stateAt x.replyService (.inl i) with inbox := x.replyTail}).level =
      (r.stateAt x.replyService (.inl i)).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run x.replyService i
        (sleeping_core_invariant.stateAt run x.replyService i hAsl))
  have hWakeCoreRep : (wake (W.incident i) W.weight
      {r.stateAt x.replyService (.inl i) with inbox := x.replyTail}).core =
      (r.stateAt x.replyService (.inl i)).core := by
    unfold wake; split; · cases least _ _ <;> rfl
    · rfl
  have hReplyReady : x.testLevel ≤ (r.stateAt x.replyService (.inl i)).level :=
    hWakeLevRep ▸ x.replyReady
  have hReplyForeign : (r.stateAt x.replyService (.inl i)).core ≠ x.testCore :=
    Ne.symm (hWakeCoreRep ▸ x.replyForeign)
  have hLevSci' : (r.stateAt s_ci (.inl i)).level = l_c := hLevSci
  have hsciLtReply : s_ci < x.replyService := by
    by_contra hGe
    have hMon := hMono i (by omega : x.replyService ≤ s_ci) (by omega : s_ci < a)
    omega
  -- Take the LAST installation `inst_up` at `i` in `[s_ci, x.replyService)`.
  have hExUp : ∃ d, d < x.replyService - s_ci ∧
      ∃ u_u q_u l_u f_u mode_u tl_u,
        r.events.get? (x.replyService - 1 - d) = some (.internal i (), u_u) ∧
        (r.stateAt (x.replyService - 1 - d) (.inl i)).inbox = (q_u, .initiate l_u f_u mode_u) :: tl_u := by
    by_contra hNone
    have hNoUp : NoInstallation r i s_ci x.replyService := by
      intro k hk1 hk2 u_k q_k l_k f_k mode_k tl_k hEvK hHeadK
      exact hNone ⟨x.replyService - 1 - k, by omega, u_k, q_k, l_k, f_k, mode_k, tl_k,
        by rwa [show x.replyService - 1 - (x.replyService - 1 - k) = k by omega],
        by rwa [show x.replyService - 1 - (x.replyService - 1 - k) = k by omega]⟩
    have hMetaI := (metadata_preserved_without_installation run hsciLtReply.le hNoUp).2.1
    omega
  let dUp := Nat.find hExUp
  have hdUpSpec := Nat.find_spec hExUp
  let inst_up := x.replyService - 1 - dUp
  obtain ⟨u_u, q_u, l_u, f_u, mode_u, tl_u, hEvU, hHeadU⟩ := hdUpSpec.2
  have hNoInstAfterUp : NoInstallation r i (inst_up + 1) x.replyService := by
    intro k hk1 hk2 u_k q_k l_k f_k mode_k tl_k hEvK hHeadK
    exact Nat.find_min hExUp (by omega : x.replyService - 1 - k < dUp)
      ⟨by omega, u_k, q_k, l_k, f_k, mode_k, tl_k,
        by rwa [show x.replyService - 1 - (x.replyService - 1 - k) = k by omega],
        by rwa [show x.replyService - 1 - (x.replyService - 1 - k) = k by omega]⟩
  have hPostU : r.stateAt (inst_up + 1) = u_u := by dsimp only [Path.stateAt]; rw [hEvU]
  have hLevU1 : (r.stateAt (inst_up + 1) (.inl i)).level = l_u := by
    rw [hPostU, service_head_effect run.2 hEvU hHeadU]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have hCoreU1 : (r.stateAt (inst_up + 1) (.inl i)).core = some f_u := by
    rw [hPostU, service_head_effect run.2 hEvU hHeadU]
    simp only [dispatch, receiveInitiate]
    cases mode_u with
    | searching =>
      simp only [↓reduceIte]; unfold probe
      cases least _ _ with
      | none => unfold relayReport; split; · split <;> rfl
                · rfl
      | some _ => rfl
    | settled => simp only [reduceCtorEq, ↓reduceIte]
  have hMetaUp := metadata_preserved_without_installation run (by omega : inst_up + 1 ≤ x.replyService) hNoInstAfterUp
  have hLuGe : x.testLevel ≤ l_u := by omega
  have hFuNe : some f_u ≠ x.testCore := by rw [← hCoreU1, ← hMetaUp.1]; exact hReplyForeign
  have hBrUp : (r.stateAt inst_up (.inl i)).status (W.reverse e) = .branch :=
    branch_persists run.2 (by omega : s_ci ≤ inst_up) hBrSci
  -- Split on whether `q_u = W.reverse e` or `q_u ≠ W.reverse e`.
  by_cases hqu : q_u = W.reverse e
  · -- `inst_up` installed `(W.reverse e, .initiate l_u f_u mode_u)` sent by `y` on `e` at `s_u < inst_up < x.replyService < a_bh`!
    subst hqu
    obtain ⟨_, d_u, hduLt, _, hRecvU⟩ := inbox_packet_has_receive run inst_up (hHeadU ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hRecvU
    obtain ⟨s_u, hsuLt, u_su, hSendSu, _⟩ := receive_has_wire_occurrence run hRecvU
    -- At `s_u < a_bh`, `y` sent `(e, .initiate l_u f_u mode_u)`, so `status(s_u, y) e ≠ .basic` (`sent_initiate_uses_nonbasic_port`).
    have hNonBasicSu : (r.stateAt s_u (.inl y)).status e ≠ .basic :=
      sent_initiate_uses_nonbasic_port run hSendSu
    -- Since `e` is unrejected through `a_bh` (`hUnrejA`), `status(s_u, y) e = .branch`!
    have hBrSu : (r.stateAt s_u (.inl y)).status e = .branch := by
      cases hSt : (r.stateAt s_u (.inl y)).status e with
      | basic => exact (hNonBasicSu hSt).elim
      | branch => rfl
      | rejected => exact (hUnrejA s_u (by omega) hSt).elim
    -- Since `status(c_mark, y) e ≠ .branch`, we must have `c_mark < s_u`!
    have hcLtSu : c_mark < s_u := by
      by_contra hGe
      exact hNotBrC (branch_persists run.2 (by omega : s_u ≤ c_mark) hBrSu)
    -- Classify `s_u` via `sent_initiate_handler_cases`: `c_u < s_u < a_bh`!
    obtain ⟨c_u, hcuLt, u_cu, hEvCu, hWinCu, hCauseCu⟩ := sent_initiate_handler_cases run hSendSu
    rcases hCauseCu with ⟨_, q_cu, tl_cu, _, hHeadCu⟩ | ⟨tag_u, tl_cu, hHeadCu, hCompCu, hAbsOrAnnU⟩
    · -- `forward` at `c_u`: cannot be in `[c_mark, j_y)` by `hNoInstCJ`, and cannot be `< c_mark` (since `c_mark` cannot fire while `outbox ≠ []` on `(c_u, s_u]`)!
      have hcuGe : c_mark ≤ c_u := by
        by_contra hLt
        have hStepC := run.2 c_mark _ u_c hEvC
        have hLocalC : localStep W.toLinks y (r.stateAt c_mark (.inl y))
            (.internal y ()) (u_c (.inl y)) := by
          have hP := hStepC.2 (.inl y)
          unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hInOut := hWinCu c_mark (by omega) (by omega)
        rw [hLocalC.2.2.2.2.1] at hInOut; cases hInOut
      exact hNoInstCJ c_u hcuGe (by omega) u_cu q_cu l_u f_u mode_u tl_cu hEvCu hHeadCu
    · -- `absorb`/`announce` at `c_u`: by `completed_connect_index_unique`, `c_u = c_mark`!
      have hCompC : CompletedConnect (W.incident y) W.weight
          {r.stateAt c_mark (.inl y) with inbox := tl_c} e l_c := by
        left
        have hWakeLevC : (wake (W.incident y) W.weight {r.stateAt c_mark (.inl y) with inbox := tl_c}).level =
            (r.stateAt c_mark (.inl y)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run c_mark y (sleeping_core_invariant.stateAt run c_mark y hAsl))
        rwa [hWakeLevC]
      have hcuEq : c_u = c_mark := completed_connect_index_unique run hEvCu hHeadCu hCompCu hEvC hHeadC hCompC
      subst c_u
      -- At `c_mark`, `receiveConnect` takes the `l_c < level` branch with `core = x.testCore`, so `some f_u = x.testCore`!
      have hPostC : r.stateAt (c_mark + 1) = u_c := by simp only [Path.stateAt, hEvC]
      have hInOutC1 : (e, Packet.initiate l_u f_u mode_u) ∈ (u_c (.inl y)).outbox :=
        hPostC ▸ hWinCu (c_mark + 1) (Nat.lt_succ_self c_mark) hcLtSu
      have hStepC := run.2 c_mark _ u_c hEvC
      have hLocalC : localStep W.toLinks y (r.stateAt c_mark (.inl y))
          (.internal y ()) (u_c (.inl y)) := by
        have hP := hStepC.2 (.inl y)
        unfold Participates at hP; split at hP
        · rename_i hAbs
          simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
        · exact hP
      have hOutEmptyC : (r.stateAt c_mark (.inl y)).outbox = [] := hLocalC.2.2.2.2.1
      have hWakeLevC : (wake (W.incident y) W.weight {r.stateAt c_mark (.inl y) with inbox := tl_c}).level =
          (r.stateAt c_mark (.inl y)).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run c_mark y (sleeping_core_invariant.stateAt run c_mark y hAsl))
      have hWakeCoreC : (wake (W.incident y) W.weight {r.stateAt c_mark (.inl y) with inbox := tl_c}).core = x.testCore := by
        unfold wake; split
        · cases least _ _ <;> exact hCoreCEq
        · exact hCoreCEq
      have hWakeNoInit : ∀ p l f m, (p, Packet.initiate l f m) ∉
          (wake (W.incident y) W.weight {r.stateAt c_mark (.inl y) with inbox := tl_c}).outbox := by
        intro p l f m hMem
        unfold wake at hMem; split at hMem
        · cases hL : least _ _ with
          | none => rw [hL] at hMem; simp [hOutEmptyC] at hMem
          | some _ => rw [hL] at hMem; simp [emit, select, hOutEmptyC] at hMem
        · simp [hOutEmptyC] at hMem
      set wC := wake (W.incident y) W.weight {r.stateAt c_mark (.inl y) with inbox := tl_c}
      rw [service_head_effect run.2 hEvC hHeadC] at hInOutC1
      simp only [dispatch, receiveConnect] at hInOutC1
      change (e, Packet.initiate l_u f_u mode_u) ∈ (if l_c < wC.level then
        match wC.core with
        | none => select wC e
        | some f => if wC.phase = .searching then
            emit {select wC e with reportsDue := wC.reportsDue + 1} e (.initiate wC.level f .searching)
          else emit (select wC e) e (.initiate wC.level f .settled)
        else if wC.status e = .basic then defer wC e (.connect l_c)
        else emit wC e (.initiate (wC.level + 1) (W.weight e) .searching)).outbox at hInOutC1
      rw [hWakeLevC, hWakeCoreC] at hInOutC1
      simp only [hLowC, ↓reduceIte] at hInOutC1
      cases hTC : x.testCore with
      | none =>
        rw [hTC] at hInOutC1
        exact hWakeNoInit e l_u f_u mode_u hInOutC1
      | some f_t =>
        rw [hTC] at hInOutC1
        by_cases hPhC : wC.phase = .searching
        · simp only [hPhC, ↓reduceIte, emit, select] at hInOutC1
          rw [List.mem_append, List.mem_singleton] at hInOutC1
          rcases hInOutC1 with hOld | hNew
          · exact hWakeNoInit e l_u f_u mode_u hOld
          · injection hNew with _ hPkt; injection hPkt with _ hFEq _
            exact hFuNe (by rw [hFEq, hTC])
        · simp only [hPhC, ↓reduceIte, emit, select] at hInOutC1
          rw [List.mem_append, List.mem_singleton] at hInOutC1
          rcases hInOutC1 with hOld | hNew
          · exact hWakeNoInit e l_u f_u mode_u hOld
          · injection hNew with _ hPkt; injection hPkt with _ hFEq _
            exact hFuNe (by rw [hFEq, hTC])
  · -- `q_u ≠ W.reverse e`: `i` forwards `(W.reverse e, .initiate l_u f_u mode_u)` onto `W.reverse e` at `inst_up < x.replyService < x.acceptSend`!
    have hStagedU : (W.reverse e, Packet.initiate l_u f_u mode_u) ∈ (r.stateAt (inst_up + 1) (.inl i)).outbox := by
      rw [hPostU, service_head_effect run.2 hEvU hHeadU]
      have hInc : W.reverse e ∈ W.incident i :=
        (W.incident_exact i (W.reverse e)).2 (W.source_reverse e)
      have hInCh : (W.reverse e, Packet.initiate l_u f_u mode_u) ∈
          ((W.incident i).filter fun d =>
            d != q_u && (r.stateAt inst_up (.inl i)).status d == .branch).map
            (fun d => (d, Packet.initiate l_u f_u mode_u)) := by
        rw [List.mem_map]; refine ⟨W.reverse e, ?_, rfl⟩
        rw [List.mem_filter]; exact ⟨hInc, by simp [Ne.symm hqu, hBrUp]⟩
      have hProbeSub : ∀ (s : State Port) (z : Port × Packet), z ∈ s.outbox →
          z ∈ (probe (W.incident i) W.weight s).outbox := by
        intro s z hz; unfold probe
        cases least _ _ with
        | none =>
          unfold relayReport
          by_cases hC : s.reportsDue = 0
          · simp only [hC, and_self, ↓reduceIte]
            cases s.parent with | none => exact hz | some _ => exact List.mem_append_left _ hz
          · simp only [hC, false_and, ↓reduceIte]; exact hz
        | some _ => exact List.mem_append_left _ hz
      simp only [dispatch, receiveInitiate]
      cases mode_u with
      | searching => simp only [↓reduceIte]; exact hProbeSub _ _ (List.mem_append_right _ hInCh)
      | settled => simp only [reduceCtorEq, ↓reduceIte]; exact List.mem_append_right _ hInCh
    -- Since `x.replyService` is `.internal i ()`, `i.outbox = []` at `x.replyService`, so `i` physically sent `(W.reverse e, .initiate l_u f_u mode_u)` at `s_fwd < x.replyService < x.acceptSend`!
    have hStepRep := run.2 x.replyService _ x.afterReply x.replyEvent
    have hLocalRep : localStep W.toLinks i (r.stateAt x.replyService (.inl i))
        (.internal i ()) (x.afterReply (.inl i)) := by
      have hP := hStepRep.2 (.inl i)
      unfold Participates at hP; split at hP
      · rename_i hAbs
        simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process, i] at hAbs
      · exact hP
    have hNotInRep : (W.reverse e, Packet.initiate l_u f_u mode_u) ∉ (r.stateAt x.replyService (.inl i)).outbox := by
      rw [hLocalRep.2.2.2.2.1]; simp
    obtain ⟨s_fwd, hsFwdGe, hsFwdLt, u_fwd, hSendFwd⟩ :=
      outgoing_disappearance_has_send run (by omega : inst_up + 1 ≤ x.replyService) hStagedU hNotInRep
    have hSendFwd' : r.events.get? s_fwd = some (.send (W.reverse e) (.initiate l_u f_u mode_u), u_fwd) := hSendFwd
    -- By `hFifoX`, `s_fwd < x.acceptSend` implies `d_fwd < x.acceptDelivery < a_bh`!
    obtain ⟨d_fwd, hdFwdGt, hdFwdLt, u_dfwd, hRecvFwd⟩ :=
      hFifoX s_fwd (hsFwdLt.trans x.timeSend) (.initiate l_u f_u mode_u) u_fwd hSendFwd'
    -- Compare `d_acc` (head of `y.inbox` at `a_bh`) with `x.acceptDelivery` to get `d_fwd < d_acc`.
    obtain ⟨d_acc, hdAccLt, accLabels, v_acc, hOccA, hRecvAcc⟩ :=
      inbox_head_occurrence_has_delivery W.toLinks run hHeadA
    have hdFwdLtDacc : d_fwd < d_acc := by
      by_cases hLe : x.acceptDelivery ≤ d_acc
      · omega
      · -- If `d_acc < x.acceptDelivery`, both `d_acc` and `x.acceptDelivery` are in `inboxOccurrences` at `x.acceptDelivery + 1`,
        -- giving ≥ 2 `.accept` packets in `y.inbox` on `e`, contradicting `ProbeMessageInvariant` at `x.acceptDelivery + 1`!
        exfalso
        have hdAccLtX : d_acc < x.acceptDelivery := by omega
        -- `d_acc` is already present in `inboxOccurrences` at `x.acceptDelivery` (by backward persistence from `a_bh` to `x.acceptDelivery`).
        have hInAtX : (d_acc, e, Packet.accept) ∈ inboxOccurrences W.toLinks r y x.acceptDelivery := by
          have hStepBack : ∀ k, d_acc < k → k < a_bh →
              (d_acc, e, Packet.accept) ∈ inboxOccurrences W.toLinks r y (k + 1) →
              (d_acc, e, Packet.accept) ∈ inboxOccurrences W.toLinks r y k := by
            intro k hdk _ hIn1
            cases hEvK : r.events.get? k with
            | none => simpa [inboxOccurrences, hEvK] using hIn1
            | some next =>
              obtain ⟨actK, uK⟩ := next
              simp only [inboxOccurrences, hEvK] at hIn1
              cases actK with
              | send _ _ => exact hIn1
              | invoke _ _ => exact hIn1
              | respond _ _ => exact hIn1
              | stop _ => exact hIn1
              | receive q pkt =>
                by_cases hTgt : W.target q = y
                · simp only [hTgt, ↓reduceIte, List.mem_append, List.mem_singleton] at hIn1
                  rcases hIn1 with hOld | hNew
                  · exact hOld
                  · injection hNew with hEq _; omega
                · simp only [hTgt, ↓reduceIte] at hIn1; exact hIn1
              | internal actor _ =>
                by_cases hAct : actor = y
                · simp only [hAct, ↓reduceIte] at hIn1
                  cases hPrev : inboxOccurrences W.toLinks r y k with
                  | nil =>
                    rw [hPrev] at hIn1
                    by_cases hLen : (uK (.inl y)).inbox.length = 0
                    · simp [hLen] at hIn1
                    · simp [hLen] at hIn1
                  | cons hd tl =>
                    rw [hPrev] at hIn1
                    by_cases hLen : (uK (.inl y)).inbox.length = (hd :: tl).length
                    · simp only [hLen, ↓reduceIte, List.tail_cons, List.take_succ_cons, List.take_zero,
                        List.mem_append, List.mem_singleton] at hIn1
                      rcases hIn1 with hInTl | hEqHd
                      · exact List.mem_cons_of_mem _ hInTl
                      · rw [hEqHd]; exact List.mem_cons_self ..
                    · simp only [hLen, ↓reduceIte, List.tail_cons] at hIn1
                      exact List.mem_cons_of_mem _ hIn1
                · simp only [hAct, ↓reduceIte] at hIn1; exact hIn1
          have hInd : ∀ d, x.acceptDelivery + d ≤ a_bh →
              (d_acc, e, Packet.accept) ∈ inboxOccurrences W.toLinks r y (x.acceptDelivery + d) →
              (d_acc, e, Packet.accept) ∈ inboxOccurrences W.toLinks r y x.acceptDelivery := by
            intro d
            induction d with
            | zero => intro _ h; exact h
            | succ d ih =>
              intro hd hIn
              have hAssoc : x.acceptDelivery + (d + 1) = (x.acceptDelivery + d) + 1 := by omega
              rw [hAssoc] at hIn
              exact ih (by omega) (hStepBack (x.acceptDelivery + d) (by omega) (by omega) hIn)
          have hSub : x.acceptDelivery + (a_bh - x.acceptDelivery) = a_bh := by omega
          exact hInd (a_bh - x.acceptDelivery) (by omega) (by rw [hSub, hOccA]; exact List.mem_cons_self ..)
        -- At `x.acceptDelivery`, `(W.reverse e, .accept)` is received at `y`, so `inboxOccurrences` at `x.acceptDelivery + 1`
        -- is `inboxOccurrences ... x.acceptDelivery ++ [(x.acceptDelivery, e, .accept)]`!
        have hInbX1 : (r.stateAt (x.acceptDelivery + 1) (.inl y)).inbox =
            (r.stateAt x.acceptDelivery (.inl y)).inbox ++ [(e, Packet.accept)] := by
          have hPostX : r.stateAt (x.acceptDelivery + 1) = x.afterAcceptDelivery := by
            simp only [Path.stateAt, x.acceptDeliveryEvent]
          rw [hPostX]
          have hPart := (run.2 x.acceptDelivery _ x.afterAcceptDelivery x.acceptDeliveryEvent).2 (.inl y)
          unfold Participates at hPart; split at hPart
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, PointToPoint.listener, endpoints, process, W.target_reverse, y] at hAbs
          · rcases hPart with ⟨_, hEq⟩
            have hEq' : (x.afterAcceptDelivery (.inl y) : State Port) =
                {r.stateAt x.acceptDelivery (.inl y) with
                  inbox := (r.stateAt x.acceptDelivery (.inl y)).inbox ++ [(W.reverse (W.reverse e), Packet.accept)]} := hEq
            rw [hEq', W.reverse_reverse]
        have hMemAtX : (e, Packet.accept) ∈ (r.stateAt x.acceptDelivery (.inl y)).inbox := by
          have hEr := inbox_occurrences_erase W.toLinks run y x.acceptDelivery
          rw [← hEr]; exact List.mem_map.mpr ⟨(d_acc, e, .accept), hInAtX, rfl⟩
        have hCntAtX1 : 2 ≤ (portPayloads e (r.stateAt (x.acceptDelivery + 1) (.inl y)).inbox).countP testReply := by
          rw [hInbX1]
          have hPortApp : ∀ (l1 l2 : List (Port × Packet)),
              portPayloads e (l1 ++ l2) = portPayloads e l1 ++ portPayloads e l2 := by
            intro l1 l2; simp [portPayloads, List.filterMap_append]
          rw [hPortApp, List.countP_append]
          have h1 : 1 ≤ (portPayloads e (r.stateAt x.acceptDelivery (.inl y)).inbox).countP testReply := by
            have hInP : Packet.accept ∈ portPayloads e (r.stateAt x.acceptDelivery (.inl y)).inbox :=
              (mem_portPayloads ..).2 hMemAtX
            exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨.accept, hInP, rfl⟩)
          have h2 : (portPayloads e [(e, Packet.accept)]).countP testReply = 1 := by
            simp [portPayloads, testReply]
          omega
        have hInvX1 := (hEarlier (x.acceptDelivery + 1) (by omega)).ext.boundary.counts e
        have hBound : countOn W.toLinks (r.stateAt (x.acceptDelivery + 1)) (W.reverse e) testReply ≤ 1 := by
          unfold probeMessages at hInvX1
          by_cases hT : (r.stateAt (x.acceptDelivery + 1) (.inl (W.source e))).testing = some e
          · simp only [hT, ↓reduceIte] at hInvX1; omega
          · simp only [hT, ↓reduceIte] at hInvX1; omega
        have hLeCountOn : (portPayloads e (r.stateAt (x.acceptDelivery + 1) (.inl y)).inbox).countP testReply ≤
            countOn W.toLinks (r.stateAt (x.acceptDelivery + 1)) (W.reverse e) testReply := by
          unfold countOn pendingOn
          dsimp only [y]
          rw [W.target_reverse, W.reverse_reverse, List.countP_append, List.countP_append]
          omega
        omega
    -- By `earlier_delivery_serviced_before_later_head`, `d_fwd` is serviced at `m_y` with `d_fwd < m_y < a_bh`!
    have hHeadLblA : inboxDeliveryLabels W.toLinks r y a_bh = d_acc :: accLabels.map Prod.fst := by
      simp [inboxDeliveryLabels, hOccA]
    have hTgtRevE : W.target (W.reverse e) = y := W.target_reverse e
    obtain ⟨m_y, hm_yGt, hm_yLt, u_my, rest_my, hEvMy, hLblMy⟩ :=
      earlier_delivery_serviced_before_later_head W.toLinks hRecvFwd hRecvAcc hTgtRevE hTgtRevE
        hdFwdLtDacc hdAccLt hHeadLblA
    obtain ⟨tl_my, hHeadMy⟩ := label_head_is_delivered_pair run hRecvFwd hLblMy
    rw [W.reverse_reverse] at hHeadMy
    -- Since `NoInstallation r y x.testSend a_bh`, we must have `m_y < x.testSend`!
    have hmyLtTest : m_y < x.testSend := by
      by_contra hGe
      exact hNoInstXA m_y (by omega) hm_yLt u_my e l_u f_u mode_u tl_my hEvMy hHeadMy
    -- At `s_fwd < d_fwd < m_y < x.testSend`, `completedInitiate` (Component 2 on `< a`) gives `(CompletedJoinGraph W r s_fwd).Adj y i`!
    have hCompMy : (CompletedJoinGraph W r m_y).Adj y i := by
      have hC := (hEarlier s_fwd (by omega)).ext.boundary.completedInitiate (W.reverse e) l_u f_u mode_u u_fwd hSendFwd'
      rw [W.source_reverse, W.target_reverse] at hC
      exact completed_join_graph_mono W (by omega : s_fwd ≤ m_y) hC.symm
    -- With `onePort`, `hCompMy` gives `h < m_y < x.testSend` completing `e` or `W.reverse e`,
    -- forcing `status(x.testSend, y) e = .branch` (since `e` is unrejected through `a_bh`), contradicting `sent_test_uses_basic`!
    have hBasicTest : (r.stateAt x.testSend (.inl y)).status e = .basic :=
      sent_test_uses_basic run x.testSendEvent
    obtain ⟨h, hhLt, _, hCompH⟩ := completed_edge_has_first_service onePort hCompMy
    rcases hCompH with ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩ | ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩
    · -- `JoinCompletedAt W.toLinks r e h`: `i` completed `(W.reverse e, .connect tag_h)` at `h < m_y < x.testSend`,
      -- so `y` sent `(e, .connect tag_h)` at `s_cy < h < x.testSend` with `status(s_cy, y) e = .branch`!
      obtain ⟨_, s_cy, hscyLt, _, _, _, hBrCy⟩ :=
        inbox_connect_has_level_witness run (headH ▸ List.mem_cons_self ..)
      rw [W.reverse_reverse, W.target_reverse] at hBrCy
      have hBrTest : (r.stateAt x.testSend (.inl y)).status e = .branch :=
        branch_persists run.2 (by omega : s_cy ≤ x.testSend) hBrCy
      rw [hBasicTest] at hBrTest; cases hBrTest
    · -- `JoinCompletedAt W.toLinks r (W.reverse e) h`: `y` completed `(e, .connect tag_h)` at `h < m_y < x.testSend`!
      rw [W.target_reverse] at evH headH hDoneH
      rw [W.reverse_reverse] at headH hDoneH
      have hBrH1 : (r.stateAt (h + 1) (.inl y)).status e = .branch := by
        have hPostH : r.stateAt (h + 1) = u_h := by simp only [Path.stateAt, evH]
        rw [hPostH, service_head_effect run.2 evH headH]
        set wH := wake (W.incident y) W.weight {r.stateAt h (.inl y) with inbox := tl_h}
        simp only [dispatch, receiveConnect]
        change (if tag_h < wH.level then
          match wH.core with
          | none => select wH e
          | some f => if wH.phase = .searching then
              emit {select wH e with reportsDue := wH.reportsDue + 1} e (.initiate wH.level f .searching)
            else emit (select wH e) e (.initiate wH.level f .settled)
          else if wH.status e = .basic then defer wH e (.connect tag_h)
          else emit wH e (.initiate (wH.level + 1) (W.weight e) .searching)).status e = .branch
        by_cases hLow : tag_h < wH.level
        · simp only [hLow, ↓reduceIte]
          cases wH.core with
          | none => simp [select]
          | some _ => by_cases hPh : wH.phase = .searching <;> simp [hPh, emit, select]
        · simp only [hLow, ↓reduceIte]
          have hMk : wH.status e ≠ .basic := by
            rcases hDoneH with hL | hM
            · exact (hLow hL).elim
            · exact hM
          have hNotRejH : (r.stateAt h (.inl y)).status e ≠ .rejected := hUnrejA h (by omega)
          have hWakeNotRej : wH.status e ≠ .rejected := by
            dsimp only [wH]; unfold wake
            by_cases hAsl : (r.stateAt h (.inl y)).phase = .asleep
            · simp only [hAsl, ↓reduceIte]
              cases least _ _ with
              | none => exact hNotRejH
              | some q =>
                by_cases hq : q = e
                · subst hq; simp [emit, select]
                · simp [emit, select, Function.update_of_ne (Ne.symm hq)]; exact hNotRejH
            · simp only [hAsl, ↓reduceIte]; exact hNotRejH
          have hWakeIsBr : wH.status e = .branch := by
            cases hSt : wH.status e with
            | basic => exact (hMk hSt).elim
            | branch => rfl
            | rejected => exact (hWakeNotRej hSt).elim
          simp [emit, hWakeIsBr]
      have hBrTest : (r.stateAt x.testSend (.inl y)).status e = .branch :=
        branch_persists run.2 (by omega : h + 1 ≤ x.testSend) hBrH1
      rw [hBasicTest] at hBrTest; cases hBrTest

/-- Under unique oriented ports (`onePort`) and
`∀ b < a, WaveBoundaryCertificate W r b`, any physical `(e, .changeRoot)` send
at `s_cr < a` is staged at some `j_y < s_cr` (with `y := W.source e`,
`bestHop = some e`, `HasBranch`, and `ChangeRootTrigger`) that either:
1. has an earlier `ChangeRootTrigger` at `c_mark < j_y` on `y` separated by
   `NoInstallation r y (c_mark + 1) j_y` (a same-epoch double trigger strictly
   before `s_cr`), or
2. originates from a non-parent `.report (some v)` at `a_bh < j_y` with
   `NoInstallation r y a_bh j_y` and `(CompletedJoinGraph W r j_y).Adj y (W.target e)`
   (while also retaining the outbox staging window on `(j_y, s_cr]`). -/
theorem wave_boundary_changeRoot_window_requires_report_or_earlier_double_trigger
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a s_cr e u_cr}
    (hcrLt : s_cr < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSendCR : r.events.get? s_cr = some (.send e .changeRoot, u_cr)) :
    let y := W.source e
    ∃ j_y < s_cr, ∃ u_y p_y m_y tail_y,
      r.events.get? j_y = some (.internal y (), u_y) ∧
      (r.stateAt j_y (.inl y)).inbox = (p_y, m_y) :: tail_y ∧
      (r.stateAt j_y (.inl y)).bestHop = some e ∧
      HasBranch (r.stateAt j_y) y e ∧
      ChangeRootTrigger (r.stateAt j_y (.inl y)) p_y m_y ∧
      (∀ k, j_y < k → k ≤ s_cr → (e, Packet.changeRoot) ∈ (r.stateAt k (.inl y)).outbox) ∧
      ((∃ c_mark < j_y, ∃ u_c p_c m_c tail_c,
          r.events.get? c_mark = some (.internal y (), u_c) ∧
          (r.stateAt c_mark (.inl y)).inbox = (p_c, m_c) :: tail_c ∧
          NoInstallation r y (c_mark + 1) j_y ∧
          ChangeRootTrigger (r.stateAt c_mark (.inl y)) p_c m_c) ∨
        (∃ a_bh < j_y, ∃ u_a v tail_a,
          r.events.get? a_bh = some (.internal y (), u_a) ∧
          (r.stateAt a_bh (.inl y)).inbox = (e, .report (some v)) :: tail_a ∧
          (r.stateAt a_bh (.inl y)).parent ≠ some e ∧
          NoInstallation r y a_bh j_y ∧
          (CompletedJoinGraph W r j_y).Adj y (W.target e))) := by
  classical
  set y := W.source e
  obtain ⟨j_y, hjyLt, u_y, p_y, m_y, tail_y, hEvJy, hHeadJy, hBestJy, hBrJy, hTrigJy, hWinJy⟩ :=
    sent_changeRoot_has_staging_window run hSendCR
  refine ⟨j_y, hjyLt, u_y, p_y, m_y, tail_y, hEvJy, hHeadJy, hBestJy, hBrJy, hTrigJy, hWinJy, ?_⟩
  obtain ⟨a_bh, habhLt, u_a, tail_a, hEvA, hNoInstAB, hArm⟩ :=
    best_hop_has_uninterrupted_origin run hBestJy
  rcases hArm with ⟨hHeadA, _⟩ | ⟨v, hHeadA, hNotParA, _⟩
  · -- Accept arm at `a_bh < j_y`: either double trigger at `y` (Subcase 1A/1B FollowBest) or `False` (Absorb)!
    left
    have hMemA : (e, Packet.accept) ∈ (r.stateAt a_bh (.inl y)).inbox := hHeadA ▸ List.mem_cons_self ..
    have hSlotA : (r.stateAt a_bh (.inl y)).testing = some e :=
      (buffered_test_reply_matches W.toLinks run a_bh hMemA rfl (hEarlier a_bh (by omega)).ext.boundary.counts).2
    by_cases hBrA : (r.stateAt a_bh (.inl y)).status e = .branch
    · -- Subcase 1A: `status(a_bh, y) e = .branch` already at `a_bh`!
      obtain ⟨promo⟩ := active_branch_has_live_promotion run a_bh y e hSlotA hBrA
      have hNoInstPA : NoInstallation r y promo.index a_bh :=
        no_installation_of_live_slot run (by omega : a_bh < a) hEarlier rfl promo.liveThrough
      have hNoInstPJ : NoInstallation r y promo.index j_y := by
        intro k hk1 hk2
        by_cases hLt : k < a_bh
        · exact hNoInstPA k hk1 hLt
        · exact hNoInstAB k (by omega) hk2
      have hUnrejA : ∀ k ≤ a_bh, (r.stateAt k (.inl y)).status e ≠ .rejected := by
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
      obtain ⟨p_c, pkt_c, tl_c, hActC, hHeadC, hCauseC⟩ := live_promotion_absorbs_or_follows_best run promo
      have hEvC : r.events.get? promo.index = some (.internal y (), promo.after) := hActC ▸ promo.event
      rcases hCauseC with ⟨l_c, rfl, rfl, hLowC⟩ | ⟨_, hTrigC⟩
      · exact False.elim (accept_origin_with_absorption_impossible run onePort hcrLt hjyLt habhLt
          (promo.prior.trans habhLt) hEarlier hNoInstAB hNoInstPJ hEvA hHeadA hUnrejA hEvC hHeadC promo.beforeBranch hLowC)
      · exact ⟨promo.index, promo.prior.trans habhLt, promo.after, p_c, pkt_c, tl_c, hEvC, hHeadC,
          fun k hk1 hk2 => hNoInstPJ k (by omega) hk2, hTrigC⟩
    · -- Subcase 1B: `status(a_bh, y) e ≠ .branch` at `a_bh`, while `status(j_y, y) e = .branch`!
      have hBasicA : (r.stateAt a_bh (.inl y)).status e = .basic := by
        cases hSt : (r.stateAt a_bh (.inl y)).status e with
        | basic => rfl
        | branch => exact (hBrA hSt).elim
        | rejected => exact (active_port_unrejected_invariant.stateAt run a_bh y e hSlotA hSt).elim
      have hUnrejA : ∀ k ≤ a_bh, (r.stateAt k (.inl y)).status e ≠ .rejected := by
        intro k hk hRej
        exact nonbasic_persists run.2 hk (by rw [hRej]; simp) hBasicA
      have hExB : ∃ d, a_bh + d ≤ j_y ∧ (r.stateAt (a_bh + d) (.inl y)).status e = .branch :=
        ⟨j_y - a_bh, by omega, by rwa [show a_bh + (j_y - a_bh) = j_y by omega]⟩
      let dB := Nat.find hExB
      have hdBSpec : a_bh + dB ≤ j_y ∧ (r.stateAt (a_bh + dB) (.inl y)).status e = .branch :=
        Nat.find_spec hExB
      have hdBPos : 0 < dB := by
        by_contra hZ; have hEq0 : dB = 0 := by omega
        have hP := hdBSpec.2; rw [hEq0, Nat.add_zero] at hP; exact hBrA hP
      let c_mark := a_bh + (dB - 1)
      have hcSucc : c_mark + 1 = a_bh + dB := by omega
      have hcLt : c_mark < j_y := by omega
      have hNotBrC : (r.stateAt c_mark (.inl y)).status e ≠ .branch :=
        fun hB => Nat.find_min hExB (by omega : dB - 1 < dB) ⟨by omega, hB⟩
      have hBrC1 : (r.stateAt (c_mark + 1) (.inl y)).status e = .branch := hcSucc ▸ hdBSpec.2
      cases hEvC : r.events.get? c_mark with
      | none =>
        have hEq : r.stateAt (c_mark + 1) = r.stateAt c_mark := by simp [Path.stateAt, hEvC]
        exact (hNotBrC (hEq ▸ hBrC1)).elim
      | some next =>
        obtain ⟨actC, uC⟩ := next
        have hPostC : r.stateAt (c_mark + 1) = uC := by dsimp only [Path.stateAt]; rw [hEvC]
        have hBrUC : (uC (.inl y)).status e = .branch := hPostC ▸ hBrC1
        have hNoInstCJ : NoInstallation r y c_mark j_y :=
          fun k hk1 hk2 => hNoInstAB k (by omega) hk2
        have hAwakeC : (r.stateAt c_mark (.inl y)).phase ≠ .asleep := by
          intro hAsl
          have hCoreNone := sleeping_core_invariant.stateAt run c_mark y hAsl
          have hMetaAC := (metadata_preserved_without_installation run (by omega : a_bh ≤ c_mark)
            (fun k hk1 hk2 => hNoInstAB k hk1 (by omega))).1
          have hCoreA : (r.stateAt a_bh (.inl y)).core = none := hMetaAC.symm.trans hCoreNone
          have hSlotNone := coreless_slot_empty run a_bh y hCoreA
          rw [hSlotA] at hSlotNone; cases hSlotNone
        rcases new_branch_stages_connect_or_absorbs run hEvC hNotBrC hBrUC with
          ⟨l_c, hInOut⟩ | ⟨k_c, tl_c, _, _, _, hActEq, hHeadC, hLowC, _⟩
        · -- `Connect` staged at `c_mark`: since `y` is awake, `actual_connect_generation` leaves only `ChangeRootTrigger`!
          have hNotOut : (e, Packet.connect l_c) ∉ (r.stateAt c_mark (.inl y)).outbox :=
            fun hMem => hNotBrC (network_connect_sound.stateAt run c_mark y e l_c hMem)
          rcases actual_connect_generation run hEvC hNotOut hInOut with
            ⟨_, hWake⟩ | ⟨p_c, pkt_c, tl_c, hActEq, hHeadC, hCauseC⟩
          · exact (hAwakeC hWake.1).elim
          · have hEvC' : r.events.get? c_mark = some (.internal y (), uC) := hActEq ▸ hEvC
            cases hCauseC with
            | wakingConnect hW => exact (hAwakeC hW.1).elim
            | wakingTest hW => exact (hAwakeC hW.1).elim
            | changeRoot _ =>
              exact ⟨c_mark, hcLt, uC, p_c, .changeRoot, tl_c, hEvC', hHeadC,
                fun k hk1 hk2 => hNoInstCJ k (by omega) hk2, Or.inl rfl⟩
            | parentReport _ hPar hPhase hImp =>
              exact ⟨c_mark, hcLt, uC, p_c, .report _, tl_c, hEvC', hHeadC,
                fun k hk1 hk2 => hNoInstCJ k (by omega) hk2, Or.inr ⟨_, rfl, hPar, hPhase, hImp⟩⟩
        · -- `Absorb` at `c_mark`: impossible by `accept_origin_with_absorption_impossible`!
          have hEvC' : r.events.get? c_mark = some (.internal y (), uC) := hActEq ▸ hEvC
          have hWakeLevC : (wake (W.incident y) W.weight {r.stateAt c_mark (.inl y) with inbox := tl_c}).level =
              (r.stateAt c_mark (.inl y)).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl =>
              coreless_level_invariant.stateAt run c_mark y (sleeping_core_invariant.stateAt run c_mark y hAsl))
          rw [hWakeLevC] at hLowC
          exact False.elim (accept_origin_with_absorption_impossible run onePort hcrLt hjyLt habhLt hcLt
            hEarlier hNoInstAB hNoInstCJ hEvA hHeadA hUnrejA hEvC' hHeadC hNotBrC hLowC)
  · -- Report arm at `a_bh < j_y`: prove `(CompletedJoinGraph W r j_y).Adj y (W.target e)`!
    right
    obtain ⟨_, d_rep, hdRepLt, _, hRecvRep⟩ := inbox_packet_has_receive run a_bh (hHeadA ▸ List.mem_cons_self ..)
    obtain ⟨s_rep, hsRepLt, u_rep, hSendRep, _⟩ := receive_has_wire_occurrence run hRecvRep
    have hParRep : (r.stateAt s_rep (.inl (W.target e))).parent = some (W.reverse e) := by
      have hP := sent_report_uses_parent run hSendRep
      rwa [W.source_reverse] at hP
    have hPar0 : (r.stateAt 0 (.inl (W.target e))).parent ≠ some (W.reverse e) := by
      have hInit : r.start (.inl (W.target e)) = initial := run.1 (.inl (W.target e))
      simp [Path.stateAt, hInit, initial]
    have hExP : ∃ d, d ≤ s_rep ∧ (r.stateAt d (.inl (W.target e))).parent = some (W.reverse e) :=
      ⟨s_rep, le_refl s_rep, hParRep⟩
    let dP := Nat.find hExP
    have hdPSpec : dP ≤ s_rep ∧ (r.stateAt dP (.inl (W.target e))).parent = some (W.reverse e) :=
      Nat.find_spec hExP
    have hdPPos : 0 < dP := by
      by_contra hZ; have hEq0 : dP = 0 := by omega
      exact hPar0 (hEq0 ▸ hdPSpec.2)
    let m_i := dP - 1
    have hmiSucc : m_i + 1 = dP := by omega
    have hmiLt : m_i < s_rep := by omega
    have hParBeforeMi : (r.stateAt m_i (.inl (W.target e))).parent ≠ some (W.reverse e) :=
      fun hP => Nat.find_min hExP (by omega : m_i < dP) ⟨by omega, hP⟩
    obtain ⟨u_mi, l_mi, f_mi, mode_mi, tl_mi, _, hHeadMi⟩ :=
      parent_change_is_initiate_local run hParBeforeMi (hmiSucc ▸ hdPSpec.2)
    obtain ⟨_, d_mi, hdMiLt, _, hRecvMi⟩ := inbox_packet_has_receive run m_i (hHeadMi ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hRecvMi
    obtain ⟨s_mi, hsMiLt, u_smi, hSendMi, _⟩ := receive_has_wire_occurrence run hRecvMi
    have hCompMi : (CompletedJoinGraph W r s_mi).Adj y (W.target e) :=
      (hEarlier s_mi (by omega)).ext.boundary.completedInitiate e l_mi f_mi mode_mi u_smi hSendMi
    exact ⟨a_bh, habhLt, u_a, v, tail_a, hEvA, hHeadA, hNotParA, hNoInstAB,
      completed_join_graph_mono W (by omega : s_mi ≤ j_y) hCompMi⟩

theorem wave_boundary_changeRoot_requires_report_or_earlier_double_trigger
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a s_cr e u_cr}
    (hcrLt : s_cr < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSendCR : r.events.get? s_cr = some (.send e .changeRoot, u_cr)) :
    let y := W.source e
    ∃ j_y < s_cr, ∃ u_y p_y m_y tail_y,
      r.events.get? j_y = some (.internal y (), u_y) ∧
      (r.stateAt j_y (.inl y)).inbox = (p_y, m_y) :: tail_y ∧
      (r.stateAt j_y (.inl y)).bestHop = some e ∧
      HasBranch (r.stateAt j_y) y e ∧
      ChangeRootTrigger (r.stateAt j_y (.inl y)) p_y m_y ∧
      ((∃ c_mark < j_y, ∃ u_c p_c m_c tail_c,
          r.events.get? c_mark = some (.internal y (), u_c) ∧
          (r.stateAt c_mark (.inl y)).inbox = (p_c, m_c) :: tail_c ∧
          NoInstallation r y (c_mark + 1) j_y ∧
          ChangeRootTrigger (r.stateAt c_mark (.inl y)) p_c m_c) ∨
        (∃ a_bh < j_y, ∃ u_a v tail_a,
          r.events.get? a_bh = some (.internal y (), u_a) ∧
          (r.stateAt a_bh (.inl y)).inbox = (e, .report (some v)) :: tail_a ∧
          (r.stateAt a_bh (.inl y)).parent ≠ some e ∧
          NoInstallation r y a_bh j_y ∧
          (CompletedJoinGraph W r j_y).Adj y (W.target e))) := by
  obtain ⟨j_y, hjyLt, u_y, p_y, m_y, tail_y, h1, h2, h3, h4, h5, _, h6⟩ :=
    wave_boundary_changeRoot_window_requires_report_or_earlier_double_trigger run onePort hcrLt hEarlier hSendCR
  exact ⟨j_y, hjyLt, u_y, p_y, m_y, tail_y, h1, h2, h3, h4, h5, h6⟩


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryCausality
import DistributedAlgorithms.IOA.AsyncGHSChangeRootFinite

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A `ChangeRootTrigger` execution at node `u` and step `st` while `u` is at
level `l` and core `some f`. -/
private structure TriggerNode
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

/-- Every `TriggerNode` drains `u`'s empty outbox into `followBest`, so if
`(e, pkt)` is in its post-state outbox, that outbox is the singleton `[(e, pkt)]`. -/
private theorem triggerNode_outbox_singleton
    (run : r.IsExecution (network W.toLinks)) {l f u st}
    (et : TriggerNode r l f u st) {e : Port} {pkt : Packet}
    (hMem : (e, pkt) ∈ (et.postState (.inl u)).outbox) :
    (et.postState (.inl u)).outbox = [(e, pkt)] := by
  have hStep := run.2 st _ et.postState et.event
  have hLocal : localStep W.toLinks u (r.stateAt st (.inl u)) (.internal u ()) (et.postState (.inl u)) := by
    have hP := hStep.2 (.inl u)
    unfold Participates at hP; split at hP
    · rename_i hAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
    · exact hP
  have hOutEmpty : (r.stateAt st (.inl u)).outbox = [] := hLocal.2.2.2.2.1
  rw [service_head_effect run.2 et.event et.head] at hMem ⊢
  rcases et.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
  · rw [hCR] at hMem ⊢
    simp only [dispatch, followBest] at hMem ⊢
    cases hBest : (r.stateAt st (.inl u)).bestHop with
    | none => simp [hBest, hOutEmpty] at hMem
    | some q =>
      simp only [hBest] at hMem
      by_cases hBr : (r.stateAt st (.inl u)).status q = .branch
      · simp only [hBr, ↓reduceIte, emit, hOutEmpty, List.nil_append, List.mem_singleton] at hMem ⊢
        rw [hMem]
      · simp only [hBr, ↓reduceIte, emit, select, hOutEmpty, List.nil_append, List.mem_singleton] at hMem ⊢
        rw [hMem]
  · rw [hRep] at hMem ⊢
    simp only [dispatch, receiveReport, hPar, ne_eq, not_true_eq_false, ↓reduceIte, hNotS, hImp, followBest] at hMem ⊢
    cases hBest : (r.stateAt st (.inl u)).bestHop with
    | none => simp [hBest, hOutEmpty] at hMem
    | some q =>
      simp only [hBest] at hMem
      by_cases hBr : (r.stateAt st (.inl u)).status q = .branch
      · simp only [hBr, ↓reduceIte, emit, hOutEmpty, List.nil_append, List.mem_singleton] at hMem ⊢
        rw [hMem]
      · simp only [hBr, ↓reduceIte, emit, select, hOutEmpty, List.nil_append, List.mem_singleton] at hMem ⊢
        rw [hMem]

private theorem triggerNode_outbox_unique
    (run : r.IsExecution (network W.toLinks)) {l f u st}
    (et : TriggerNode r l f u st) {e1 e2 : Port} {pkt1 pkt2 : Packet}
    (h1 : (e1, pkt1) ∈ (et.postState (.inl u)).outbox)
    (h2 : (e2, pkt2) ∈ (et.postState (.inl u)).outbox) :
    e1 = e2 ∧ pkt1 = pkt2 := by
  have hs := triggerNode_outbox_singleton run et h1
  rw [hs, List.mem_singleton] at h2
  exact Prod.mk.inj h2.symm

/-- If a `TriggerNode` at `(u, st)` with `0 < l` stages a singleton packet
`(e, pkt)` with `W.source e = u`, any two physical sends `s1, s2 > st` whose
staging windows keep `(e, pkt)` in `u`'s outbox through `s1` and `s2` must coincide. -/
private theorem triggerNode_unique_send
    (run : r.IsExecution (network W.toLinks)) {l f st s1 s2 : Nat} {u : Node} {e : Port} {pkt : Packet}
    {t1 t2 : Config Node Port}
    (hlPos : 0 < l) (hSrcE : W.source e = u)
    (et : TriggerNode r l f u st)
    (h1Lt : st < s1) (h2Lt : st < s2)
    (hSend1 : r.events.get? s1 = some (.send e pkt, t1))
    (hSend2 : r.events.get? s2 = some (.send e pkt, t2))
    (hWin1 : ∀ k, st < k → k ≤ s1 → (e, pkt) ∈ (r.stateAt k (.inl u)).outbox)
    (hWin2 : ∀ k, st < k → k ≤ s2 → (e, pkt) ∈ (r.stateAt k (.inl u)).outbox) :
    s1 = s2 := by
  have hPost : r.stateAt (st + 1) = et.postState := by
    have hE := et.event; simp only [Path.stateAt, hE]
  have hSing : (r.stateAt (st + 1) (.inl u)).outbox = [(e, pkt)] := by
    rw [hPost]
    exact triggerNode_outbox_singleton run et (hPost ▸ hWin1 (st + 1) (Nat.lt_succ_self st) h1Lt)
  have hNotAsl : ∀ k, st < k → k ≤ max s1 s2 → (r.stateAt k (.inl u)).phase ≠ .asleep := by
    intro k hk1 hk2 hAsl
    have hCore0 := sleeping_core_invariant.stateAt run k u hAsl
    have hLev0 := coreless_level_invariant.stateAt run k u hCore0
    have hNoI : NoInstallation r u (st + 1) k := by
      intro z hz1 hz2 u_z _ _ _ _ _ hEvZ _
      have hStepZ := run.2 z _ u_z hEvZ
      have hLocalZ : localStep W.toLinks u (r.stateAt z (.inl u)) (.internal u ()) (u_z (.inl u)) := by
        have hP := hStepZ.2 (.inl u); unfold Participates at hP; split at hP
        · rename_i hAbs
          simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
        · exact hP
      have hInZ : (e, pkt) ∈ (r.stateAt z (.inl u)).outbox := by
        by_cases hzS1 : z ≤ s1
        · exact hWin1 z (by omega) hzS1
        · exact hWin2 z (by omega) (by omega)
      rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
    have hLev1 : (r.stateAt (st + 1) (.inl u)).level = l := by
      rw [hPost, service_head_effect run.2 et.event et.head]
      rcases et.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
      · rw [hCR]; simp only [dispatch, followBest]
        cases (r.stateAt st (.inl u)).bestHop with
        | none => exact et.levelEq
        | some q => by_cases hBr : (r.stateAt st (.inl u)).status q = .branch <;> simp [hBr, emit, select, et.levelEq]
      · rw [hRep]; simp only [dispatch, receiveReport, hPar, ne_eq, not_true_eq_false, ↓reduceIte, hNotS, hImp, followBest]
        cases (r.stateAt st (.inl u)).bestHop with
        | none => exact et.levelEq
        | some q => by_cases hBr : (r.stateAt st (.inl u)).status q = .branch <;> simp [hBr, emit, select, et.levelEq]
    have hMeta := (metadata_preserved_without_installation run hk1 hNoI).2.1
    rw [hLev0, hLev1] at hMeta; omega
  have hNoLt : ∀ {sa sb ta}, st < sa → sa < sb → sb ≤ max s1 s2 →
      r.events.get? sa = some (.send e pkt, ta) →
      (∀ k, st < k → k ≤ sb → (e, pkt) ∈ (r.stateAt k (.inl u)).outbox) → False := by
    intro sa sb ta hsa hlt hsb hSendA hWinB
    have hStaySing : ∀ k, st + 1 ≤ k → k ≤ sa → (r.stateAt k (.inl u)).outbox = [(e, pkt)] := by
      intro k hk1 hk2
      have hInd : ∀ d, st + 1 + d ≤ sa → (r.stateAt (st + 1 + d) (.inl u)).outbox = [(e, pkt)] := by
        intro d
        induction d with
        | zero => intro _; exact hSing
        | succ d ih =>
          intro hd
          have hPrev := ih (by omega)
          cases hEv : r.events.get? (st + 1 + d) with
          | none => simp [Path.stateAt, hEv, hPrev]
          | some next =>
            obtain ⟨act, u_k⟩ := next
            have hPostK : r.stateAt (st + 1 + (d + 1)) = u_k := by
              change r.stateAt (st + 1 + d + 1) = u_k; simp only [Path.stateAt, hEv]
            rw [hPostK]
            have hStep := run.2 (st + 1 + d) act u_k hEv
            have hP := hStep.2 (.inl u)
            unfold Participates at hP; split at hP
            · change u_k (.inl u) = r.stateAt (st + 1 + d) (.inl u) at hP; rw [hP]; exact hPrev
            · cases act with
              | respond _ y => exact nomatch y
              | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hPrev
              | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hPrev
              | invoke _ _ =>
                rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
                by_cases hSt : (r.stateAt (st + 1 + d) (.inl u)).stopped = true
                · simp [hSt, hPrev]
                · have hNA := hNotAsl (st + 1 + d) (by omega) (by omega)
                  simp [hSt, wake, hNA, hPrev]
              | send q m =>
                rcases hP with ⟨_, _, tl, hOut, hEq⟩
                rw [hPrev] at hOut; injection hOut with _ hTl
                have hEmpty : (u_k (.inl u)).outbox = [] := by rw [hEq]; exact hTl.symm
                have hIn := hWinB (st + 1 + (d + 1)) (by omega) (by omega)
                rw [hPostK, hEmpty] at hIn; cases hIn
              | internal actor x =>
                cases x
                by_cases hAct : actor = u
                · subst actor
                  have hEmpty := hP.2.2.2.2.1; rw [hPrev] at hEmpty; cases hEmpty
                · rw [internal_other_node W.toLinks hStep hAct]; exact hPrev
      have hSub : st + 1 + (k - (st + 1)) = k := by omega
      have hRes := hInd (k - (st + 1)) (by omega)
      rwa [hSub] at hRes
    have hSingSa := hStaySing sa hsa (le_refl sa)
    have hStepA := run.2 sa _ ta hSendA
    have hPA := hStepA.2 (.inl u)
    unfold Participates at hPA; split at hPA
    · rename_i hAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process, hSrcE] at hAbs
    · rcases hPA with ⟨_, _, tl, hOut, hEq⟩
      rw [hSingSa] at hOut; injection hOut with _ hTl
      have hPostA : r.stateAt (sa + 1) = ta := by simp only [Path.stateAt, hSendA]
      have hInA1 := hWinB (sa + 1) (by omega) hlt
      rw [hPostA, hEq] at hInA1; simp [← hTl] at hInA1
  rcases lt_trichotomy s1 s2 with hLt | hEq | hGt
  · exact (hNoLt h1Lt hLt (le_max_right s1 s2) hSend1 hWin2).elim
  · exact hEq
  · exact (hNoLt h2Lt hGt (le_max_left s1 s2) hSend2 hWin1).elim

/-- Under `WaveBoundaryCertificate < a` and `NoDoubleTriggerAt (< j)` (`j ≤ a`),
any two `TriggerNode r l f u` steps before `j` coincide. -/
private theorem triggerNode_unique_at_node
    (run : r.IsExecution (network W.toLinks)) {a j l f u st1 st2}
    (hjLe : j ≤ a) (h1Lt : st1 < j) (h2Lt : st2 < j)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (et1 : TriggerNode r l f u st1) (et2 : TriggerNode r l f u st2) :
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
`some f` was staged at an earlier `TriggerNode r l f (W.source e) st`. -/
private theorem sent_connect_has_triggerNode
    (run : r.IsExecution (network W.toLinks)) {s l f : Nat} {e : Port} {t : Config Node Port}
    (hlPos : 0 < l)
    (hSend : r.events.get? s = some (.send e (.connect l), t))
    (hCore : (r.stateAt s (.inl (W.source e))).core = some f) :
    ∃ st < s, ∃ et : TriggerNode r l f (W.source e) st,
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

private theorem receiveInitiate_queues_branch_child
    (s : State Port) (ports : List Port) (w : Port → Nat)
    {q_inst e : Port} {l f : Nat} {mode : Mode}
    (hMem : e ∈ ports) (hNe : e ≠ q_inst) (hBr : s.status e = .branch) :
    (e, Packet.initiate l f mode) ∈ (receiveInitiate ports w s q_inst l f mode).outbox := by
  have hInChild : e ∈ ports.filter (fun q => q != q_inst && s.status q == .branch) := by
    simp [List.mem_filter, hMem, hNe, hBr]
  have hInNext : (e, Packet.initiate l f mode) ∈
      s.outbox ++ (ports.filter (fun q => q != q_inst && s.status q == .branch)).map
        (fun q => (q, Packet.initiate l f mode)) :=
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

/-- Backward step from a `TriggerNode r l f x st` (`st < j ≤ a`). -/
private theorem triggerNode_backward_step
    (run : r.IsExecution (network W.toLinks)) {a j l f x st}
    (hjLe : j ≤ a) (hstLt : st < j)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (et : TriggerNode r l f x st) :
    WinningParentReportAt r x st ∨
      ∃ y st_y, st_y < st ∧ ∃ et_y : TriggerNode r l f y st_y,
        ∃ e, W.source e = y ∧ W.target e = x ∧
          (e, Packet.changeRoot) ∈ (et_y.postState (.inl y)).outbox ∧
          ∃ orig_cr : ConsumedRoutingInput W.toLinks r st,
            orig_cr.wire = e ∧ orig_cr.packet = .changeRoot ∧ st_y < orig_cr.sentAt ∧
            (∀ k, st_y < k → k ≤ orig_cr.sentAt → (e, Packet.changeRoot) ∈ (r.stateAt k (.inl y)).outbox) := by
  rcases et.trigger with hCR | ⟨v, hRep, hPar, hNotS, hImp⟩
  · right
    have hHeadCR : (r.stateAt st (.inl x)).inbox = (et.port, .changeRoot) :: et.tail := hCR ▸ et.head
    obtain ⟨_, orig_cr, hWireCR, hPktCR, s_rep, d_rep, a_bh, st_y, u_rep, u_drep, u_a, u_y,
      v_r, tl_a, labels_a, p_y, m_y, tl_y,
      hsLtD, hdLtA, haLtJy, hjyLtScr, hScrLtSt, hNoInstS, hNoInstY,
      hSendRep, hRecvRep, hMatchRep, hEvA, hOccA, hHdA, hNotParA, hEvY, hHdY, hTrigY, hWinY⟩ :=
      hCRPar st hstLt x et.port et.postState et.tail et.event hHeadCR
    set y := W.target et.port
    have hSrcPort : W.source et.port = x := (inbox_packet_has_receive run st (hHeadCR ▸ List.mem_cons_self ..)).1
    have hDebA : ChildReportDebit r y a_bh := ⟨W.reverse et.port, some v_r, u_a, tl_a, hEvA, hHdA, hNotParA⟩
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
    have hTgtPort : W.target orig.debit.port = x := by rw [hPortEq, W.target_reverse, hSrcPort]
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
    have hReqSend : r.events.get? orig.epoch.requestSend =
        some (.send (W.reverse et.port) (.initiate l f orig.epoch.mode), orig.epoch.sendState) := by
      have h := orig.epoch.sendEvent; rwa [hPortEq, hEpochLev, hEpochCore] at h
    obtain ⟨e_cs, l_cs, f_cs, t_cs, hSendCs, hSrcCs, hLevCs⟩ := orig.counted
    rw [hReqSend] at hSendCs
    injection hSendCs with hPairCs; injection hPairCs with hActCs _
    injection hActCs with hECs hPktCs; injection hPktCs with hLCs _ hModeCs
    have hModeEq : orig.epoch.mode = .searching := hModeCs
    rw [hModeEq] at hReqSend
    have hLevReq : (r.stateAt orig.epoch.requestSend (.inl y)).level = l := by rw [hLCs, hLevCs]
    have hCoreReq : (r.stateAt orig.epoch.requestSend (.inl y)).core = some f := by
      rcases sent_initiate_advertises_current_tag_or_successor run hReqSend with ⟨hC, _⟩ | ⟨hS, _⟩
      · rwa [W.source_reverse] at hC
      · rw [W.source_reverse] at hS
        change l = (r.stateAt orig.epoch.requestSend (.inl y)).level + 1 at hS; omega
    have hBrReq : (r.stateAt orig.epoch.requestSend (.inl y)).status (W.reverse et.port) = .branch := by
      have h := counted_search_send_uses_branch run hReqSend (by rw [W.source_reverse]; exact hLevReq.symm)
      rwa [W.source_reverse] at h
    have hNoInstReqA : NoInstallation r y (orig.epoch.requestSend + 1) a_bh := by
      classical
      by_contra hHasInst
      have hEx : ∃ d, d < a_bh - (orig.epoch.requestSend + 1) ∧
          ∃ u q l' f' m' tl',
            r.events.get? (a_bh - 1 - d) = some (.internal y (), u) ∧
            (r.stateAt (a_bh - 1 - d) (.inl y)).inbox = (q, .initiate l' f' m') :: tl' := by
        unfold NoInstallation at hHasInst; push Not at hHasInst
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
        refine Nat.find_min hEx (by omega : a_bh - 1 - z < d) ⟨by omega, u_z, q_z, l_z, f_z, m_z, tl_z, ?_, ?_⟩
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
          have hP := hStepA.2 (.inl y); unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        rw [hLocalA.2.2.2.2.1]; simp
      obtain ⟨s_fwd, hIy1LeSfwd, hSfwdLtA, u_sfwd, hSendFwd⟩ :=
        outgoing_disappearance_has_send run (by omega : inst_y + 1 ≤ a_bh) hInOutIy1 hNotInOutA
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
        have hMem : orig_cr.receivedAt ∈ inboxDeliveryLabels W.toLinks r x st := by simp [inboxDeliveryLabels, hCrHeadX]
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
      W.reverse et.port, W.source_reverse et.port, by rw [W.target_reverse, hSrcPort], hInOutJy,
      orig_cr, hWireCR, hPktCR, hjyLtScr, hWinY⟩
  · left
    exact ⟨et.port, v, et.postState, et.tail, et.event, hRep ▸ et.head, hPar, hNotS, hImp⟩

private inductive TriggerPath
    (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (j l f : Nat) : Node → Nat → Prop where
  | root {u st} (hstLt : st < j) (et : TriggerNode r l f u st)
      (hWin : WinningParentReportAt r u st) : TriggerPath W r j l f u st
  | step {y st_y x st_x e} (hPrev : TriggerPath W r j l f y st_y)
      (hstLt : st_x < j) (hLt : st_y < st_x)
      (et_y : TriggerNode r l f y st_y) (et_x : TriggerNode r l f x st_x)
      (hSrc : W.source e = y) (hTgt : W.target e = x)
      (hOut : (e, Packet.changeRoot) ∈ (et_y.postState (.inl y)).outbox)
      (orig_cr : ConsumedRoutingInput W.toLinks r st_x)
      (hWire : orig_cr.wire = e) (hPkt : orig_cr.packet = .changeRoot)
      (hStLtScr : st_y < orig_cr.sentAt)
      (hWin : ∀ k, st_y < k → k ≤ orig_cr.sentAt → (e, Packet.changeRoot) ∈ (r.stateAt k (.inl y)).outbox) :
      TriggerPath W r j l f x st_x

private theorem triggerNode_has_path
    (run : r.IsExecution (network W.toLinks)) {a j l f}
    (hjLe : j ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k) :
    ∀ st x, st < j → TriggerNode r l f x st → TriggerPath W r j l f x st := by
  intro st
  induction st using Nat.strong_induction_on with
  | ind st ih =>
    intro x hstLt et
    rcases triggerNode_backward_step run hjLe hstLt hEarlier hCRPar et with
      hWin | ⟨y, st_y, hLt, et_y, e, hSrc, hTgt, hOut, orig_cr, hWire, hPkt, hStLtScr, hWin⟩
    · exact .root hstLt et hWin
    · exact .step (ih st_y hLt y (by omega) et_y) hstLt hLt et_y et hSrc hTgt hOut orig_cr hWire hPkt hStLtScr hWin

/-- Every physical `(e, .connect l)` send `s_c < j` with `0 < l` and sender core
`some f` traces back via `< j` `ChangeRootFromParentAt` to a strictly earlier
`WinningParentReportAt r x_w k_w` (`k_w < s_c`) in `(l, some f)`. -/
theorem wave_boundary_connect_has_earlier_winning_report
    (run : r.IsExecution (network W.toLinks)) {a j l f s_c : Nat} {e : Port} {t_c : Config Node Port}
    (hjLe : j ≤ a) (hsLt : s_c < j) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hSend : r.events.get? s_c = some (.send e (.connect l), t_c))
    (hCore : (r.stateAt s_c (.inl (W.source e))).core = some f) :
    ∃ k_w < s_c, ∃ x_w, WinningParentReportAt r x_w k_w ∧
      (r.stateAt k_w (.inl x_w)).level = l ∧ (r.stateAt k_w (.inl x_w)).core = some f := by
  obtain ⟨st, hstLt, et, _⟩ := sent_connect_has_triggerNode run hlPos hSend hCore
  have hPath := triggerNode_has_path run hjLe hEarlier hCRPar st (W.source e) (by omega) et
  have hRoot : ∀ {u s}, TriggerPath W r j l f u s →
      ∃ k_w ≤ s, ∃ x_w, WinningParentReportAt r x_w k_w ∧
        (r.stateAt k_w (.inl x_w)).level = l ∧ (r.stateAt k_w (.inl x_w)).core = some f := by
    intro u s hp
    induction hp with
    | root _ et0 hWin => exact ⟨_, le_refl _, _, hWin, et0.levelEq, et0.coreEq⟩
    | step _ _ hLt _ _ _ _ _ _ _ _ _ _ ih =>
      obtain ⟨k_w, hle, x_w, hW, hL, hC⟩ := ih
      exact ⟨k_w, by omega, x_w, hW, hL, hC⟩
  obtain ⟨k_w, hle, x_w, hW, hL, hC⟩ := hRoot hPath
  exact ⟨k_w, by omega, x_w, hW, hL, hC⟩

/-- Under `< j` trigger invariants (`k_w < j ≤ a`, `0 < l`), if
`WinningParentReportAt r x_w k_w` holds at `(l, some f)`, then no physical
`(e, .connect l)` send with sender core `some f` can occur before `k_w`. -/
theorem wave_boundary_no_connect_before_winning_report
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l f k_w : Nat} {x_w : Node}
    (hjLe : j ≤ a) (hkLt : k_w < j) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFreshAll : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hWin : WinningParentReportAt r x_w k_w)
    (hLevW : (r.stateAt k_w (.inl x_w)).level = l)
    (hCoreW : (r.stateAt k_w (.inl x_w)).core = some f) :
    ∀ s_c < k_w, ∀ e t_c,
      r.events.get? s_c = some (.send e (.connect l), t_c) →
      (r.stateAt s_c (.inl (W.source e))).core ≠ some f := by
  intro s_c hscLt e t_c hSendC hCoreC
  obtain ⟨k_w', hkw'Lt, x_w', hWin', hLev', hCore'⟩ :=
    wave_boundary_connect_has_earlier_winning_report run hjLe (by omega : s_c < j) hlPos
      hEarlier hCRPar hSendC hCoreC
  have hEq := wave_boundary_at_most_one_winning_report_per_core run distinct onePort
    (by omega : k_w' < a) (by omega : k_w < a) hEarlier forestA
    (hFreshAll k_w' (by omega)) (hFreshAll k_w hkLt) hWin' hWin hLev' hLevW hCore' hCoreW
  omega

/-- Unconditional form of `wave_boundary_winning_report_excludes_searching_in_same_core`
(discharging `hNoConnectBefore` via `wave_boundary_no_connect_before_winning_report`). -/
theorem wave_boundary_winning_report_excludes_searching
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l f k_w : Nat} {x_w : Node}
    (hjLe : j ≤ a) (hkLt : k_w < j) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFreshAll : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hWin : WinningParentReportAt r x_w k_w)
    (hLevW : (r.stateAt k_w (.inl x_w)).level = l)
    (hCoreW : (r.stateAt k_w (.inl x_w)).core = some f) :
    ∀ {u t}, k_w ≤ t → t < a →
      (r.stateAt t (.inl u)).level = l →
      (r.stateAt t (.inl u)).core = some f →
      (r.stateAt t (.inl u)).phase = .searching → False :=
  wave_boundary_winning_report_excludes_searching_in_same_core run distinct onePort hjLe hkLt hlPos
    hEarlier forestA hNoDouble hCRPar hFreshAll
    (wave_boundary_no_connect_before_winning_report run distinct onePort hjLe hkLt hlPos
      hEarlier forestA hCRPar hFreshAll hWin hLevW hCoreW)
    hWin hLevW hCoreW

omit [DecidableEq Port] in
private theorem updateBest_phase' (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).phase = s.phase := by
  unfold updateBest; split <;> rfl

private theorem rejectBasic_phase' (s : State Port) (p : Port) :
    (rejectBasic s p).phase = s.phase := by
  unfold rejectBasic; split <;> rfl

omit [DecidableEq Port] in
private theorem relayReport_zero_of_leaving_searching (s : State Port)
    (hS : s.phase = .searching) (hNe : (relayReport s).phase ≠ .searching) :
    (relayReport s).reportsDue = 0 := by
  unfold relayReport at hNe ⊢; split at hNe
  · rename_i hReady
    simp only [hReady]
    cases hp : s.parent with
    | none => simp [hp, hS] at hNe
    | some _ => simp [emit]
  · exact (hNe hS).elim

omit [DecidableEq Port] in
private theorem probe_zero_of_leaving_searching (ports : List Port) (w : Port → Nat) (s : State Port)
    (hS : s.phase = .searching) (hNe : (probe ports w s).phase ≠ .searching) :
    (probe ports w s).reportsDue = 0 := by
  unfold probe at hNe ⊢; cases hL : least w (List.filter (fun e => s.status e == Status.basic) ports) with
  | none => simp only [hL] at hNe ⊢; exact relayReport_zero_of_leaving_searching _ hS hNe
  | some _ => simp [hL, emit, hS] at hNe

private theorem followBest_phase_eq' (s : State Port) : (followBest s).phase = s.phase := by
  unfold followBest; cases s.bestHop with
  | none => rfl
  | some d => by_cases hc : s.status d = .branch <;> simp [hc, emit, select]

/-- Helper: if `v` leaves `phase = .searching` during a `NoInstallation` window
`[m1, m2]`, then `(r.stateAt k (.inl v)).reportsDue = 0` at some `k ∈ (m1, m2]`. -/
private theorem leaving_searching_has_zero_reportsDue
    (run : r.IsExecution (network W.toLinks)) {m1 m2 : Nat} {v : Node}
    (h12 : m1 ≤ m2) (hNoI : NoInstallation r v m1 m2)
    (hS : (r.stateAt m1 (.inl v)).phase = .searching)
    (hNe : (r.stateAt m2 (.inl v)).phase ≠ .searching) :
    ∃ k, m1 < k ∧ k ≤ m2 ∧ (r.stateAt k (.inl v)).reportsDue = 0 := by
  have hEx : ∃ z, m1 ≤ z ∧ z < m2 ∧
      (r.stateAt z (.inl v)).phase = .searching ∧ (r.stateAt (z + 1) (.inl v)).phase ≠ .searching := by
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt (m1 + d) (.inl v)).phase ≠ .searching →
        ∃ z, m1 ≤ z ∧ z < m1 + d ∧
          (r.stateAt z (.inl v)).phase = .searching ∧ (r.stateAt (z + 1) (.inl v)).phase ≠ .searching := by
      intro d
      induction d with
      | zero => intro _ hN; rw [Nat.add_zero] at hN; exact (hN hS).elim
      | succ d ih =>
        intro hd hN
        by_cases hP : (r.stateAt (m1 + d) (.inl v)).phase = .searching
        · exact ⟨m1 + d, by omega, by omega, hP, hN⟩
        · obtain ⟨z, h1, h2, h3, h4⟩ := ih (by omega) hP
          exact ⟨z, h1, by omega, h3, h4⟩
    have hSub : m1 + (m2 - m1) = m2 := by omega
    obtain ⟨z, h1, h2, h3, h4⟩ := hInd (m2 - m1) (by omega) (by rwa [hSub])
    exact ⟨z, h1, by omega, h3, h4⟩
  obtain ⟨z, hz1, hz2, hSearchZ, hNeZ1⟩ := hEx
  refine ⟨z + 1, by omega, by omega, ?_⟩
  cases hEv : r.events.get? z with
  | none =>
    have hEq : r.stateAt (z + 1) = r.stateAt z := by simp [Path.stateAt, hEv]
    rw [hEq] at hNeZ1; exact (hNeZ1 hSearchZ).elim
  | some next =>
    obtain ⟨act, u_z⟩ := next
    have hPost : r.stateAt (z + 1) = u_z := by simp only [Path.stateAt, hEv]
    rw [hPost] at hNeZ1 ⊢
    have hStep := run.2 z act u_z hEv
    have hP := hStep.2 (.inl v)
    unfold Participates at hP; split at hP
    · change u_z (.inl v) = r.stateAt z (.inl v) at hP
      rw [hP] at hNeZ1; exact (hNeZ1 hSearchZ).elim
    · cases act with
      | respond _ y => exact nomatch y
      | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq] at hNeZ1; exact (hNeZ1 hSearchZ).elim
      | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq] at hNeZ1; exact (hNeZ1 hSearchZ).elim
      | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rw [hEq] at hNeZ1; exact (hNeZ1 hSearchZ).elim
      | invoke _ _ =>
        rcases hP with ⟨_, hEq⟩; rw [hEq] at hNeZ1; unfold wakeInput at hNeZ1
        by_cases hSt : (r.stateAt z (.inl v)).stopped = true
        · simp [hSt, hSearchZ] at hNeZ1
        · simp [hSt, wake, hSearchZ] at hNeZ1
      | internal actor u =>
        cases u
        by_cases hAct : actor = v
        · subst actor
          cases hInb : (r.stateAt z (.inl v)).inbox with
          | nil => exact (hP.2.2.2.1 hInb).elim
          | cons hd tl =>
            obtain ⟨q_z, pkt_z⟩ := hd
            rw [service_head_effect run.2 hEv hInb] at hNeZ1 ⊢
            have hWakeS : (wake (W.incident v) W.weight {r.stateAt z (.inl v) with inbox := tl}).phase = .searching := by
              unfold wake; simp [hSearchZ]
            cases pkt_z with
            | initiate l' f' mode' => exact (hNoI z hz1 hz2 u_z q_z l' f' mode' tl hEv hInb).elim
            | connect _ =>
              simp only [dispatch, receiveConnect] at hNeZ1
              generalize wake (W.incident v) W.weight {r.stateAt z (.inl v) with inbox := tl} = wZ at hWakeS hNeZ1
              split at hNeZ1
              · cases hC : wZ.core with
                | none => simp [hC, select, hWakeS] at hNeZ1
                | some _ => simp [hC, hWakeS, emit, select] at hNeZ1
              · by_cases hB : wZ.status q_z = .basic <;> simp [hB, defer, emit, hWakeS] at hNeZ1
            | test _ _ =>
              simp only [dispatch, receiveTest] at hNeZ1 ⊢
              generalize wake (W.incident v) W.weight {r.stateAt z (.inl v) with inbox := tl} = wZ at hWakeS hNeZ1 ⊢
              split at hNeZ1
              · simp [defer, hWakeS] at hNeZ1
              · split at hNeZ1
                · simp [emit, hWakeS] at hNeZ1
                · split at hNeZ1
                  · rename_i h1 h2 h3
                    simp only [h1, h2, h3, ↓reduceIte]
                    exact probe_zero_of_leaving_searching _ _ _ (by rw [rejectBasic_phase']; exact hWakeS) hNeZ1
                  · simp [emit, rejectBasic_phase', hWakeS] at hNeZ1
            | accept =>
              simp only [dispatch] at hNeZ1 ⊢
              exact relayReport_zero_of_leaving_searching _ (by rw [updateBest_phase']; exact hSearchZ) hNeZ1
            | reject =>
              simp only [dispatch] at hNeZ1 ⊢
              exact probe_zero_of_leaving_searching _ _ _ (by rw [rejectBasic_phase']; exact hSearchZ) hNeZ1
            | report _ =>
              simp only [dispatch, receiveReport] at hNeZ1 ⊢
              by_cases hEqP : (r.stateAt z (.inl v)).parent = some q_z
              · simp [hEqP, hSearchZ, defer] at hNeZ1
              · simp only [hEqP, ne_eq, not_false_eq_true, ↓reduceIte] at hNeZ1 ⊢
                exact relayReport_zero_of_leaving_searching _ (by rw [updateBest_phase']; exact hSearchZ) hNeZ1
            | changeRoot =>
              simp only [dispatch] at hNeZ1
              rw [followBest_phase_eq'] at hNeZ1; exact (hNeZ1 hSearchZ).elim
        · rw [internal_other_node W.toLinks hStep hAct] at hNeZ1; exact (hNeZ1 hSearchZ).elim

/-- Helper: a `CountedSearchSend` at `s_u` leaves its sender `v` in `phase = .searching`. -/
private theorem counted_search_send_searching
    (run : r.IsExecution (network W.toLinks)) {s_u l f : Nat} {e : Port} {t : Config Node Port}
    (hSend : r.events.get? s_u = some (.send e (.initiate l f .searching), t))
    (hLev : l = (r.stateAt s_u (.inl (W.source e))).level) :
    (r.stateAt s_u (.inl (W.source e))).phase = .searching := by
  obtain ⟨c, hcLt, u_c, hEvC, hWinC, hCauseC⟩ := sent_initiate_handler_cases_with_branch run hSend
  have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
  have hPhC1 : (r.stateAt (c + 1) (.inl (W.source e))).phase = .searching := by
    rw [hPostC]
    rcases hCauseC with ⟨_, hBr, p_c, tl_c, hDiff, hHdC⟩ | ⟨tag, tl_c, hHdC, _, hAbsOrAnn⟩
    · rw [service_head_effect run.2 hEvC hHdC]
      simp only [dispatch, receiveInitiate, ↓reduceIte]
      have hChildMem : e ∈ (W.incident (W.source e)).filter
          (fun q => q != p_c && (r.stateAt c (.inl (W.source e))).status q == .branch) := by
        simp [List.mem_filter, (W.incident_exact _ _).2 rfl, Ne.symm hDiff, hBr]
      have hLenPos : 0 < ((W.incident (W.source e)).filter
          (fun q => q != p_c && (r.stateAt c (.inl (W.source e))).status q == .branch)).length :=
        List.length_pos_of_mem hChildMem
      unfold probe; split
      · unfold relayReport; split
        · rename_i hZero; dsimp at hZero; omega
        · rfl
      · rfl
    · rcases hAbsOrAnn with ⟨hLow, _⟩ | ⟨_, hSucc, _, _⟩
      · have hStepC := run.2 c _ u_c hEvC
        have hLocalC : localStep W.toLinks (W.source e) (r.stateAt c (.inl (W.source e)))
            (.internal (W.source e) ()) (u_c (.inl (W.source e))) := by
          have hP := hStepC.2 (.inl (W.source e)); unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hOutEmptyC : (r.stateAt c (.inl (W.source e))).outbox = [] := hLocalC.2.2.2.2.1
        have hInC1 : (e, Packet.initiate l f .searching) ∈ (u_c (.inl (W.source e))).outbox :=
          hPostC ▸ hWinC (c + 1) (Nat.lt_succ_self c) hcLt
        rw [service_head_effect run.2 hEvC hHdC] at hInC1 ⊢
        simp only [dispatch, receiveConnect] at hInC1 ⊢
        set wC := wake (W.incident (W.source e)) W.weight {r.stateAt c (.inl (W.source e)) with inbox := tl_c}
        have hWakeNoInit : ∀ q l' f' m', (q, Packet.initiate l' f' m') ∉ wC.outbox := by
          intro q l' f' m' hMem
          unfold wC wake at hMem; split at hMem
          · cases hL : least _ _ with
            | none => rw [hL] at hMem; simp [hOutEmptyC] at hMem
            | some _ => rw [hL] at hMem; simp [emit, select, hOutEmptyC] at hMem
          · simp [hOutEmptyC] at hMem
        rw [ite_eq_left hLow] at hInC1 ⊢
        cases hCoreC : wC.core with
        | none =>
          rw [hCoreC] at hInC1; simp [select] at hInC1; exact (hWakeNoInit _ _ _ _ hInC1).elim
        | some f' =>
          simp only [hCoreC] at hInC1 ⊢
          by_cases hPh : wC.phase = .searching
          · simp [hPh, emit, select]
          · simp only [hPh, ↓reduceIte, emit, select, List.mem_append, List.mem_singleton] at hInC1
            rcases hInC1 with hOld | hNew
            · exact (hWakeNoInit _ _ _ _ hOld).elim
            · injection hNew with _ hPkt; cases hPkt
      · omega
  have hInd : ∀ d, c + 1 + d ≤ s_u → (r.stateAt (c + 1 + d) (.inl (W.source e))).phase = .searching := by
    intro d
    induction d with
    | zero => intro _; exact hPhC1
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      cases hEv : r.events.get? (c + 1 + d) with
      | none => simp [Path.stateAt, hEv, hPrev]
      | some next =>
        obtain ⟨act, u_k⟩ := next
        have hPost : r.stateAt (c + 1 + (d + 1)) = u_k := by
          change r.stateAt (c + 1 + d + 1) = u_k; simp only [Path.stateAt, hEv]
        rw [hPost]
        have hStep := run.2 (c + 1 + d) act u_k hEv
        have hP := hStep.2 (.inl (W.source e))
        unfold Participates at hP; split at hP
        · change u_k (.inl (W.source e)) = r.stateAt (c + 1 + d) (.inl (W.source e)) at hP
          rw [hP]; exact hPrev
        · cases act with
          | respond _ y => exact nomatch y
          | stop _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hPrev
          | receive _ _ => rcases hP with ⟨_, hEq⟩; rw [hEq]; exact hPrev
          | send _ _ => rcases hP with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hPrev
          | invoke _ _ =>
            rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
            by_cases hSt : (r.stateAt (c + 1 + d) (.inl (W.source e))).stopped = true
            · simp [hSt, hPrev]
            · simp [hSt, wake, hPrev]
          | internal actor u =>
            cases u
            by_cases hAct : actor = W.source e
            · subst actor
              have hInOut := hWinC (c + 1 + d) (by omega) (by omega)
              rw [hP.2.2.2.2.1] at hInOut; cases hInOut
            · rw [internal_other_node W.toLinks hStep hAct]; exact hPrev
  have hSub : c + 1 + (s_u - (c + 1)) = s_u := by omega
  have hRes := hInd (s_u - (c + 1)) (by omega)
  rwa [hSub] at hRes

/-- Under `< j` trigger invariants (`k_w < j ≤ a`, `0 < l`), if
`WinningParentReportAt r x_w k_w` holds at `(l, some f)`, then no
`CountedDebitOrigin` at `a_bh` with `k_w ≤ a_bh < j` can have
`orig.epoch.level = l ∧ orig.epoch.core = f`. -/
theorem wave_boundary_winning_report_excludes_counted_debit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l f k_w a_bh : Nat} {x_w y : Node}
    (hjLe : j ≤ a) (hkLt : k_w < j) (haLt : a_bh < j) (hkLeA : k_w ≤ a_bh) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFreshAll : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hWin : WinningParentReportAt r x_w k_w)
    (hLevW : (r.stateAt k_w (.inl x_w)).level = l)
    (hCoreW : (r.stateAt k_w (.inl x_w)).core = some f)
    (orig : CountedDebitOrigin W.toLinks r y a_bh)
    (hOrigLev : orig.epoch.level = l) (hOrigCore : orig.epoch.core = f) : False := by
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
  have hNoInstOfEq : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 < a →
      (r.stateAt m1 (.inl v)).level = (r.stateAt m2 (.inl v)).level →
      NoInstallation r v m1 m2 := by
    intro m1 m2 v h12 h2a hEq z hz1 hz2 u q l' f' mode' tl' hEvZ hHdZ
    have hStr := strict_initiate_wave_strict_install run (hEarlier z (by omega)).wave hHdZ
    have hPostZ : r.stateAt (z + 1) = u := by simp only [Path.stateAt, hEvZ]
    have hLevZ1 : (r.stateAt (z + 1) (.inl v)).level = l' := by
      rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hM1 := hMono v hz1 (by omega)
    have hM2 := hMono v (by omega : z + 1 ≤ m2) h2a
    omega
  set s_req := orig.epoch.requestSend
  have hsReqLtA : s_req < a_bh := orig.before
  obtain ⟨e_cs, l_cs, f_cs, t_cs, hSendCs, hSrcCs, hLevCs⟩ := orig.counted
  have hReqSend := orig.epoch.sendEvent
  rw [hOrigLev, hOrigCore] at hReqSend
  rw [hReqSend] at hSendCs
  injection hSendCs with hPairCs; injection hPairCs with hActCs _
  injection hActCs with hECs hPktCs; injection hPktCs with hLCs hFCs hModeCs
  have hLevReq : (r.stateAt s_req (.inl y)).level = l := by rw [← hLevCs, hLCs]
  have hS : r.events.get? s_req = some (.send orig.debit.port (.initiate l f .searching), orig.epoch.sendState) := by
    rw [hModeCs] at hReqSend; exact hReqSend
  have hSrc : W.source orig.debit.port = y := by rw [hECs]; exact hSrcCs
  have hCoreReq : (r.stateAt s_req (.inl y)).core = some f := by
    rcases sent_initiate_advertises_current_tag_or_successor run hS with ⟨hC, _⟩ | ⟨hSucc, _⟩
    · exact hSrc ▸ hC
    · have hS' : l = (r.stateAt s_req (.inl y)).level + 1 := hSrc ▸ hSucc
      omega
  have hPhReq : (r.stateAt s_req (.inl y)).phase = .searching := by
    have h := counted_search_send_searching run hS (by rw [hSrc]; exact hLevReq.symm)
    exact hSrc ▸ h
  by_cases hkLeReq : k_w ≤ s_req
  · exact wave_boundary_winning_report_excludes_searching run distinct onePort hjLe hkLt hlPos
      hEarlier forestA hNoDouble hCRPar hFreshAll hWin hLevW hCoreW hkLeReq (by omega) hLevReq hCoreReq hPhReq
  · have hMonY := hMono y (by omega : s_req ≤ k_w) (by omega)
    rcases eq_or_lt_of_le (show l ≤ (r.stateAt k_w (.inl y)).level by omega) with hLevKwY | hGtKwY
    · have hNoInstY := hNoInstOfEq y (by omega : s_req ≤ k_w) (by omega) (by omega)
      have hCoreKwY : (r.stateAt k_w (.inl y)).core = some f :=
        (metadata_preserved_without_installation run (by omega : s_req ≤ k_w) hNoInstY).1.trans hCoreReq
      by_cases hPhKw : (r.stateAt k_w (.inl y)).phase = .searching
      · exact wave_boundary_winning_report_excludes_searching run distinct onePort hjLe hkLt hlPos
          hEarlier forestA hNoDouble hCRPar hFreshAll hWin hLevW hCoreW (le_refl k_w) (by omega) hLevKwY.symm hCoreKwY hPhKw
      · obtain ⟨r_y, hsLtRy, hRyLeKw, hZeroRy⟩ :=
          leaving_searching_has_zero_reportsDue run (by omega : s_req ≤ k_w) hNoInstY hPhReq hPhKw
        obtain ⟨a_u, haULtRy, orig_u, hReqEq⟩ :=
          wave_boundary_zero_reportsDue_debits_all_counted_sends run (by omega : r_y < a) hsLtRy hEarlier orig.counted hZeroRy
        obtain ⟨c, hcLt, actor, hZeroC, ⟨debC⟩⟩ :=
          repeated_request_debit_requires_earlier_zero_debit run (by omega : a_u < a_bh) orig_u.debit orig.debit
            orig_u.epoch orig.epoch hReqEq (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
        have hDebC : ChildReportDebit r actor c := by
          have hEr := inbox_occurrences_erase W.toLinks run actor c
          rw [debC.head, List.map_cons] at hEr
          exact ⟨debC.port, debC.value, debC.serviceState, _, debC.serviceEvent, hEr.symm, debC.nonparent⟩
        have hPosC := counted_origins_exclude_zero_debit run
          (fun k hk => (hEarlier k (by omega)).ext.boundary.counts)
          (fun act k hk d => (hEarlier k (by omega)).ext.boundary.origins act d) hDebC
        omega
    · obtain ⟨z_y, hsLeZy, hzyLtKw, hLevZyLt, u_zy, q_zy, l_zy, f_zy, m_zy, tl_zy, hEvZy, hHdZy, _, _⟩ :=
        level_threshold_crossing_has_initiate run (by omega : s_req ≤ k_w) (by omega : (r.stateAt s_req (.inl y)).level < l + 1)
          (by omega : l + 1 ≤ (r.stateAt k_w (.inl y)).level)
      have hMonZy := hMono y hsLeZy (by omega)
      have hLevZyEq : (r.stateAt z_y (.inl y)).level = l := by omega
      have hNoInstReqZy := hNoInstOfEq y hsLeZy (by omega) (by omega)
      have hCoreZy : (r.stateAt z_y (.inl y)).core = some f :=
        (metadata_preserved_without_installation run hsLeZy hNoInstReqZy).1.trans hCoreReq
      obtain ⟨m_min, hmMinLe, w_min, q_min, s_c, t_c, hscLtMin, hSrcMin, hSendC, hCoreC⟩ :=
        wave_boundary_fragment_exit_at_connect run distinct onePort hjLe (by omega : z_y < j) hlPos
          hEarlier forestA hNoDouble hCRPar hFreshAll hLevZyEq hCoreZy hEvZy hHdZy
      exact wave_boundary_no_connect_before_winning_report run distinct onePort hjLe hkLt hlPos
        hEarlier forestA hCRPar hFreshAll hWin hLevW hCoreW s_c (by omega) q_min t_c hSendC (by rwa [hSrcMin])

/-- If `(y, j_y)` (`j_y < j ≤ a`) is a `ChangeRootTrigger` in `(l, some f)` (`0 < l`)
whose post-state outbox stages `(e, .changeRoot)` (`W.source e = y`), and
`s_c < j` is a physical `(q_c, .connect l)` send with sender core `some f`, then
there is a strictly earlier `ChangeRoot` service at `(W.target e, st_i)` with
`st_i < s_c` whose `ChangeRootFromParentAt` traces back to a physical send
`s_cr < st_i` staged by `(y, j_y)`. In particular, if `(y, j_y)`'s outgoing
`(e, .changeRoot)` send is `orig_cr.sentAt` for a `ConsumedRoutingInput` at `j`,
then `j < s_c` (contradicting `s_c < j`). -/
theorem wave_boundary_changeRoot_trigger_before_connect_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l f j_y s_c : Nat} {y : Node} {e q_c : Port} {u_y t_c : Config Node Port}
    {p_y : Port} {m_y : Packet} {tail_y : List (Port × Packet)}
    (hjLe : j ≤ a) (hjyLt : j_y < j) (hscLt : s_c < j) (hlPos : 0 < l)
    (hSrcE : W.source e = y)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFreshAll : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hEvY : r.events.get? j_y = some (.internal y (), u_y))
    (hHdY : (r.stateAt j_y (.inl y)).inbox = (p_y, m_y) :: tail_y)
    (hTrigY : ChangeRootTrigger (r.stateAt j_y (.inl y)) p_y m_y)
    (hLevY : (r.stateAt j_y (.inl y)).level = l)
    (hCoreY : (r.stateAt j_y (.inl y)).core = some f)
    (orig_cr : ConsumedRoutingInput W.toLinks r j)
    (hWireCR : orig_cr.wire = e) (hPktCR : orig_cr.packet = .changeRoot)
    (hjyLtScr : j_y < orig_cr.sentAt)
    (hWinY : ∀ k, j_y < k → k ≤ orig_cr.sentAt → (e, Packet.changeRoot) ∈ (r.stateAt k (.inl y)).outbox)
    (hSendC : r.events.get? s_c = some (.send q_c (.connect l), t_c))
    (hCoreC : (r.stateAt s_c (.inl (W.source q_c))).core = some f) : False := by
  let et_y : TriggerNode r l f y j_y := ⟨u_y, p_y, m_y, tail_y, hEvY, hHdY, hTrigY, hLevY, hCoreY⟩
  have hPostY : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
  have hOutY : (e, Packet.changeRoot) ∈ (et_y.postState (.inl y)).outbox := by
    change (e, Packet.changeRoot) ∈ (u_y (.inl y)).outbox
    exact hPostY ▸ hWinY (j_y + 1) (Nat.lt_succ_self j_y) hjyLtScr
  obtain ⟨st_c, hstcLtS, et_c, hOutC⟩ := sent_connect_has_triggerNode run hlPos hSendC hCoreC
  have hPathY := triggerNode_has_path run hjLe hEarlier hCRPar j_y y hjyLt et_y
  have hPathC := triggerNode_has_path run hjLe hEarlier hCRPar st_c (W.source q_c) (by omega) et_c
  have hToList : ∀ {u st}, TriggerPath W r j l f u st →
      ∃ L : List (Node × Nat),
        ∃ u0 st0, L.head? = some (u0, st0) ∧ st0 < j ∧
          Nonempty (TriggerNode r l f u0 st0) ∧ WinningParentReportAt r u0 st0 ∧
          L.getLast? = some (u, st) ∧
          (∀ idx, idx + 1 < L.length →
            ∃ u1 st1 u2 st2 e',
              L[idx]? = some (u1, st1) ∧ L[idx + 1]? = some (u2, st2) ∧
              st1 < j ∧ st2 < j ∧ st1 < st2 ∧
              ∃ (et1 : TriggerNode r l f u1 st1) (_ : TriggerNode r l f u2 st2),
                W.source e' = u1 ∧ W.target e' = u2 ∧
                (e', Packet.changeRoot) ∈ (et1.postState (.inl u1)).outbox ∧
                ∃ orig_step : ConsumedRoutingInput W.toLinks r st2,
                  orig_step.wire = e' ∧ orig_step.packet = .changeRoot ∧ st1 < orig_step.sentAt ∧
                  (∀ k, st1 < k → k ≤ orig_step.sentAt → (e', Packet.changeRoot) ∈ (r.stateAt k (.inl u1)).outbox)) := by
    intro u st hp
    induction hp with
    | @root u' st' hstLt et0 hWin =>
      exact ⟨[(u', st')], u', st', rfl, hstLt, ⟨et0⟩, hWin, rfl, fun idx h => by simp at h⟩
    | @step y1 st1 x1 st2 e' hPrev hst2Lt hLt et1 et2 hSrc hTgt hOut orig_s hWireS hPktS hStLtS hWinS ih =>
      obtain ⟨L, u0, st0, hHd, h0Lt, hEt0, hWin0, hLast, hAdj⟩ := ih
      have hLNe : L ≠ [] := by intro h; rw [h] at hHd; cases hHd
      refine ⟨L ++ [(x1, st2)], u0, st0, ?_, h0Lt, hEt0, hWin0, ?_, ?_⟩
      · cases L with
        | nil => exact (hLNe rfl).elim
        | cons hd tl => exact hHd
      · simp
      · intro idx hIdx
        rw [List.length_append, List.length_singleton] at hIdx
        by_cases hIn : idx + 1 < L.length
        · obtain ⟨ua, sta, ub, stb, ea, h1, h2, hlt1, hlt2, h12, eta, etb, hs, ht, ho, os, ow, op, osl, owin⟩ := hAdj idx hIn
          exact ⟨ua, sta, ub, stb, ea, by rw [List.getElem?_append_left (by omega), h1],
            by rw [List.getElem?_append_left hIn, h2], hlt1, hlt2, h12, eta, etb, hs, ht, ho, os, ow, op, osl, owin⟩
        · have hIdxEq : idx = L.length - 1 := by omega
          have hLastElem : L[idx]? = some (y1, st1) := by
            rw [hIdxEq, ← List.getLast?_eq_getElem?]; exact hLast
          have h1Lt : st1 < j := by
            cases hPrev with
            | root h _ _ => exact h
            | step _ h _ _ _ _ _ _ _ _ _ _ _ => exact h
          exact ⟨y1, st1, x1, st2, e',
            by rw [List.getElem?_append_left (by omega), hLastElem],
            by rw [List.getElem?_append_right (by omega)]; simp [show idx + 1 - L.length = 0 by omega],
            h1Lt, hst2Lt, hLt, et1, et2, hSrc, hTgt, hOut, orig_s, hWireS, hPktS, hStLtS, hWinS⟩
  obtain ⟨L1, u0_1, st0_1, hHd1, h01Lt, ⟨et0_1⟩, hWin1, hLast1, hAdj1⟩ := hToList hPathY
  obtain ⟨L2, u0_2, st0_2, hHd2, h02Lt, ⟨et0_2⟩, hWin2, hLast2, hAdj2⟩ := hToList hPathC
  have hRootEq : u0_1 = u0_2 ∧ st0_1 = st0_2 :=
    wave_boundary_at_most_one_winning_report_per_core run distinct onePort
      (by omega : st0_1 < a) (by omega : st0_2 < a) hEarlier forestA
      (hFreshAll st0_1 h01Lt) (hFreshAll st0_2 h02Lt)
      hWin1 hWin2 et0_1.levelEq et0_2.levelEq et0_1.coreEq et0_2.coreEq
  have hPrefixEq : ∀ k, k < L1.length → k < L2.length → L1[k]? = L2[k]? := by
    intro k
    induction k with
    | zero =>
      intro _ _
      rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?, hHd1, hHd2, hRootEq.1, hRootEq.2]
    | succ k ih =>
      intro hk1 hk2
      have hPrevEq := ih (by omega) (by omega)
      obtain ⟨ua1, sta1, ub1, stb1, ea1, h1a, h1b, _, hstb1Lt, _, eta1, etb1, _, hta1, hoa1, _, _, _, _, _⟩ := hAdj1 k hk1
      obtain ⟨ua2, sta2, ub2, stb2, ea2, h2a, h2b, _, hstb2Lt, _, eta2, etb2, _, hta2, hoa2, _, _, _, _, _⟩ := hAdj2 k hk2
      rw [h1a, h2a] at hPrevEq
      injection hPrevEq with hPair; injection hPair with huEq hstEq
      subst huEq; subst hstEq
      have hPostEq : eta1.postState = eta2.postState := by
        have h := eta1.event.symm.trans eta2.event
        injection h with hP; exact congrArg Prod.snd hP
      have hEdgeEq : ea1 = ea2 := (triggerNode_outbox_unique run eta1 hoa1 (hPostEq ▸ hoa2)).1
      have hNodeEq : ub1 = ub2 := by rw [← hta1, hEdgeEq, hta2]
      subst hNodeEq
      have hStEq : stb1 = stb2 :=
        triggerNode_unique_at_node run hjLe hstb1Lt hstb2Lt hEarlier hNoDouble etb1 etb2
      rw [h1b, h2b, hStEq]
  have hL1Pos : 0 < L1.length := by cases L1 with | nil => cases hHd1 | cons _ _ => simp
  have hL2Pos : 0 < L2.length := by cases L2 with | nil => cases hHd2 | cons _ _ => simp
  have hL1LtL2 : L1.length < L2.length := by
    by_contra hGe
    have hIdxLt1 : L2.length - 1 < L1.length := by omega
    have hEqLast := hPrefixEq (L2.length - 1) hIdxLt1 (by omega)
    have hL2Last : L2[L2.length - 1]? = some (W.source q_c, st_c) := by
      rw [← List.getLast?_eq_getElem?]; exact hLast2
    rw [hL2Last] at hEqLast
    by_cases hStrict : L2.length < L1.length
    · obtain ⟨ua, sta, _, _, ea, h1a, _, _, _, _, eta, _, _, _, hoa, _, _, _, _, _⟩ := hAdj1 (L2.length - 1) (by omega)
      rw [hEqLast] at h1a
      injection h1a with hPair; injection hPair with huEq hstEq
      subst huEq; subst hstEq
      have hPostEq : eta.postState = et_c.postState := by
        have h := eta.event.symm.trans et_c.event
        injection h with hP; exact congrArg Prod.snd hP
      have hPktEq := (triggerNode_outbox_unique run eta hoa (hPostEq ▸ hOutC)).2
      cases hPktEq
    · have hLenEq : L1.length = L2.length := by omega
      have hL1Last : L1[L2.length - 1]? = some (y, j_y) := by
        rw [← hLenEq, ← List.getLast?_eq_getElem?]; exact hLast1
      rw [hL1Last] at hEqLast
      injection hEqLast with hPair; injection hPair with huEq hstEq
      subst huEq; subst hstEq
      have hPostEq : et_y.postState = et_c.postState := by
        have h := et_y.event.symm.trans et_c.event
        injection h with hP; exact congrArg Prod.snd hP
      have hPktEq := (triggerNode_outbox_unique run et_y hOutY (hPostEq ▸ hOutC)).2
      cases hPktEq
  obtain ⟨ua, sta, ub, stb, ea, h2a, _, _, hstbLt, _, eta, _, _, _, hoa, orig_step, hWireStep, hPktStep, hStLtStep, hWinStep⟩ :=
    hAdj2 (L1.length - 1) (by omega)
  have hEqAtEnd := hPrefixEq (L1.length - 1) (by omega) (by omega)
  have hL1Last : L1[L1.length - 1]? = some (y, j_y) := by
    rw [← List.getLast?_eq_getElem?]; exact hLast1
  rw [hL1Last, h2a] at hEqAtEnd
  injection hEqAtEnd with hPair; injection hPair with huEq hstEq
  subst huEq; subst hstEq
  have hPostEq : et_y.postState = eta.postState := by
    have h := et_y.event.symm.trans eta.event
    injection h with hP; exact congrArg Prod.snd hP
  have hEdgeEq : e = ea := (triggerNode_outbox_unique run et_y hOutY (hPostEq ▸ hoa)).1
  subst ea
  rw [← hEdgeEq] at hWinStep
  have hSendEq : orig_cr.sentAt = orig_step.sentAt :=
    triggerNode_unique_send run hlPos hSrcE et_y hjyLtScr hStLtStep
      (by have h := orig_cr.sent; rwa [hWireCR, hPktCR] at h)
      (by have h := orig_step.sent; rwa [← hEdgeEq, hPktStep] at h)
      hWinY hWinStep
  have hServEq : j = stb :=
    orig_cr.same_send_same_service orig_step hSendEq
  omega


end DistributedAlgorithms.GHS.Protocol


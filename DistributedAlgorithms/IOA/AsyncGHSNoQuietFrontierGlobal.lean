import DistributedAlgorithms.IOA.AsyncGHSEventualSpanningMST
import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentGlobal
import DistributedAlgorithms.IOA.AsyncGHSQuietMinimumProbe
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryConnectTracing
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryNoException
import DistributedAlgorithms.IOA.AsyncGHSLogicalParticipationCore
import DistributedAlgorithms.IOA.AsyncGHSReportedWeightOrigin
import DistributedAlgorithms.IOA.AsyncGHSConnectFair

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Helper: in a quiet state (`noSend`, `noRecv`, `live`), any packet placed in
an outbox at step `k ≤ n` is sent on its port at some `a ∈ [k, n)` and
delivered to the peer's inbox at some `d ∈ (a, n)`. -/
private theorem quiet_outbox_sent_and_delivered
    [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n k : Nat} {p : Port} {m : Packet}
    (noSend : ∀ j ≥ n, ∀ e pkt t, r.events.get? j ≠ some (.send e pkt, t))
    (noRecv : ∀ j ≥ n, ∀ e pkt t, r.events.get? j ≠ some (.receive e pkt, t))
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (hkLe : k ≤ n)
    (hOut : (p, m) ∈ (r.stateAt k (.inl (W.source p))).outbox) :
    ∃ a d t u, k ≤ a ∧ a < d ∧ d < n ∧
      r.events.get? a = some (.send p m, t) ∧
      r.events.get? d = some (.receive p m, u) ∧
      WireOccurrenceMatch r p a d := by
  obtain ⟨hWireEmpty, hOutEmpty⟩ := fair_physically_quiet_wire_and_outbox_empty fair
    noRecv noSend (fun j _ i => live j i)
  have hNotAtN : (p, m) ∉ (r.stateAt n (.inl (W.source p))).outbox := by
    rw [hOutEmpty (W.source p)]; simp
  obtain ⟨a, hka, han, t, hSend⟩ := outgoing_disappearance_has_send fair.1 hkLe hOut hNotAtN
  rcases sent_wire_ordinal_pending_or_delivered fair.1 hSend han with hWire | ⟨d, had, hdn, u, hRecv, hMatch⟩
  · exfalso
    have hE := hWireEmpty p
    simp [wirePackets, hE] at hWire
  · exact ⟨a, d, t, u, hka, had, hdn, hSend, hRecv, hMatch⟩

/-- Helper: in a quiet state (`allDef`), any packet delivered to `W.target p` at
`d < n` that is NOT `DeferredAt` at `n` must have been serviced by an
`.internal (W.target p) ()` step at some `j ∈ (d, n)` with `(W.reverse p, m)` at
the head of its inbox. -/
private theorem quiet_delivered_nondeferred_serviced
    (run : r.IsExecution (network W.toLinks))
    {n d : Nat} {p : Port} {m : Packet} {u : Config Node Port}
    (hdLt : d < n)
    (hRecv : r.events.get? d = some (.receive p m, u))
    (allDef : ∀ x q pkt, (q, pkt) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) q pkt)
    (hNotDef : ¬ DeferredAt (W.incident (W.target p)) W.weight
      (r.stateAt n (.inl (W.target p))) (W.reverse p) m) :
    ∃ j t tail, d < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p) (), t) ∧
      (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p, m) :: tail ∧
      (W.reverse p, m) ∉ (t (.inl (W.target p))).inbox := by
  have hPostD : r.stateAt (d + 1) = u := by simp only [Path.stateAt, hRecv]
  have hInD1 : (W.reverse p, m) ∈ (r.stateAt (d + 1) (.inl (W.target p))).inbox := by
    have hPart := (run.2 d _ _ hRecv).2 (.inl (W.target p))
    unfold Participates at hPart
    split at hPart
    · next hAbs =>
      exfalso; revert hAbs
      simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control,
        PointToPoint.listener]
    · rcases hPart with ⟨_, hEq⟩
      rw [hPostD, hEq]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hNotAtN : (W.reverse p, m) ∉ (r.stateAt n (.inl (W.target p))).inbox :=
    fun hMem => hNotDef (allDef (W.target p) (W.reverse p) m hMem)
  have hStep : ∀ k, d + 1 ≤ k → k ≤ n →
      (W.reverse p, m) ∉ (r.stateAt k (.inl (W.target p))).inbox →
      ∃ j t tail, d < j ∧ j < k ∧
        r.events.get? j = some (.internal (W.target p) (), t) ∧
        (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p, m) :: tail ∧
        (W.reverse p, m) ∉ (t (.inl (W.target p))).inbox := by
    intro k hk1 hk2 hNotK
    induction k, hk1 using Nat.le_induction with
    | base => exact (hNotK hInD1).elim
    | succ m' hm' ih =>
      by_cases hInM : (W.reverse p, m) ∈ (r.stateAt m' (.inl (W.target p))).inbox
      · cases hEvM : r.events.get? m' with
        | none =>
          simp only [Path.stateAt, hEvM] at hNotK
          exact (hNotK hInM).elim
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          have hPostM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
          rw [hPostM] at hNotK
          have hPart := (run.2 m' actM uM hEvM).2 (.inl (W.target p))
          unfold Participates at hPart
          split at hPart
          · rw [hPart] at hNotK; exact (hNotK hInM).elim
          · cases actM with
            | send _ _ =>
              rcases hPart with ⟨_, _, _, _, hEq⟩
              rw [hEq] at hNotK; exact (hNotK hInM).elim
            | receive _ _ =>
              rcases hPart with ⟨_, hEq⟩
              rw [hEq] at hNotK
              exact (hNotK (List.mem_append_left _ hInM)).elim
            | invoke _ u' =>
              cases u'
              rcases hPart with ⟨_, hEq⟩
              have hInbEq : (uM (.inl (W.target p))).inbox = (r.stateAt m' (.inl (W.target p))).inbox := by
                rw [hEq]; unfold wakeInput wake
                by_cases hSt : (r.stateAt m' (.inl (W.target p))).stopped = true
                · simp [hSt]
                · simp only [hSt]
                  by_cases hPh : (r.stateAt m' (.inl (W.target p))).phase = .asleep
                  · simp only [hPh, ↓reduceIte]
                    cases least W.weight (W.incident (W.target p)) <;> rfl
                  · simp [hPh]
              rw [hInbEq] at hNotK; exact (hNotK hInM).elim
            | stop _ =>
              rcases hPart with ⟨_, hEq⟩
              rw [hEq] at hNotK; exact (hNotK hInM).elim
            | respond _ x => exact x.elim
            | internal y _ =>
              rcases hPart with ⟨rfl, _, _, hNeInb, _, hEq⟩
              cases hInb : (r.stateAt m' (.inl (W.target p))).inbox with
              | nil => exact (hNeInb hInb).elim
              | cons hd tl =>
                rw [hInb] at hInM
                rcases List.mem_cons.mp hInM with hHd | hTl
                · subst hHd
                  exact ⟨m', uM, tl, by omega, Nat.lt_succ_self m', hEvM, hInb, hNotK⟩
                · exfalso
                  have hSub : ∀ s : State Port, ∀ q pkt,
                      (W.reverse p, m) ∈ s.inbox →
                      (W.reverse p, m) ∈ (dispatch (W.incident (W.target p)) W.weight s q pkt).inbox := by
                    intro s q pkt hMem
                    have hWakeInb : ∀ s' : State Port, (wake (W.incident (W.target p)) W.weight s').inbox = s'.inbox := by
                      intro s'; unfold wake; split_ifs
                      · cases least W.weight (W.incident (W.target p)) <;> rfl
                      · rfl
                    have hDeferInb : ∀ s' : State Port, ∀ q' pkt',
                        (W.reverse p, m) ∈ s'.inbox → (W.reverse p, m) ∈ (defer s' q' pkt').inbox := by
                      intro s' q' pkt' h; exact List.mem_append_left _ h
                    have hRelayInb : ∀ s' : State Port, (relayReport s').inbox = s'.inbox := by
                      intro s'; unfold relayReport; split_ifs
                      · cases s'.parent <;> rfl
                      · rfl
                    have hProbeInb : ∀ s' : State Port, (probe (W.incident (W.target p)) W.weight s').inbox = s'.inbox := by
                      intro s'; unfold probe
                      cases least W.weight (List.filter (fun e => s'.status e == Status.basic) (W.incident (W.target p))) with
                      | none => exact hRelayInb _
                      | some _ => rfl
                    have hFollowInb : ∀ s' : State Port, (followBest s').inbox = s'.inbox := by
                      intro s'; unfold followBest
                      cases s'.bestHop with
                      | none => rfl
                      | some _ => dsimp only; split_ifs <;> rfl
                    have hUpdInb : ∀ s' : State Port, ∀ q' w', (updateBest s' q' w').inbox = s'.inbox := by
                      intro s' q' w'; unfold updateBest; split_ifs <;> rfl
                    have hRejInb : ∀ s' : State Port, ∀ q', (rejectBasic s' q').inbox = s'.inbox := by
                      intro s' q'; unfold rejectBasic; split_ifs <;> rfl
                    cases pkt with
                    | connect _ =>
                      unfold dispatch receiveConnect; dsimp only
                      split
                      · cases (wake (W.incident (W.target p)) W.weight s).core with
                        | none => simpa [select, hWakeInb] using hMem
                        | some _ => dsimp only; split <;> simpa [emit, select, hWakeInb] using hMem
                      · split
                        · exact hDeferInb _ _ _ (by simpa [hWakeInb] using hMem)
                        · simpa [emit, hWakeInb] using hMem
                    | initiate _ _ m_i =>
                      unfold dispatch receiveInitiate; dsimp only
                      cases m_i
                      · simp only [↓reduceIte]; rw [hProbeInb]; exact hMem
                      · simp only [reduceCtorEq, ↓reduceIte]; exact hMem
                    | test _ _ =>
                      unfold dispatch receiveTest; dsimp only
                      split
                      · exact hDeferInb _ _ _ (by simpa [hWakeInb] using hMem)
                      · split
                        · simpa [emit, hWakeInb] using hMem
                        · split
                          · rw [hProbeInb, hRejInb, hWakeInb]; exact hMem
                          · simpa [emit, hRejInb, hWakeInb] using hMem
                    | accept =>
                      unfold dispatch; rw [hRelayInb, hUpdInb]; exact hMem
                    | reject =>
                      unfold dispatch; rw [hProbeInb, hRejInb]; exact hMem
                    | report _ =>
                      unfold dispatch receiveReport; dsimp only
                      split_ifs
                      · rw [hRelayInb, hUpdInb]; exact hMem
                      · exact hDeferInb _ _ _ hMem
                      · rw [hFollowInb]; exact hMem
                      · exact hMem
                      · exact hMem
                    | changeRoot =>
                      unfold dispatch; rw [hFollowInb]; exact hMem
                  have hEff := service_head_effect run.2 hEvM hInb
                  rw [hEff] at hNotK
                  exact hNotK (hSub _ _ _ hTl)
      · obtain ⟨j, t, tail, h1, h2, h3, h4, h5⟩ := ih (by omega) hInM
        exact ⟨j, t, tail, h1, h2.trans (Nat.lt_succ_self m'), h3, h4, h5⟩
  exact hStep n (Nat.succ_le_of_lt hdLt) le_rfl hNotAtN

/-- Under `WaveBoundaryCertificate`, a `ChildReportDebit` at `m > j_x` (where
`j_x` installed at `x`) cannot debit a `CountedSearchSend` from strictly before
`j_x`. -/
theorem wave_boundary_no_stale_child_report_debit [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {x : Node} {j_x m : Nat}
    (hjLtM : j_x < m)
    (hInst : ∃ p, InstallsOn r x j_x p)
    (orig : CountedDebitOrigin W.toLinks r x m) :
    j_x < orig.epoch.requestSend := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hTrig := wave_boundary_trigger_global run minimum distinct onePort
  have hForest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic :=
    fun k => minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort k)
  by_contra hNotGt
  have hReqLe : orig.epoch.requestSend ≤ j_x := Nat.le_of_not_gt hNotGt
  have hReqNe : orig.epoch.requestSend ≠ j_x := by
    intro hEq
    obtain ⟨p, u_i, l_i, f_i, m_i, tl_i, hEvI, _⟩ := hInst
    obtain ⟨q_s, l_s, f_s, t_s, hEvS, _⟩ := orig.counted
    rw [hEq, hEvI] at hEvS; cases hEvS
  have hReqLt : orig.epoch.requestSend < j_x := lt_of_le_of_ne hReqLe hReqNe
  classical
  have hExInst : ∃ k, orig.epoch.requestSend < k ∧ ∃ p, InstallsOn r x k p :=
    ⟨j_x, hReqLt, hInst⟩
  let k_ex := Nat.find hExInst
  obtain ⟨hReqLtEx, p_ex, u_ex, l_ex, f_ex, m_ex, tl_ex, hEvEx, hHdEx⟩ := Nat.find_spec hExInst
  have hExLeJx : k_ex ≤ j_x := Nat.find_min' hExInst ⟨hReqLt, hInst⟩
  have hNoInstEx : NoInstallation r x (orig.epoch.requestSend + 1) k_ex := by
    intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ hHdZ
    exact Nat.find_min hExInst hz2 ⟨by omega, q_z, u_z, l_z, f_z, m_z, tl_z, hEvZ, hHdZ⟩
  obtain ⟨q_s, l_s, f_s, t_s, hEvS, hSrcS, hLevS⟩ := orig.counted
  have hEqLF : l_s = orig.epoch.level ∧ f_s = orig.epoch.core := by
    have h1 := orig.epoch.sendEvent
    rw [hEvS] at h1
    have h2 := Packet.initiate.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj h1)).1).2
    exact ⟨h2.1, h2.2.1⟩
  have hCoreS : (r.stateAt orig.epoch.requestSend (.inl x)).core = some f_s := by
    have hTag := sent_initiate_advertises_current_tag_or_successor run hEvS
    rw [hSrcS] at hTag
    rcases hTag with ⟨hC, _⟩ | ⟨hSucc, _, _⟩
    · exact hC
    · omega
  have hPosS : 0 < l_s := by
    obtain ⟨_, _, _, _, _, _, hL⟩ := sent_initiate_has_seed run hEvS
    omega
  have hPostReq : (r.stateAt (orig.epoch.requestSend + 1) (.inl x)).level = l_s ∧
      (r.stateAt (orig.epoch.requestSend + 1) (.inl x)).core = some f_s := by
    have hPost : r.stateAt (orig.epoch.requestSend + 1) = t_s := by simp only [Path.stateAt, hEvS]
    have hPart := (run.2 orig.epoch.requestSend _ _ hEvS).2 (.inl x)
    unfold Participates at hPart
    split at hPart
    · rw [hPost, hPart]; exact ⟨hLevS.symm, hCoreS⟩
    · rcases hPart with ⟨_, _, _, _, hEq⟩
      rw [hPost, hEq]; exact ⟨hLevS.symm, hCoreS⟩
  have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hReqLtEx) hNoInstEx
  have hLevEx : (r.stateAt k_ex (.inl x)).level = l_s := hMeta.2.1.trans hPostReq.1
  have hCoreEx : (r.stateAt k_ex (.inl x)).core = some f_s := hMeta.1.trans hPostReq.2
  obtain ⟨m_min, hmLeEx, w_min, q_min, s_c, t_c, hscLtM, hSrcQ, hSendC, hCoreC⟩ :=
    wave_boundary_fragment_exit_at_connect run distinct onePort
      (a := m + 1) (j := m + 1) le_rfl (by omega) hPosS
      (fun b _ => hCert b) (hForest (m + 1))
      (fun k _ => (hTrig k).1) (fun k _ => (hTrig k).2.1) (fun k _ => (hTrig k).2.2)
      hLevEx hCoreEx hEvEx hHdEx
  subst hSrcQ
  obtain ⟨k_w, hkwLtSc, x_w, hWinW, hLevW, hCoreW⟩ :=
    wave_boundary_connect_has_earlier_winning_report run (a := m + 1) (j := m + 1)
      le_rfl (by omega) hPosS (fun b _ => hCert b) (fun k _ => (hTrig k).2.1) hSendC hCoreC
  exact wave_boundary_winning_report_excludes_counted_debit run distinct onePort
    (a := m + 1) (j := m + 1) le_rfl (by omega) (Nat.lt_succ_self m) (by omega) hPosS
    (fun b _ => hCert b) (hForest (m + 1))
    (fun k _ => (hTrig k).1) (fun k _ => (hTrig k).2.1) (fun k _ => (hTrig k).2.2)
    hWinW hLevW hCoreW orig hEqLF.1.symm hEqLF.2.symm

private def isSearchInit (xm : Port × Packet) : Bool :=
  match xm.2 with
  | .initiate _ _ .searching => true
  | _ => false

open Classical in
theorem searching_epoch_positive_reportsDue_has_more_sends_than_debits
    (run : r.IsExecution (network W.toLinks))
    {x : Node} {j_x n L f : Nat} {p_x : Port} {u_x : Config Node Port} {tl_x : List (Port × Packet)}
    (hjLt : j_x < n)
    (hOwn : W.source p_x = x)
    (hEvJ : r.events.get? j_x = some (.internal x (), u_x))
    (hHdJ : (r.stateAt j_x (.inl x)).inbox = (p_x, .initiate L f .searching) :: tl_x)
    (hNoInst : NoInstallation r x (j_x + 1) n)
    (hDueZero : (r.stateAt j_x (.inl x)).reportsDue = 0)
    (hPosDebit : ∀ m < n, ChildReportDebit r x m → 0 < (r.stateAt m (.inl x)).reportsDue)
    (hOutEmpty : (r.stateAt n (.inl x)).outbox = [])
    (hPosDue : 0 < (r.stateAt n (.inl x)).reportsDue) :
    ((List.range' (j_x + 1) (n - (j_x + 1))).filter (fun k =>
      decide (∃ q w t tl, q ≠ p_x ∧
        r.events.get? k = some (.internal x (), t) ∧
        (r.stateAt k (.inl x)).inbox = (q, .report w) :: tl))).length <
    ((List.range' (j_x + 1) (n - (j_x + 1))).filter (fun k =>
      decide (∃ q l' f' t, W.source q = x ∧
        r.events.get? k = some (.send q (.initiate l' f' .searching), t)))).length := by
  classical
  let isDebit (k : Nat) : Bool :=
    decide (∃ q w t tl, q ≠ p_x ∧
      r.events.get? k = some (.internal x (), t) ∧
      (r.stateAt k (.inl x)).inbox = (q, .report w) :: tl)
  let isSend (k : Nat) : Bool :=
    decide (∃ q l' f' t, W.source q = x ∧
      r.events.get? k = some (.send q (.initiate l' f' .searching), t))
  have hParAt : ∀ k, j_x + 1 ≤ k → k ≤ n → (r.stateAt k (.inl x)).parent = some p_x := by
    intro k hk1 hk2
    have hMeta := metadata_preserved_without_installation run hk1
      (fun z hz1 hz2 => hNoInst z hz1 (hz2.trans_le hk2))
    have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvJ]
    have hEffJ := service_head_effect run.2 hEvJ hHdJ
    have hStart : (r.stateAt (j_x + 1) (.inl x)).parent = some p_x := by
      rw [hPostJ, hEffJ]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j_x (.inl x)).status e == Status.basic) (W.incident x)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    exact hMeta.2.2.trans hStart
  have hInv : ∀ k, j_x + 1 ≤ k → k ≤ n →
      (r.stateAt k (.inl x)).reportsDue +
        ((List.range' (j_x + 1) (k - (j_x + 1))).filter isDebit).length ≤
      (r.stateAt k (.inl x)).outbox.countP isSearchInit +
        ((List.range' (j_x + 1) (k - (j_x + 1))).filter isSend).length := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, List.range'_zero, List.filter_nil, List.length_nil, Nat.add_zero]
      have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvJ]
      have hEffJ := service_head_effect run.2 hEvJ hHdJ
      have hPartJ := (run.2 j_x _ _ hEvJ).2 (.inl x)
      have hEmptyJ : (r.stateAt j_x (.inl x)).outbox = [] := by
        unfold Participates at hPartJ
        split at hPartJ
        · next hAbs =>
          exfalso; revert hAbs
          simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
        · exact hPartJ.2.2.2.2.1
      rw [hPostJ, hEffJ]
      simp only [dispatch, receiveInitiate, ↓reduceIte]
      have hProbeCount : ∀ s : State Port,
          (probe (W.incident x) W.weight s).reportsDue = s.reportsDue ∧
          (probe (W.incident x) W.weight s).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
        intro s; unfold probe
        cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident x)) with
        | none =>
          unfold relayReport; split_ifs
          · cases s.parent with
            | none => exact ⟨rfl, rfl⟩
            | some _ => simp [emit, List.countP_append, isSearchInit]
          · exact ⟨rfl, rfl⟩
        | some _ => simp [emit, List.countP_append, isSearchInit]
      rw [(hProbeCount _).1, (hProbeCount _).2, hEmptyJ, hDueZero]
      simp only [Nat.zero_add, List.nil_append, List.countP_map]
      exact le_of_eq (List.countP_eq_length.mpr (fun _ _ => rfl)).symm
    | succ m hm ih =>
      have hRange : List.range' (j_x + 1) (m + 1 - (j_x + 1)) =
          List.range' (j_x + 1) (m - (j_x + 1)) ++ [m] := by
        have h := List.range'_append (s := j_x + 1) (m := m - (j_x + 1)) (n := 1) (step := 1)
        simp only [List.range'_one, Nat.one_mul, show m - (j_x + 1) + 1 = m + 1 - (j_x + 1) by omega,
          show j_x + 1 + (m - (j_x + 1)) = m by omega] at h
        exact h.symm
      rw [hRange, List.filter_append, List.length_append, List.filter_append, List.length_append]
      have hIH := ih (by omega)
      have hSGe : 0 ≤ ([m].filter isSend).length := Nat.zero_le _
      cases hEvM : r.events.get? m with
      | none =>
        simp only [Path.stateAt, hEvM]
        have hD0 : ([m].filter isDebit).length = 0 := by
          have hF : isDebit m = false := by simp [isDebit, hEvM]
          simp [hF]
        omega
      | some ap =>
        rcases ap with ⟨actM, uM⟩
        have hPostM : r.stateAt (m + 1) = uM := by simp only [Path.stateAt, hEvM]
        rw [hPostM]
        have hPartM := (run.2 m actM uM hEvM).2 (.inl x)
        unfold Participates at hPartM
        split at hPartM
        · rw [hPartM]
          have hD0 : ([m].filter isDebit).length = 0 := by
            next hAbs =>
            simp only [List.filter_cons, List.filter_nil]
            split_ifs with hD
            · exfalso
              simp only [isDebit, decide_eq_true_eq] at hD
              rcases hD with ⟨_, _, _, _, _, hEv', _⟩
              rw [hEvM] at hEv'
              have hA := (Prod.mk.inj (Option.some.inj hEv')).1
              subst hA
              revert hAbs
              simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
            · rfl
          omega
        · cases actM with
          | send q pkt =>
            rcases hPartM with ⟨hSrcQ, _, tlO, hHdOut, hEq⟩
            have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM]
            rw [hEq]; dsimp only
            cases pkt with
            | initiate l' f' mode' =>
              cases mode' with
              | searching =>
                have hS1 : ([m].filter isSend).length = 1 := by
                  have hTrue : isSend m = true := by
                    simp only [isSend, decide_eq_true_eq]
                    exact ⟨q, l', f', uM, hSrcQ, hEvM⟩
                  simp only [List.filter_cons, hTrue, ↓reduceIte, List.filter_nil, List.length_singleton]
                have hCnt : (r.stateAt m (.inl x)).outbox.countP isSearchInit =
                    tlO.countP isSearchInit + 1 := by
                  rw [hHdOut, List.countP_cons]; rfl
                omega
              | settled =>
                have hCnt : (r.stateAt m (.inl x)).outbox.countP isSearchInit =
                    tlO.countP isSearchInit := by
                  rw [hHdOut]; simp [isSearchInit]
                omega
            | connect _ | test _ _ | accept | reject | report _ | changeRoot =>
              have hCnt : (r.stateAt m (.inl x)).outbox.countP isSearchInit =
                  tlO.countP isSearchInit := by
                rw [hHdOut]; simp [isSearchInit]
              omega
          | receive _ _ =>
            rcases hPartM with ⟨_, hEq⟩
            have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM]
            rw [hEq]; dsimp only; omega
          | stop _ =>
            rcases hPartM with ⟨_, hEq⟩
            have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM]
            rw [hEq]; dsimp only; omega
          | respond _ x' => exact x'.elim
          | invoke _ x' =>
            cases x'
            rcases hPartM with ⟨_, hEq⟩
            have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM]
            rw [hEq]
            have hWakePres : (wakeInput W.toLinks x (r.stateAt m (.inl x))).reportsDue ≤
                (r.stateAt m (.inl x)).reportsDue ∧
                (r.stateAt m (.inl x)).outbox.countP isSearchInit ≤
                (wakeInput W.toLinks x (r.stateAt m (.inl x))).outbox.countP isSearchInit := by
              unfold wakeInput wake
              by_cases hSt : (r.stateAt m (.inl x)).stopped = true
              · simp [hSt]
              · simp only [hSt]
                by_cases hPh : (r.stateAt m (.inl x)).phase = .asleep
                · simp only [hPh, ↓reduceIte]
                  cases least W.weight (W.incident x) with
                  | none => exact ⟨le_rfl, le_rfl⟩
                  | some _ => simp [emit, select]
                · simp [hPh]
            omega
          | internal y _ =>
            rcases hPartM with ⟨hYx, _, _, hNeInb, _, hEq⟩
            subst y
            cases hInb : (r.stateAt m (.inl x)).inbox with
            | nil => exact (hNeInb hInb).elim
            | cons hd tl =>
              rcases hd with ⟨q_in, pkt_in⟩
              have hEff := service_head_effect run.2 hEvM hInb
              rw [hEff]
              cases pkt_in with
              | initiate l_i f_i m_i =>
                exact (hNoInst m hm (by omega) uM q_in l_i f_i m_i tl hEvM hInb).elim
              | connect l_c =>
                have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM, hInb]
                let s0 : State Port := {r.stateAt m (.inl x) with inbox := tl}
                change (dispatch (W.incident x) W.weight s0 q_in (.connect l_c)).reportsDue + _ ≤
                  (dispatch (W.incident x) W.weight s0 q_in (.connect l_c)).outbox.countP isSearchInit + _
                have hWakePres : (wake (W.incident x) W.weight s0).reportsDue ≤ s0.reportsDue ∧
                    s0.outbox.countP isSearchInit ≤ (wake (W.incident x) W.weight s0).outbox.countP isSearchInit := by
                  unfold wake; split_ifs
                  · cases least W.weight (W.incident x) with
                    | none => exact ⟨le_rfl, le_rfl⟩
                    | some _ => simp [emit, select, isSearchInit]
                  · exact ⟨le_rfl, le_rfl⟩
                have hs0R : s0.reportsDue = (r.stateAt m (.inl x)).reportsDue := rfl
                have hs0O : s0.outbox = (r.stateAt m (.inl x)).outbox := rfl
                unfold dispatch receiveConnect; dsimp only
                split
                · cases (wake (W.incident x) W.weight s0).core with
                  | none => simp only [select]; rw [hs0R, hs0O] at hWakePres; omega
                  | some _ =>
                    dsimp only; split
                    · simp only [emit, select, List.countP_append, List.countP_cons, List.countP_nil, isSearchInit, ↓reduceIte]
                      rw [hs0R, hs0O] at hWakePres; omega
                    · simp only [emit, select, List.countP_append, List.countP_cons, List.countP_nil, isSearchInit, Bool.false_eq_true, ↓reduceIte]
                      rw [hs0R, hs0O] at hWakePres; omega
                · split
                  · simp only [defer]; rw [hs0R, hs0O] at hWakePres; omega
                  · simp only [emit, List.countP_append, List.countP_cons, List.countP_nil, isSearchInit]
                    rw [hs0R, hs0O] at hWakePres; omega
              | test l_t f_t =>
                have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM, hInb]
                let s0 : State Port := {r.stateAt m (.inl x) with inbox := tl}
                change (dispatch (W.incident x) W.weight s0 q_in (.test l_t f_t)).reportsDue + _ ≤
                  (dispatch (W.incident x) W.weight s0 q_in (.test l_t f_t)).outbox.countP isSearchInit + _
                have hWakePres : (wake (W.incident x) W.weight s0).reportsDue ≤ s0.reportsDue ∧
                    s0.outbox.countP isSearchInit ≤ (wake (W.incident x) W.weight s0).outbox.countP isSearchInit := by
                  unfold wake; split_ifs
                  · cases least W.weight (W.incident x) with
                    | none => exact ⟨le_rfl, le_rfl⟩
                    | some _ => simp [emit, select, isSearchInit]
                  · exact ⟨le_rfl, le_rfl⟩
                have hs0R : s0.reportsDue = (r.stateAt m (.inl x)).reportsDue := rfl
                have hs0O : s0.outbox = (r.stateAt m (.inl x)).outbox := rfl
                have hProbePres : ∀ s : State Port,
                    (probe (W.incident x) W.weight s).reportsDue = s.reportsDue ∧
                    (probe (W.incident x) W.weight s).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                  intro s; unfold probe
                  cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident x)) with
                  | none =>
                    unfold relayReport; split_ifs
                    · cases s.parent with
                      | none => exact ⟨rfl, rfl⟩
                      | some _ => simp [emit, isSearchInit]
                    · exact ⟨rfl, rfl⟩
                  | some _ => simp [emit, isSearchInit]
                have hRejPres : ∀ s : State Port,
                    (rejectBasic s q_in).reportsDue = s.reportsDue ∧
                    (rejectBasic s q_in).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                  intro s; unfold rejectBasic; split_ifs <;> exact ⟨rfl, rfl⟩
                unfold dispatch receiveTest; dsimp only
                split
                · simp only [defer]; rw [hs0R, hs0O] at hWakePres; omega
                · split
                  · simp only [emit, List.countP_append, List.countP_cons, List.countP_nil, isSearchInit]
                    rw [hs0R, hs0O] at hWakePres; omega
                  · split
                    · rw [(hProbePres _).1, (hProbePres _).2, (hRejPres _).1, (hRejPres _).2]
                      rw [hs0R, hs0O] at hWakePres; omega
                    · simp only [emit, List.countP_append, List.countP_cons, List.countP_nil, isSearchInit]
                      rw [(hRejPres _).1, (hRejPres _).2]
                      rw [hs0R, hs0O] at hWakePres; omega
              | accept =>
                have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM, hInb]
                have hRelay : ∀ s : State Port,
                    (relayReport s).reportsDue = s.reportsDue ∧
                    (relayReport s).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                  intro s; unfold relayReport; split_ifs
                  · cases s.parent with
                    | none => exact ⟨rfl, rfl⟩
                    | some _ => simp [emit, isSearchInit]
                  · exact ⟨rfl, rfl⟩
                have hUpd : ∀ s : State Port, ∀ q' w',
                    (updateBest s q' w').reportsDue = s.reportsDue ∧
                    (updateBest s q' w').outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                  intro s q' w'; unfold updateBest; split_ifs <;> exact ⟨rfl, rfl⟩
                simp only [dispatch]
                rw [(hRelay _).1, (hRelay _).2, (hUpd _ _ _).1, (hUpd _ _ _).2]
                dsimp only; omega
              | reject =>
                have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM, hInb]
                have hProbePres : ∀ s : State Port,
                    (probe (W.incident x) W.weight s).reportsDue = s.reportsDue ∧
                    (probe (W.incident x) W.weight s).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                  intro s; unfold probe
                  cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident x)) with
                  | none =>
                    unfold relayReport; split_ifs
                    · cases s.parent with
                      | none => exact ⟨rfl, rfl⟩
                      | some _ => simp [emit, isSearchInit]
                    · exact ⟨rfl, rfl⟩
                  | some _ => simp [emit, isSearchInit]
                have hRejPres : ∀ s : State Port,
                    (rejectBasic s q_in).reportsDue = s.reportsDue ∧
                    (rejectBasic s q_in).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                  intro s; unfold rejectBasic; split_ifs <;> exact ⟨rfl, rfl⟩
                simp only [dispatch]
                rw [(hProbePres _).1, (hProbePres _).2, (hRejPres _).1, (hRejPres _).2]
                dsimp only; omega
              | report w_r =>
                have hParM : (r.stateAt m (.inl x)).parent = some p_x := hParAt m hm (by omega)
                by_cases hNeP : q_in ≠ p_x
                · have hD1 : ([m].filter isDebit).length = 1 := by
                    have hTrue : isDebit m = true := by
                      simp only [isDebit, decide_eq_true_eq]
                      exact ⟨q_in, w_r, uM, tl, hNeP, hEvM, hInb⟩
                    simp [hTrue]
                  have hRelay : ∀ s : State Port,
                      (relayReport s).reportsDue = s.reportsDue ∧
                      (relayReport s).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                    intro s; unfold relayReport; split_ifs
                    · cases s.parent with
                      | none => exact ⟨rfl, rfl⟩
                      | some _ => simp [emit, isSearchInit]
                    · exact ⟨rfl, rfl⟩
                  have hUpd : ∀ s : State Port, ∀ q' w',
                      (updateBest s q' w').reportsDue = s.reportsDue ∧
                      (updateBest s q' w').outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                    intro s q' w'; unfold updateBest; split_ifs <;> exact ⟨rfl, rfl⟩
                  have hParNe : (r.stateAt m (.inl x)).parent ≠ some q_in := by
                    rw [hParM]; intro hEq; exact hNeP (Option.some.inj hEq).symm
                  simp only [dispatch, receiveReport, ite_eq_left hParNe]
                  rw [(hRelay _).1, (hRelay _).2, (hUpd _ _ _).1, (hUpd _ _ _).2]
                  dsimp only
                  have hPosM : 0 < (r.stateAt m (.inl x)).reportsDue :=
                    hPosDebit m (by omega) ⟨q_in, w_r, uM, tl, hEvM, hInb, hParNe⟩
                  omega
                · have hEqP : q_in = p_x := not_not.mp hNeP
                  subst hEqP
                  have hD0 : ([m].filter isDebit).length = 0 := by
                    simp only [List.filter_cons, List.filter_nil]
                    split_ifs with hD
                    · exfalso
                      simp only [isDebit, decide_eq_true_eq] at hD
                      rcases hD with ⟨q', _, _, _, hNe, hEv', hHd'⟩
                      rw [hEvM] at hEv'; rw [hInb] at hHd'
                      exact hNe (Prod.mk.inj (List.cons.inj hHd').1).1.symm
                    · rfl
                  have hParEq : ¬ (r.stateAt m (.inl x)).parent ≠ some q_in := by
                    rw [hParM]; exact not_not.mpr rfl
                  have hFollow : ∀ s : State Port,
                      (followBest s).reportsDue = s.reportsDue ∧
                      (followBest s).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                    intro s; unfold followBest
                    cases s.bestHop with
                    | none => exact ⟨rfl, rfl⟩
                    | some _ => dsimp only; split_ifs <;> simp [emit, select, isSearchInit]
                  simp only [dispatch, receiveReport, ite_eq_right hParEq]
                  split_ifs
                  · simp only [defer]; omega
                  · rw [(hFollow _).1, (hFollow _).2]; simp only; omega
                  · simp only; omega
                  · simp only; omega
              | changeRoot =>
                have hD0 : ([m].filter isDebit).length = 0 := by simp [isDebit, hEvM, hInb]
                have hFollow : ∀ s : State Port,
                    (followBest s).reportsDue = s.reportsDue ∧
                    (followBest s).outbox.countP isSearchInit = s.outbox.countP isSearchInit := by
                  intro s; unfold followBest
                  cases s.bestHop with
                  | none => exact ⟨rfl, rfl⟩
                  | some _ => dsimp only; split_ifs <;> simp [emit, select, isSearchInit]
                simp only [dispatch]
                rw [(hFollow _).1, (hFollow _).2]; simp only; omega
  have hAtN := hInv n hjLt le_rfl
  rw [hOutEmpty] at hAtN
  simp only [List.countP_nil, Nat.zero_add] at hAtN
  dsimp only [isDebit, isSend] at hAtN
  omega

/-- Under `WaveBoundaryCertificate` (`QuietSettledWaveAt`), any node not in
`.searching` has `reportsDue = 0`. -/
theorem wave_boundary_nonsearching_reportsDue_zero [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ k x, (r.stateAt k (.inl x)).phase ≠ .searching → (r.stateAt k (.inl x)).reportsDue = 0 := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  intro k
  induction k with
  | zero =>
    intro x _
    have hInit : r.start (.inl x) = initial := run.1 (.inl x)
    simp [Path.stateAt, hInit, initial]
  | succ m ih =>
    intro x hNotS
    cases hEv : r.events.get? m with
    | none =>
      simp only [Path.stateAt, hEv] at hNotS ⊢
      exact ih x hNotS
    | some ap =>
      rcases ap with ⟨act, u⟩
      have hPost : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
      rw [hPost] at hNotS ⊢
      have hPart := (run.2 m act u hEv).2 (.inl x)
      unfold Participates at hPart
      split at hPart
      · rw [hPart] at hNotS ⊢; exact ih x hNotS
      · cases act with
        | send _ _ => rcases hPart with ⟨_, _, _, _, hEq⟩; rw [hEq] at hNotS ⊢; exact ih x hNotS
        | receive _ _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hNotS ⊢; exact ih x hNotS
        | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hNotS ⊢; exact ih x hNotS
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPart with ⟨_, hEq⟩
          rw [hEq] at hNotS ⊢
          unfold wakeInput wake at hNotS ⊢
          by_cases hSt : (r.stateAt m (.inl x)).stopped = true
          · simp only [hSt, ↓reduceIte] at hNotS ⊢; exact ih x hNotS
          · simp only [hSt] at hNotS ⊢
            by_cases hPh : (r.stateAt m (.inl x)).phase = .asleep
            · simp only [hPh, ↓reduceIte] at hNotS ⊢
              cases least W.weight (W.incident x) with
              | none => exact ih x (by rw [hPh]; decide)
              | some _ => rfl
            · simp only [hPh, ↓reduceIte] at hNotS ⊢; exact ih x hNotS
        | internal y _ =>
          rcases hPart with ⟨hYx, _, _, hNeInb, _, _⟩
          subst y
          cases hInb : (r.stateAt m (.inl x)).inbox with
          | nil => exact (hNeInb hInb).elim
          | cons hd tl =>
            rcases hd with ⟨q, pkt⟩
            have hEff := service_head_effect run.2 hEv hInb
            rw [hEff] at hNotS ⊢
            have hRelay : ∀ s : State Port,
                (relayReport s).phase ≠ .searching →
                (s.phase ≠ .searching → s.reportsDue = 0) →
                (relayReport s).reportsDue = 0 := by
              intro s hNS hIH
              unfold relayReport at hNS ⊢
              split_ifs at hNS ⊢ with hReady
              · cases s.parent <;> exact hReady.1
              · exact hIH hNS
            have hProbe : ∀ s : State Port,
                (probe (W.incident x) W.weight s).phase ≠ .searching →
                (s.phase ≠ .searching → s.reportsDue = 0) →
                (probe (W.incident x) W.weight s).reportsDue = 0 := by
              intro s hNS hIH
              unfold probe at hNS ⊢
              cases hLst : least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident x)) with
              | none => rw [hLst] at hNS; exact hRelay {s with testing := none} hNS hIH
              | some _ => rw [hLst] at hNS; exact hIH hNS
            have hWake : ∀ s : State Port,
                (s.phase ≠ .searching → s.reportsDue = 0) →
                (wake (W.incident x) W.weight s).phase ≠ .searching →
                (wake (W.incident x) W.weight s).reportsDue = 0 := by
              intro s hIH hNS
              unfold wake at hNS ⊢
              by_cases hPh : s.phase = .asleep
              · simp only [hPh, ↓reduceIte] at hNS ⊢
                cases least W.weight (W.incident x) with
                | none => exact hIH (by rw [hPh]; decide)
                | some _ => rfl
              · simp only [hPh, ↓reduceIte] at hNS ⊢; exact hIH hNS
            let s0 : State Port := {r.stateAt m (.inl x) with inbox := tl}
            have hs0IH : s0.phase ≠ .searching → s0.reportsDue = 0 := ih x
            change (dispatch (W.incident x) W.weight s0 q pkt).phase ≠ .searching at hNotS
            change (dispatch (W.incident x) W.weight s0 q pkt).reportsDue = 0
            cases pkt with
            | initiate l f mode =>
              cases mode with
              | searching =>
                unfold dispatch receiveInitiate at hNotS ⊢
                simp only [↓reduceIte] at hNotS ⊢
                exact hProbe _ hNotS (fun h => (h rfl).elim)
              | settled =>
                exact ((hCert m).ext.quietWave x q l f u tl hEv hInb).2
            | connect l_c =>
              unfold dispatch receiveConnect at hNotS ⊢; dsimp only at hNotS ⊢
              split at hNotS
              · split
                · cases hC : (wake (W.incident x) W.weight s0).core with
                  | none => rw [hC] at hNotS; exact hWake s0 hs0IH hNotS
                  | some _ =>
                    rw [hC] at hNotS; dsimp only at hNotS ⊢
                    split at hNotS
                    · next hS => exact (hNotS hS).elim
                    · next hNS => simp only [ite_eq_right hNS]; exact hWake s0 hs0IH hNS
                · omega
              · split
                · omega
                · split at hNotS
                  · next hB => simp only [ite_eq_left hB]; exact hWake s0 hs0IH hNotS
                  · next hNB => simp only [ite_eq_right hNB]; exact hWake s0 hs0IH hNotS
            | test l_t f_t =>
              unfold dispatch receiveTest at hNotS ⊢; dsimp only at hNotS ⊢
              split at hNotS
              · next h1 => simp only [ite_eq_left h1]; exact hWake s0 hs0IH hNotS
              · next h1 =>
                simp only [ite_eq_right h1]
                split at hNotS
                · next h2 => simp only [ite_eq_left h2]; exact hWake s0 hs0IH hNotS
                · next h2 =>
                  simp only [ite_eq_right h2]
                  split at hNotS
                  · next h3 =>
                    simp only [ite_eq_left h3]
                    have hRej : (rejectBasic (wake (W.incident x) W.weight s0) q).phase ≠ .searching →
                        (rejectBasic (wake (W.incident x) W.weight s0) q).reportsDue = 0 := by
                      unfold rejectBasic; split_ifs <;> exact hWake s0 hs0IH
                    exact hProbe _ hNotS hRej
                  · next h3 =>
                    simp only [ite_eq_right h3]
                    unfold rejectBasic at hNotS ⊢; split_ifs at hNotS ⊢ <;> exact hWake s0 hs0IH hNotS
            | accept =>
              unfold dispatch at hNotS ⊢
              exact hRelay _ hNotS (fun h => by
                unfold updateBest at h ⊢; split_ifs at h ⊢ <;> exact hs0IH h)
            | reject =>
              unfold dispatch at hNotS ⊢
              exact hProbe _ hNotS (fun h => by
                unfold rejectBasic at h ⊢; split_ifs at h ⊢ <;> exact hs0IH h)
            | report w_r =>
              unfold dispatch receiveReport at hNotS ⊢; dsimp only at hNotS ⊢
              by_cases hParNe : s0.parent ≠ some q
              · rw [ite_eq_left hParNe] at hNotS ⊢
                exact hRelay _ hNotS (fun h => by
                  unfold updateBest at h ⊢
                  split_ifs at h ⊢ <;> simp only [hs0IH h])
              · rw [ite_eq_right hParNe] at hNotS ⊢
                by_cases hS : s0.phase = .searching
                · rw [ite_eq_left hS] at hNotS; exact (hNotS hS).elim
                · rw [ite_eq_right hS] at hNotS ⊢
                  by_cases hImp : improves s0.bestWeight w_r
                  · rw [ite_eq_left hImp]
                    unfold followBest; cases s0.bestHop with
                    | none => exact hs0IH hS
                    | some _ => dsimp only; split_ifs <;> simp only [emit, select] <;> exact hs0IH hS
                  · rw [ite_eq_right hImp]
                    split_ifs <;> exact hs0IH hS
            | changeRoot =>
              unfold dispatch followBest at hNotS ⊢
              cases hBH : s0.bestHop with
              | none => rw [hBH] at hNotS; exact hs0IH hNotS
              | some _ =>
                rw [hBH] at hNotS; dsimp only at hNotS ⊢
                split_ifs at hNotS ⊢ <;> simp only [emit, select] at hNotS ⊢ <;> exact hs0IH hNotS

/-- At any installation step `j_x`, `x` is not `.searching` and has `reportsDue = 0`. -/
theorem wave_boundary_installation_prestate_reportsDue_zero [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {x : Node} {j_x L f : Nat} {p_x : Port} {u_x : Config Node Port} {tl_x : List (Port × Packet)}
    (hEvJ : r.events.get? j_x = some (.internal x (), u_x))
    (hHdJ : (r.stateAt j_x (.inl x)).inbox = (p_x, .initiate L f .searching) :: tl_x) :
    (r.stateAt j_x (.inl x)).reportsDue = 0 := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hTrig := wave_boundary_trigger_global run minimum distinct onePort
  have hForest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic :=
    fun k => minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort k)
  apply wave_boundary_nonsearching_reportsDue_zero run minimum distinct onePort
  intro hSearch
  cases hLev : (r.stateAt j_x (.inl x)).level with
  | zero =>
    obtain ⟨p, hPar, _⟩ := searching_work_invariant.stateAt run j_x x hSearch
    have hPos : 0 < (r.stateAt j_x (.inl x)).level := by
      obtain ⟨j0, hj0Lt, u0, l0, f0, m0, tl0, hEv0, hHd0⟩ :=
        parent_port_has_earlier_initiate run j_x hPar
      have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
        j0 x p l0 f0 m0 tl0 u0 hEv0 hHd0
      have hPost0 : r.stateAt (j0 + 1) = u0 := by simp only [Path.stateAt, hEv0]
      have hEff0 := service_head_effect run.2 hEv0 hHd0
      have hLev0 : (r.stateAt (j0 + 1) (.inl x)).level = l0 := by
        rw [hPost0, hEff0]; exact dispatch_initiate_sets_level ..
      have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
      have hMono : ∀ {a b}, a ≤ b → (r.stateAt a (.inl x)).level ≤ (r.stateAt b (.inl x)).level := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step k _ ih => exact ih.trans (hNoDrop k x)
      have hLe := hMono (Nat.succ_le_of_lt hj0Lt)
      rw [Nat.succ_eq_add_one, hLev0] at hLe
      omega
    omega
  | succ l0 =>
    have hPos : 0 < l0 + 1 := Nat.succ_pos l0
    have hCoreSome : ∃ c, (r.stateAt j_x (.inl x)).core = some c := by
      cases hC : (r.stateAt j_x (.inl x)).core with
      | none =>
        have h0 := coreless_level_invariant.stateAt run j_x x hC
        omega
      | some c => exact ⟨c, rfl⟩
    obtain ⟨c, hCore⟩ := hCoreSome
    obtain ⟨m_min, hmLe, w_min, q_min, s_c, t_c, hscLtM, hSrcQ, hSendC, hCoreC⟩ :=
      wave_boundary_fragment_exit_at_connect run distinct onePort
        (a := j_x + 1) (j := j_x + 1) le_rfl (Nat.lt_succ_self j_x) hPos
        (fun b _ => hCert b) (hForest (j_x + 1))
        (fun k _ => (hTrig k).1) (fun k _ => (hTrig k).2.1) (fun k _ => (hTrig k).2.2)
        hLev hCore hEvJ hHdJ
    subst hSrcQ
    obtain ⟨k_w, hkwLtSc, x_w, hWinW, hLevW, hCoreW⟩ :=
      wave_boundary_connect_has_earlier_winning_report run (a := j_x + 1) (j := j_x + 1)
        le_rfl (by omega) hPos (fun b _ => hCert b) (fun k _ => (hTrig k).2.1) hSendC hCoreC
    exact wave_boundary_winning_report_excludes_searching run distinct onePort
      (a := j_x + 1) (j := j_x + 1) le_rfl (by omega) hPos
      (fun b _ => hCert b) (hForest (j_x + 1))
      (fun k _ => (hTrig k).1) (fun k _ => (hTrig k).2.1) (fun k _ => (hTrig k).2.2)
      hWinW hLevW hCoreW (by omega) (Nat.lt_succ_self j_x) hLev hCore hSearch

/-- If `x` installs `(p_x, .initiate L f .searching)` at `j_x < n`, has
`NoInstallation r x (j_x + 1) n`, `outbox(n, x) = []`, and is NOT `.searching`
at `n`, then `x` sent `(p_x, .report w)` at some `s_r ∈ (j_x, n)` with
`(r.stateAt s_r (.inl x)).bestWeight = w`. -/
theorem searching_epoch_settled_has_report_send
    (run : r.IsExecution (network W.toLinks))
    {x : Node} {j_x n L f : Nat} {p_x : Port} {u_x : Config Node Port} {tl_x : List (Port × Packet)}
    (hjLt : j_x < n)
    (hOwn : W.source p_x = x)
    (hEvJ : r.events.get? j_x = some (.internal x (), u_x))
    (hHdJ : (r.stateAt j_x (.inl x)).inbox = (p_x, .initiate L f .searching) :: tl_x)
    (hNoInst : NoInstallation r x (j_x + 1) n)
    (hOutEmpty : (r.stateAt n (.inl x)).outbox = [])
    (hNotSearch : (r.stateAt n (.inl x)).phase ≠ .searching) :
    ∃ s_r w t_r, j_x < s_r ∧ s_r < n ∧
      r.events.get? s_r = some (.send p_x (.report w), t_r) ∧
      (r.stateAt s_r (.inl x)).bestWeight = w := by
  have hParAt : ∀ k, j_x + 1 ≤ k → k ≤ n → (r.stateAt k (.inl x)).parent = some p_x := by
    intro k hk1 hk2
    have hMeta := metadata_preserved_without_installation run hk1
      (fun z hz1 hz2 => hNoInst z hz1 (hz2.trans_le hk2))
    have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvJ]
    have hEffJ := service_head_effect run.2 hEvJ hHdJ
    have hStart : (r.stateAt (j_x + 1) (.inl x)).parent = some p_x := by
      rw [hPostJ, hEffJ]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j_x (.inl x)).status e == Status.basic) (W.incident x)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    exact hMeta.2.2.trans hStart
  have hRelayOr : ∀ s : State Port, s.phase = .searching → s.parent = some p_x →
      (relayReport s).phase = .searching ∨
      ((p_x, Packet.report s.bestWeight) ∈ (relayReport s).outbox ∧ (relayReport s).bestWeight = s.bestWeight) := by
    intro s hS hP; unfold relayReport; split_ifs
    · right; rw [hP]; simp [emit]
    · left; exact hS
  have hProbeOr : ∀ s : State Port, s.phase = .searching → s.parent = some p_x →
      (probe (W.incident x) W.weight s).phase = .searching ∨
      ((p_x, Packet.report s.bestWeight) ∈ (probe (W.incident x) W.weight s).outbox ∧
       (probe (W.incident x) W.weight s).bestWeight = s.bestWeight) := by
    intro s hS hP; unfold probe
    cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident x)) with
    | none => exact hRelayOr _ hS hP
    | some _ => left; exact hS
  -- Show for all `k ∈ [j_x + 1, n]`: either `phase(k, x) = .searching`, or `(p_x, .report w) ∈ outbox(k, x)`,
  -- or `∃ s_r ∈ (j_x, k)` sending `(p_x, .report w)`.
  have hInv : ∀ k, j_x + 1 ≤ k → k ≤ n →
      (r.stateAt k (.inl x)).phase = .searching ∨
      (∃ w, (p_x, Packet.report w) ∈ (r.stateAt k (.inl x)).outbox) ∨
      (∃ s_r w t_r, j_x < s_r ∧ s_r < k ∧
        r.events.get? s_r = some (.send p_x (.report w), t_r)) := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvJ]
      have hEffJ := service_head_effect run.2 hEvJ hHdJ
      rw [hPostJ, hEffJ]
      simp only [dispatch, receiveInitiate, ↓reduceIte]
      exact (hProbeOr _ rfl rfl).imp id (fun h => Or.inl ⟨_, h.1⟩)
    | succ m hm ih =>
      rcases ih (by omega) with hSearchM | ⟨w, hOutM⟩ | ⟨s_r, w, t_r, h1, h2, hEvR⟩
      · cases hEvM : r.events.get? m with
        | none => left; simp only [Path.stateAt, hEvM]; exact hSearchM
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          have hPostM : r.stateAt (m + 1) = uM := by simp only [Path.stateAt, hEvM]
          rw [hPostM]
          have hPartM := (run.2 m actM uM hEvM).2 (.inl x)
          unfold Participates at hPartM
          split at hPartM
          · left; rw [hPartM]; exact hSearchM
          · cases actM with
            | send _ _ => rcases hPartM with ⟨_, _, _, _, hEq⟩; left; rw [hEq]; exact hSearchM
            | receive _ _ => rcases hPartM with ⟨_, hEq⟩; left; rw [hEq]; exact hSearchM
            | stop _ => rcases hPartM with ⟨_, hEq⟩; left; rw [hEq]; exact hSearchM
            | respond _ x' => exact x'.elim
            | invoke _ x' =>
              cases x'; rcases hPartM with ⟨_, hEq⟩; left; rw [hEq]
              unfold wakeInput wake
              by_cases hSt : (r.stateAt m (.inl x)).stopped = true
              · simp [hSt, hSearchM]
              · simp [hSt, hSearchM]
            | internal y _ =>
              rcases hPartM with ⟨hYx, _, _, hNeInb, _, _⟩
              subst y
              cases hInb : (r.stateAt m (.inl x)).inbox with
              | nil => exact (hNeInb hInb).elim
              | cons hd tl =>
                rcases hd with ⟨q_in, pkt_in⟩
                have hEffM := service_head_effect run.2 hEvM hInb
                rw [hEffM]
                have hParM : (r.stateAt m (.inl x)).parent = some p_x := hParAt m hm (by omega)
                let s0 : State Port := {r.stateAt m (.inl x) with inbox := tl}
                have hWakeEq : wake (W.incident x) W.weight s0 = s0 := by
                  unfold wake; simp [s0, hSearchM]
                change (dispatch (W.incident x) W.weight s0 q_in pkt_in).phase = .searching ∨
                  (∃ w, (p_x, Packet.report w) ∈ (dispatch (W.incident x) W.weight s0 q_in pkt_in).outbox) ∨ _
                cases pkt_in with
                | initiate l_i f_i m_i =>
                  exact (hNoInst m hm (by omega) uM q_in l_i f_i m_i tl hEvM hInb).elim
                | connect l_c =>
                  left; unfold dispatch receiveConnect; dsimp only; rw [hWakeEq]
                  split
                  · cases s0.core with
                    | none => exact hSearchM
                    | some _ => simp [emit, select, s0, hSearchM]
                  · split <;> exact hSearchM
                | test l_t f_t =>
                  unfold dispatch receiveTest; dsimp only; rw [hWakeEq]
                  split
                  · left; exact hSearchM
                  · split
                    · left; exact hSearchM
                    · split
                      · have hRejS : (rejectBasic s0 q_in).phase = .searching := by
                          unfold rejectBasic; split_ifs <;> exact hSearchM
                        have hRejP : (rejectBasic s0 q_in).parent = some p_x := by
                          unfold rejectBasic; split_ifs <;> exact hParM
                        rcases hProbeOr _ hRejS hRejP with hS | ⟨hOut, _⟩
                        · exact Or.inl hS
                        · exact Or.inr (Or.inl ⟨_, hOut⟩)
                      · left; unfold rejectBasic; split_ifs <;> exact hSearchM
                | accept =>
                  unfold dispatch
                  have hUpdS : (updateBest {s0 with testing := none} q_in (some (W.weight q_in))).phase = .searching := by
                    unfold updateBest; split_ifs <;> exact hSearchM
                  have hUpdP : (updateBest {s0 with testing := none} q_in (some (W.weight q_in))).parent = some p_x := by
                    unfold updateBest; split_ifs <;> exact hParM
                  rcases hRelayOr _ hUpdS hUpdP with hS | ⟨hOut, _⟩
                  · exact Or.inl hS
                  · exact Or.inr (Or.inl ⟨_, hOut⟩)
                | reject =>
                  unfold dispatch
                  have hRejS : (rejectBasic s0 q_in).phase = .searching := by
                    unfold rejectBasic; split_ifs <;> exact hSearchM
                  have hRejP : (rejectBasic s0 q_in).parent = some p_x := by
                    unfold rejectBasic; split_ifs <;> exact hParM
                  rcases hProbeOr _ hRejS hRejP with hS | ⟨hOut, _⟩
                  · exact Or.inl hS
                  · exact Or.inr (Or.inl ⟨_, hOut⟩)
                | report w_r =>
                  unfold dispatch receiveReport; dsimp only
                  by_cases hParQ : s0.parent ≠ some q_in
                  · rw [ite_eq_left hParQ]
                    have hUpdS : (updateBest {s0 with reportsDue := s0.reportsDue - 1} q_in w_r).phase = .searching := by
                      unfold updateBest; split_ifs <;> exact hSearchM
                    have hUpdP : (updateBest {s0 with reportsDue := s0.reportsDue - 1} q_in w_r).parent = some p_x := by
                      unfold updateBest; split_ifs <;> exact hParM
                    rcases hRelayOr _ hUpdS hUpdP with hS | ⟨hOut, _⟩
                    · exact Or.inl hS
                    · exact Or.inr (Or.inl ⟨_, hOut⟩)
                  · rw [ite_eq_right hParQ]
                    left; simp only [s0, hSearchM, ↓reduceIte, defer]
                | changeRoot =>
                  left; unfold dispatch followBest
                  cases s0.bestHop with
                  | none => exact hSearchM
                  | some _ => dsimp only; split_ifs <;> exact hSearchM
      · by_cases hInNext : (p_x, Packet.report w) ∈ (r.stateAt (m + 1) (.inl x)).outbox
        · exact Or.inr (Or.inl ⟨w, hInNext⟩)
        · right; right
          obtain ⟨s_r, h1, h2, t_r, hEvR⟩ := outgoing_disappearance_has_send run (Nat.le_succ m)
            (by rwa [hOwn] : (p_x, Packet.report w) ∈ (r.stateAt m (.inl (W.source p_x))).outbox)
            (by rwa [hOwn] : (p_x, Packet.report w) ∉ (r.stateAt (m + 1) (.inl (W.source p_x))).outbox)
          exact ⟨s_r, w, t_r, by omega, h2, hEvR⟩
      · exact Or.inr (Or.inr ⟨s_r, w, t_r, h1, h2.trans (Nat.lt_succ_self m), hEvR⟩)
  rcases hInv n hjLt le_rfl with hS | ⟨w, hOutN⟩ | ⟨s_r, w, t_r, h1, h2, hEvR⟩
  · exact (hNotSearch hS).elim
  · rw [hOutEmpty] at hOutN; cases hOutN
  · have hBW : (r.stateAt s_r (.inl x)).bestWeight = w := by
      have h := (sent_report_has_ready_minimum run hEvR).1
      rwa [hOwn] at h
    exact ⟨s_r, w, t_r, h1, h2, hEvR, hBW⟩

omit [DecidableEq Port] in
theorem inbox_occurrences_nodup'
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (i : Node) (n : Nat) :
    (inboxOccurrences G r i n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ m ih =>
    cases hEv : r.events.get? m with
    | none => simpa only [inboxOccurrences, hEv] using ih
    | some ap =>
      rcases ap with ⟨act, u⟩
      cases act with
      | send _ _ | invoke _ _ | stop _ | respond _ _ =>
        simpa only [inboxOccurrences, hEv] using ih
      | receive e pkt =>
        by_cases hT : G.target e = i
        · simp only [inboxOccurrences, hEv, hT, ↓reduceIte]
          rw [List.nodup_append]
          refine ⟨ih, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
          rw [List.mem_singleton] at hb; subst hb; subst hEq
          have hLt := (inbox_occurrence_label_is_delivery G ha).1
          omega
        · simpa only [inboxOccurrences, hEv, hT, ↓reduceIte] using ih
      | internal j x =>
        cases x
        by_cases hJ : j = i
        · simp only [inboxOccurrences, hEv, hJ, ↓reduceIte]
          split_ifs
          · cases hCur : inboxOccurrences G r i m with
            | nil => exact List.nodup_nil
            | cons hd tl =>
              rw [hCur, List.nodup_cons] at ih
              simp only [List.tail_cons, List.take_succ_cons, List.take_zero]
              rw [List.nodup_append]
              exact ⟨ih.2, List.nodup_singleton _, fun a ha b hb hEq => by
                rw [List.mem_singleton] at hb; subst hb; subst hEq; exact ih.1 ha⟩
          · cases hCur : inboxOccurrences G r i m with
            | nil => exact List.nodup_nil
            | cons hd tl =>
              rw [hCur, List.nodup_cons] at ih
              exact ih.2
        · simpa only [inboxOccurrences, hEv, hJ, ↓reduceIte] using ih

/-- Labeled version of `quiet_delivered_nondeferred_serviced`: returns the
exact step `j ∈ (d, n)` where the labeled occurrence `(d, W.reverse p, m)` is
at the head of `inboxOccurrences` and leaves `inboxOccurrences`. -/
private theorem quiet_delivered_occurrence_serviced
    (run : r.IsExecution (network W.toLinks))
    {n d : Nat} {p : Port} {m : Packet} {u : Config Node Port}
    (hdLt : d < n)
    (hRecv : r.events.get? d = some (.receive p m, u))
    (allDef : ∀ x q pkt, (q, pkt) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) q pkt)
    (hNotDef : ¬ DeferredAt (W.incident (W.target p)) W.weight
      (r.stateAt n (.inl (W.target p))) (W.reverse p) m) :
    ∃ j t ltl, d < j ∧ j < n ∧
      r.events.get? j = some (.internal (W.target p) (), t) ∧
      inboxOccurrences W.toLinks r (W.target p) j = (d, W.reverse p, m) :: ltl := by
  have hInD1 : (d, W.reverse p, m) ∈ inboxOccurrences W.toLinks r (W.target p) (d + 1) := by
    simp only [inboxOccurrences, hRecv, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hNotAtN : (d, W.reverse p, m) ∉ inboxOccurrences W.toLinks r (W.target p) n := by
    intro hIn
    have hErase := inbox_occurrences_erase W.toLinks run (W.target p) n
    have hInInb : (W.reverse p, m) ∈ (r.stateAt n (.inl (W.target p))).inbox := by
      rw [← hErase]; exact List.mem_map.mpr ⟨(d, W.reverse p, m), hIn, rfl⟩
    exact hNotDef (allDef (W.target p) (W.reverse p) m hInInb)
  have hStep : ∀ k, d + 1 ≤ k → k ≤ n →
      (d, W.reverse p, m) ∉ inboxOccurrences W.toLinks r (W.target p) k →
      ∃ j t ltl, d < j ∧ j < k ∧
        r.events.get? j = some (.internal (W.target p) (), t) ∧
        inboxOccurrences W.toLinks r (W.target p) j = (d, W.reverse p, m) :: ltl := by
    intro k hk1 hk2 hNotK
    induction k, hk1 using Nat.le_induction with
    | base => exact (hNotK hInD1).elim
    | succ m' hm' ih =>
      by_cases hInM : (d, W.reverse p, m) ∈ inboxOccurrences W.toLinks r (W.target p) m'
      · cases hEvM : r.events.get? m' with
        | none =>
          simp only [inboxOccurrences, hEvM] at hNotK; exact (hNotK hInM).elim
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          cases actM with
          | receive e_r pkt_r =>
            by_cases hT : W.target e_r = W.target p
            · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hNotK
              exact (hNotK (List.mem_append_left _ hInM)).elim
            · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hNotK
              exact (hNotK hInM).elim
          | send _ _ | invoke _ _ | stop _ | respond _ _ =>
            simp only [inboxOccurrences, hEvM] at hNotK; exact (hNotK hInM).elim
          | internal y x' =>
            cases x'
            by_cases hY : y = W.target p
            · subst hY
              simp only [inboxOccurrences, hEvM, ↓reduceIte] at hNotK
              cases hCur : inboxOccurrences W.toLinks r (W.target p) m' with
              | nil => rw [hCur] at hInM; cases hInM
              | cons hd tl =>
                rw [hCur] at hInM hNotK
                rcases List.mem_cons.mp hInM with hHd | hTl
                · subst hHd
                  exact ⟨m', uM, tl, by omega, Nat.lt_succ_self m', hEvM, hCur⟩
                · exfalso; split_ifs at hNotK
                  · exact hNotK (List.mem_append_left _ hTl)
                  · exact hNotK hTl
            · simp only [inboxOccurrences, hEvM, hY, ↓reduceIte] at hNotK
              exact (hNotK hInM).elim
      · obtain ⟨j, t, ltl, h1, h2, h3, h4⟩ := ih (by omega) hInM
        exact ⟨j, t, ltl, h1, h2.trans (Nat.lt_succ_self m'), h3, h4⟩
  exact hStep n (Nat.succ_le_of_lt hdLt) le_rfl hNotAtN

omit [DecidableEq Port] in
private lemma probe_outbox_no_initiate' (ports : List Port) (w : Port → Nat) (s : State Port)
    {e : Port} {l f : Nat} {m : Mode}
    (hMem : (e, Packet.initiate l f m) ∈ (probe ports w s).outbox) :
    (e, Packet.initiate l f m) ∈ s.outbox := by
  unfold probe at hMem
  cases hLst : least w (ports.filter fun q => s.status q == Status.basic) with
  | none =>
    rw [hLst] at hMem; unfold relayReport at hMem
    split_ifs at hMem
    · cases hP : s.parent with
      | none => rw [hP] at hMem; exact hMem
      | some _ =>
        rw [hP] at hMem; simp only [emit, List.mem_append, List.mem_singleton] at hMem
        rcases hMem with hOld | hEq
        · exact hOld
        · cases (Prod.mk.inj hEq).2
    · exact hMem
  | some _ =>
    rw [hLst] at hMem; simp only [emit, List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hOld | hEq
    · exact hOld
    · cases (Prod.mk.inj hEq).2

/-- FIFO ordering on a `.branch` port: if `(p, .connect k_t)` is delivered at
`d_c < d_i` before `(p, .initiate L f m)` is delivered at `d_i`, and
`HasBranch (r.stateAt d_i) x p` (where `W.source p = x`), then `(d_c, p, .connect k_t)`
cannot still be in `inboxOccurrences` at the step `j_i > d_i` where
`(d_i, p, .initiate L f m)` reaches the head of `x`'s inbox. -/
theorem fifo_connect_before_initiate_leaves_before_install
    (run : r.IsExecution (network W.toLinks))
    {x : Node} {p : Port} {d_c d_i j_i k_t L f : Nat} {m : Mode}
    {u_c u_i : Config Node Port} {tl_i : List (Nat × Port × Packet)}
    (hOwn : W.source p = x)
    (hdcLtDi : d_c < d_i) (hdiLtJi : d_i < j_i)
    (_hRecvC : r.events.get? d_c = some (.receive (W.reverse p) (.connect k_t), u_c))
    (hRecvI : r.events.get? d_i = some (.receive (W.reverse p) (.initiate L f m), u_i))
    (hBrDi : HasBranch (r.stateAt d_i) x p)
    (hHeadI : inboxOccurrences W.toLinks r x j_i = (d_i, p, .initiate L f m) :: tl_i) :
    (d_c, p, Packet.connect k_t) ∉ inboxOccurrences W.toLinks r x j_i := by
  have hAppI : inboxOccurrences W.toLinks r x (d_i + 1) =
      inboxOccurrences W.toLinks r x d_i ++ [(d_i, p, .initiate L f m)] := by
    have hTgt : W.target (W.reverse p) = x := by rw [W.target_reverse, hOwn]
    simp only [inboxOccurrences, hRecvI, hTgt, ↓reduceIte, W.reverse_reverse]
  have hInv : ∀ k, d_i + 1 ≤ k → k ≤ j_i →
      (d_c, p, Packet.connect k_t) ∉ inboxOccurrences W.toLinks r x k ∨
      ∃ l1 l2 l3, inboxOccurrences W.toLinks r x k =
        l1 ++ (d_c, p, Packet.connect k_t) :: l2 ++ (d_i, p, Packet.initiate L f m) :: l3 := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      by_cases hMem : (d_c, p, Packet.connect k_t) ∈ inboxOccurrences W.toLinks r x d_i
      · right
        obtain ⟨l1, l2, hSplit⟩ := List.append_of_mem hMem
        exact ⟨l1, l2, [], by rw [hAppI, hSplit, List.append_assoc, List.cons_append]⟩
      · left
        rw [hAppI]; intro hIn
        simp only [List.mem_append, List.mem_singleton] at hIn
        rcases hIn with hOld | hEq
        · exact hMem hOld
        · cases (Prod.mk.inj (Prod.mk.inj hEq).2).2
    | succ m' hm' ih =>
      rcases ih (by omega) with hAbs | ⟨l1, l2, l3, hSplit⟩
      · left
        intro hIn
        cases hEvM : r.events.get? m' with
        | none => simp only [inboxOccurrences, hEvM] at hIn; exact hAbs hIn
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          cases actM with
          | receive e_r pkt_r =>
            by_cases hT : W.target e_r = x
            · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte, List.mem_append, List.mem_singleton] at hIn
              rcases hIn with hOld | hEq
              · exact hAbs hOld
              · have := (Prod.mk.inj hEq).1; omega
            · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hIn; exact hAbs hIn
          | send _ _ | invoke _ _ | stop _ | respond _ _ =>
            simp only [inboxOccurrences, hEvM] at hIn; exact hAbs hIn
          | internal y x' =>
            cases x'
            by_cases hY : y = x
            · subst y
              simp only [inboxOccurrences, hEvM, ↓reduceIte] at hIn
              cases hCur : inboxOccurrences W.toLinks r x m' with
              | nil => rw [hCur] at hIn; simp at hIn
              | cons hd tl =>
                rw [hCur] at hIn hAbs
                split_ifs at hIn
                · simp only [List.tail_cons, List.take_succ_cons, List.take_zero,
                    List.mem_append, List.mem_singleton] at hIn
                  rcases hIn with hT | hH
                  · exact hAbs (List.mem_cons_of_mem _ hT)
                  · exact hAbs (hH ▸ List.mem_cons_self ..)
                · exact hAbs (List.mem_cons_of_mem _ hIn)
            · simp only [inboxOccurrences, hEvM, hY, ↓reduceIte] at hIn; exact hAbs hIn
      · cases hEvM : r.events.get? m' with
        | none =>
          right; simp only [inboxOccurrences, hEvM]; exact ⟨l1, l2, l3, hSplit⟩
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          cases actM with
          | receive e_r pkt_r =>
            right
            by_cases hT : W.target e_r = x
            · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte]
              rw [hSplit]
              exact ⟨l1, l2, l3 ++ [(m', W.reverse e_r, pkt_r)], by simp⟩
            · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte]; exact ⟨l1, l2, l3, hSplit⟩
          | send _ _ | invoke _ _ | stop _ | respond _ _ =>
            right; simp only [inboxOccurrences, hEvM]; exact ⟨l1, l2, l3, hSplit⟩
          | internal y x' =>
            cases x'
            by_cases hY : y = x
            · subst y
              cases l1 with
              | nil =>
                simp only [List.nil_append] at hSplit
                have hBrM : (r.stateAt m' (.inl x)).status p = .branch :=
                  branch_persists run.2 (by omega) hBrDi
                have hInbM : (r.stateAt m' (.inl x)).inbox =
                    (p, .connect k_t) :: (l2 ++ (d_i, p, .initiate L f m) :: l3).map Prod.snd := by
                  rw [← inbox_occurrences_erase W.toLinks run x m', hSplit]; rfl
                have hEff := service_head_effect run.2 hEvM hInbM
                have hPostInb : (uM (.inl x)).inbox =
                    (l2 ++ (d_i, p, .initiate L f m) :: l3).map Prod.snd := by
                  rw [hEff]
                  unfold dispatch receiveConnect
                  let s0 : State Port := {r.stateAt m' (.inl x) with
                    inbox := (l2 ++ (d_i, p, .initiate L f m) :: l3).map Prod.snd}
                  have hWakeBr : (wake (W.incident x) W.weight s0).status p = .branch := by
                    unfold wake
                    by_cases hPh : s0.phase = .asleep
                    · exfalso; have hB := (sleeping_quiet_at run m' x hPh).2.2 p
                      rw [hBrM] at hB; cases hB
                    · simp [hPh, s0, hBrM]
                  dsimp only
                  split
                  · cases (wake (W.incident x) W.weight s0).core with
                    | none => simp [select]
                    | some _ => dsimp only; split <;> simp [emit, select]
                  · split
                    · next hBas => exfalso; change (wake (W.incident x) W.weight s0).status p = .basic at hBas; rw [hWakeBr] at hBas; cases hBas
                    · simp [emit]
                have hLenNe : (uM (.inl x)).inbox.length ≠ (inboxOccurrences W.toLinks r x m').length := by
                  rw [hPostInb, hSplit]; simp
                left
                simp only [inboxOccurrences, hEvM, ↓reduceIte]
                rw [ite_eq_right hLenNe, hSplit, List.cons_append]
                simp only [List.tail_cons]
                have hNodup := inbox_occurrences_nodup' (r := r) W.toLinks x m'
                rw [hSplit, List.cons_append, List.nodup_cons] at hNodup
                exact hNodup.1
              | cons hd tl1 =>
                right
                simp only [inboxOccurrences, hEvM, ↓reduceIte]
                simp only [List.cons_append] at hSplit; rw [hSplit]
                split_ifs
                · exact ⟨tl1, l2, l3 ++ [hd], by simp⟩
                · exact ⟨tl1, l2, l3, by simp⟩
            · right; simp only [inboxOccurrences, hEvM, hY, ↓reduceIte]; exact ⟨l1, l2, l3, hSplit⟩
  rcases hInv j_i hdiLtJi le_rfl with hAbs | ⟨l1, l2, l3, hSplit⟩
  · exact hAbs
  · exfalso
    rw [hHeadI] at hSplit
    cases l1 with
    | nil =>
      simp only [List.nil_append] at hSplit
      have hEqD := (Prod.mk.inj (List.cons.inj hSplit).1).1
      omega
    | cons hd tl1 =>
      simp only [List.cons_append] at hSplit
      have hNodup := inbox_occurrences_nodup' (r := r) W.toLinks x j_i
      rw [hHeadI, List.nodup_cons] at hNodup
      have hInTl : (d_i, p, Packet.initiate L f m) ∈ tl_i := by
        have hEqTl := (List.cons.inj hSplit).2
        rw [hEqTl]; simp
      exact hNodup.1 hInTl

/-- Case A: in a quiet minimum-level frontier `(n, i, e)`, no node `x` in `i`'s
`CompletedJoinGraph W r n` component can be in `.searching` at `n`. -/
private theorem wave_boundary_quiet_no_searching_in_component
    [Fintype Node] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j x, (r.stateAt j (.inl x)).stopped = false)
    {n : Nat} {i : Node}
    (noSend : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m, t))
    (noRecv : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m, t))
    (allDef : ∀ x p m, (p, m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m)
    (aligned : ∀ x, (r.stateAt n (.inl x)).level = completedLevels W r n x)
    (minLev : ∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level) :
    ∀ x, (CompletedJoinGraph W r n).Reachable i x →
      (r.stateAt n (.inl x)).phase ≠ .searching := by
  classical
  have run := fair.1
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b} y, a ≤ b → (r.stateAt a (.inl y)).level ≤ (r.stateAt b (.inl y)).level := by
    intro a b y hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k y)
  have hNoDropBetween : ∀ y, ¬ LevelDropsBetween r y 0 n := by
    intro y ⟨k, _, _, hLt⟩
    exact (Nat.not_lt_of_ge (hNoDrop k y)) hLt
  obtain ⟨hWireEmpty, hOutEmpty⟩ := fair_physically_quiet_wire_and_outbox_empty fair
    noRecv noSend (fun j _ y => live j y)
  have hSearchInst : ∀ y, (CompletedJoinGraph W r n).Reachable i y →
      (r.stateAt n (.inl y)).phase = .searching →
      ∃ j_y < n, ∃ p_y f_y u_y tl_y,
        r.events.get? j_y = some (.internal y (), u_y) ∧
        (r.stateAt j_y (.inl y)).inbox =
          (p_y, .initiate (r.stateAt n (.inl i)).level f_y .searching) :: tl_y ∧
        (r.stateAt n (.inl y)).parent = some p_y ∧
        NoInstallation r y (j_y + 1) n := by
    intro y hReachY hSearchY
    have hLevY : (r.stateAt n (.inl y)).level = (r.stateAt n (.inl i)).level := by
      rw [aligned y, aligned i]
      exact (completedLevels_eq_of_reachable W hReachY).symm
    obtain ⟨p_0, hPar0, _⟩ := searching_work_invariant.stateAt run n y hSearchY
    have hCoreY : ∃ f_y, (r.stateAt n (.inl y)).core = some f_y := by
      cases hC : (r.stateAt n (.inl y)).core with
      | some f_y => exact ⟨f_y, rfl⟩
      | none =>
        exfalso
        have h0 := coreless_level_invariant.stateAt run n y hC
        obtain ⟨j0, hj0Lt, u0, l0, f0, m0, tl0, hEv0, hHd0⟩ :=
          parent_port_has_earlier_initiate run n hPar0
        have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
          j0 y p_0 l0 f0 m0 tl0 u0 hEv0 hHd0
        have hPost0 : r.stateAt (j0 + 1) = u0 := by simp only [Path.stateAt, hEv0]
        have hLev0 : (r.stateAt (j0 + 1) (.inl y)).level = l0 := by
          rw [hPost0, service_head_effect run.2 hEv0 hHd0]; exact dispatch_initiate_sets_level ..
        have hLe := hNoDropMono y (Nat.succ_le_of_lt hj0Lt)
        rw [Nat.succ_eq_add_one, hLev0] at hLe
        omega
    obtain ⟨f_y, hCore⟩ := hCoreY
    obtain ⟨j_y, hjLt, u_y, p_y, m_y, tl_y, hEvY, hHdY, hParY, hNoIY⟩ :=
      last_initiate_installs_current_report_tag run hCore
    cases m_y with
    | searching =>
      rw [hLevY] at hHdY
      exact ⟨j_y, hjLt, p_y, f_y, u_y, tl_y, hEvY, hHdY, hParY, hNoIY⟩
    | settled =>
      exfalso
      have hSettledPost : (r.stateAt (j_y + 1) (.inl y)).phase = .settled := by
        have hPost : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
        rw [hPost, service_head_effect run.2 hEvY hHdY]
        simp [dispatch, receiveInitiate]
      have hNotSearch : ∀ k, j_y + 1 ≤ k → k ≤ n → (r.stateAt k (.inl y)).phase ≠ .searching := by
        intro k hk1 hk2
        induction k, hk1 using Nat.le_induction with
        | base => rw [hSettledPost]; decide
        | succ m hm ih =>
          have hIH := ih (by omega)
          cases hEvM : r.events.get? m with
          | none => simp only [Path.stateAt, hEvM]; exact hIH
          | some ap =>
            rcases ap with ⟨actM, uM⟩
            have hPostM : r.stateAt (m + 1) = uM := by simp only [Path.stateAt, hEvM]
            rw [hPostM]
            have hPartM := (run.2 m actM uM hEvM).2 (.inl y)
            unfold Participates at hPartM
            split at hPartM
            · rw [hPartM]; exact hIH
            · cases actM with
              | send _ _ => rcases hPartM with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hIH
              | receive _ _ => rcases hPartM with ⟨_, hEq⟩; rw [hEq]; exact hIH
              | stop _ => rcases hPartM with ⟨_, hEq⟩; rw [hEq]; exact hIH
              | respond _ x' => exact x'.elim
              | invoke _ x' =>
                cases x'; rcases hPartM with ⟨_, hEq⟩; rw [hEq]
                unfold wakeInput wake
                by_cases hSt : (r.stateAt m (.inl y)).stopped = true
                · simp [hSt, hIH]
                · simp only [hSt]
                  by_cases hPh : (r.stateAt m (.inl y)).phase = .asleep
                  · simp only [hPh, ↓reduceIte]
                    cases least W.weight (W.incident y) <;> simp [emit, select]
                  · simp [hPh, hIH]
              | internal z _ =>
                rcases hPartM with ⟨hZy, _, _, hNeInb, _, _⟩
                subst z
                cases hInb : (r.stateAt m (.inl y)).inbox with
                | nil => exact (hNeInb hInb).elim
                | cons hd tl =>
                  rcases hd with ⟨q_in, pkt_in⟩
                  rw [service_head_effect run.2 hEvM hInb]
                  let s0 : State Port := {r.stateAt m (.inl y) with inbox := tl}
                  have hs0NS : s0.phase ≠ .searching := hIH
                  have hWakeNS : (wake (W.incident y) W.weight s0).phase ≠ .searching := by
                    unfold wake; by_cases hPh : s0.phase = .asleep
                    · simp only [hPh, ↓reduceIte]
                      cases least W.weight (W.incident y) <;> simp [emit, select]
                    · simp [hPh, hs0NS]
                  have hRelayNS : ∀ s : State Port, s.phase ≠ .searching → (relayReport s).phase ≠ .searching := by
                    intro s hs; unfold relayReport; split_ifs
                    · cases s.parent <;> simp [emit, hs]
                    · exact hs
                  have hFollowNS : ∀ s : State Port, s.phase ≠ .searching → (followBest s).phase ≠ .searching := by
                    intro s hs; unfold followBest
                    cases s.bestHop with
                    | none => exact hs
                    | some _ => dsimp only; split_ifs <;> simp [emit, select, hs]
                  have hProbeNS : ∀ s : State Port, s.phase ≠ .searching →
                      (probe (W.incident y) W.weight s).phase ≠ .searching := by
                    intro s hs; unfold probe
                    cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident y)) with
                    | none => exact hRelayNS {s with testing := none} hs
                    | some _ => exact hs
                  change (dispatch (W.incident y) W.weight s0 q_in pkt_in).phase ≠ .searching
                  cases pkt_in with
                  | initiate l_i f_i m_i =>
                    exact (hNoIY m hm (by omega) uM q_in l_i f_i m_i tl hEvM hInb).elim
                  | connect _ =>
                    unfold dispatch receiveConnect; dsimp only
                    split
                    · cases (wake (W.incident y) W.weight s0).core with
                      | none => exact hWakeNS
                      | some _ => exact hWakeNS
                    · split <;> exact hWakeNS
                  | test _ _ =>
                    unfold dispatch receiveTest; dsimp only
                    split
                    · exact hWakeNS
                    · split
                      · exact hWakeNS
                      · split
                        · apply hProbeNS; unfold rejectBasic; split_ifs <;> exact hWakeNS
                        · unfold rejectBasic; split_ifs <;> exact hWakeNS
                  | accept =>
                    unfold dispatch; apply hRelayNS; unfold updateBest; split_ifs <;> exact hs0NS
                  | reject =>
                    unfold dispatch; apply hProbeNS; unfold rejectBasic; split_ifs <;> exact hs0NS
                  | report _ =>
                    unfold dispatch receiveReport; dsimp only
                    split_ifs <;> first
                      | exact hs0NS
                      | exact hFollowNS _ hs0NS
                      | (apply hRelayNS; unfold updateBest; split_ifs <;> exact hs0NS)
                      | simp
                  | changeRoot =>
                    exact hFollowNS s0 hs0NS
      exact hNotSearch n hjLt le_rfl hSearchY
  intro x0 hReach0 hSearch0
  let P (k : Nat) : Prop := k < n ∧ ∃ y, (CompletedJoinGraph W r n).Reachable i y ∧
    (r.stateAt n (.inl y)).phase = .searching ∧
    ∃ p_y f_y u_y tl_y,
      r.events.get? k = some (.internal y (), u_y) ∧
      (r.stateAt k (.inl y)).inbox =
        (p_y, .initiate (r.stateAt n (.inl i)).level f_y .searching) :: tl_y ∧
      (r.stateAt n (.inl y)).parent = some p_y ∧
      NoInstallation r y (k + 1) n
  have hEx : ∃ k, P k := by
    obtain ⟨j0, hj0, p0, f0, u0, tl0, h1, h2, h3, h4⟩ := hSearchInst x0 hReach0 hSearch0
    exact ⟨j0, hj0, x0, hReach0, hSearch0, p0, f0, u0, tl0, h1, h2, h3, h4⟩
  have hMax : ∃ kM, P kM ∧ ∀ k', kM < k' → ¬ P k' := by
    have hAux : ∀ d k, P k → n - k ≤ d → ∃ kM, P kM ∧ ∀ k', kM < k' → ¬ P k' := by
      intro d
      induction d with
      | zero => intro k hk hd; exact (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hd)) hk.1).elim
      | succ d ih =>
        intro k hk hd
        by_cases hBig : ∃ k', k < k' ∧ P k'
        · obtain ⟨k', hkLt, hk'⟩ := hBig
          exact ih k' hk' (by omega)
        · exact ⟨k, hk, fun k' hk' hP => hBig ⟨k', hk', hP⟩⟩
    obtain ⟨k0, hk0⟩ := hEx
    exact hAux n k0 hk0 (Nat.sub_le n k0)
  obtain ⟨j_x, ⟨hjLt, x, hReachX, hSearchX, p_x, f_x, u_x, tl_x, hEvX, hHdX, hParX, hNoIX⟩, hMaxJ⟩ := hMax
  have hLevX : (r.stateAt n (.inl x)).level = (r.stateAt n (.inl i)).level := by
    rw [aligned x, aligned i]
    exact (completedLevels_eq_of_reachable W hReachX).symm
  have hNoProbe : (r.stateAt n (.inl x)).testing = none := by
    cases hSlot : (r.stateAt n (.inl x)).testing with
    | none => rfl
    | some p =>
      have hOwn := test_slot_owner_invariant.stateAt run n x p hSlot
      have hOwnSlot : (r.stateAt n (.inl (W.source p))).testing = some p := by rwa [hOwn]
      have hLower := quiet_outstanding_probe_points_to_lower_level fair distinct noRecv noSend
        (fun j _ y => live j y) (fun k _ => (hCert k).ext.boundary) hNoDropBetween aligned
        hOwnSlot allDef
      rw [hOwn, hLevX] at hLower
      exact (hLower.not_ge (minLev (W.target p))).elim
  have hPosDue : 0 < (r.stateAt n (.inl x)).reportsDue := by
    obtain ⟨_, _, hDue | hTest⟩ := searching_work_invariant.stateAt run n x hSearchX
    · exact hDue
    · exact (hTest hNoProbe).elim
  have hDueZero : (r.stateAt j_x (.inl x)).reportsDue = 0 :=
    wave_boundary_installation_prestate_reportsDue_zero run minimum distinct onePort hEvX hHdX
  have hOwnPx : W.source p_x = x := by
    obtain ⟨d_px, _, _, _, hOccPx, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHdX
    obtain ⟨_, _, _, hTgtPx⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccPx ▸ List.mem_cons_self ..)
    rwa [W.target_reverse] at hTgtPx
  have hMore := searching_epoch_positive_reportsDue_has_more_sends_than_debits run hjLt hOwnPx hEvX hHdX
    hNoIX hDueZero (fun m _ hDeb => wave_boundary_positive_reportsDue_global run minimum distinct onePort m x hDeb)
    (hOutEmpty x) hPosDue
  let sends := (List.range' (j_x + 1) (n - (j_x + 1))).filter (fun k =>
    decide (∃ q l' f' t, W.source q = x ∧
      r.events.get? k = some (.send q (.initiate l' f' .searching), t)))
  let debits := (List.range' (j_x + 1) (n - (j_x + 1))).filter (fun k =>
    decide (∃ q w t tl, q ≠ p_x ∧
      r.events.get? k = some (.internal x (), t) ∧
      (r.stateAt k (.inl x)).inbox = (q, .report w) :: tl))
  have hEmptyJx : (r.stateAt j_x (.inl x)).outbox = [] := by
    have hP := (run.2 j_x _ _ hEvX).2 (.inl x)
    unfold Participates at hP; split at hP
    · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
    · exact hP.2.2.2.2.1
  have hMapExists : ∀ a ∈ sends, ∃ k_d ∈ debits, ∃ q l' f' t_s w t_d tl_d,
      W.source q = x ∧
      r.events.get? a = some (.send q (.initiate l' f' .searching), t_s) ∧
      r.events.get? k_d = some (.internal x (), t_d) ∧
      (r.stateAt k_d (.inl x)).inbox = (q, .report w) :: tl_d := by
    intro a haMem
    simp only [sends, List.mem_filter, List.mem_range', decide_eq_true_eq] at haMem
    obtain ⟨⟨haLo, haHi⟩, q, l', f', t_s, hSrcQ, hSendA⟩ := haMem
    have haLtN : a < n := by omega
    have hAdjQ : (CompletedJoinGraph W r n).Adj x (W.target q) := by
      have h1 := (hCert a).ext.boundary.completedInitiate q l' f' .searching t_s hSendA
      rw [hSrcQ] at h1
      exact completed_join_graph_mono W haLtN.le h1
    have hReachY : (CompletedJoinGraph W r n).Reachable i (W.target q) :=
      hReachX.trans hAdjQ.reachable
    have hLevY : (r.stateAt n (.inl (W.target q))).level = (r.stateAt n (.inl i)).level := by
      rw [aligned (W.target q), aligned i]
      exact (completedLevels_eq_of_reachable W hReachY).symm
    rcases sent_wire_ordinal_pending_or_delivered run hSendA haLtN with hW | ⟨d, had, hdn, u_d', hRecvD, _⟩
    · exfalso; have hE := hWireEmpty q; simp [wirePackets, hE] at hW
    · have hNotDefInit : ¬ DeferredAt (W.incident (W.target q)) W.weight
          (r.stateAt n (.inl (W.target q))) (W.reverse q) (.initiate l' f' .searching) := by
        intro hD; simp [DeferredAt] at hD
      obtain ⟨j_y, u_y, tl_y, hdLtJy, hjyLtN, hEvJy, hHdJy, _⟩ :=
        quiet_delivered_nondeferred_serviced run hdn hRecvD allDef hNotDefInit
      have hLevPostY : (r.stateAt (j_y + 1) (.inl (W.target q))).level = l' := by
        have hPost : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvJy]
        rw [hPost, service_head_effect run.2 hEvJy hHdJy]
        exact dispatch_initiate_sets_level ..
      have hLevA : (r.stateAt a (.inl x)).level = (r.stateAt n (.inl i)).level := by
        have h1 := hNoDropMono x (by omega : j_x + 1 ≤ a)
        have h2 := hNoDropMono x haLtN.le
        have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
        have hLevJ1 : (r.stateAt (j_x + 1) (.inl x)).level = (r.stateAt n (.inl i)).level := by
          rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
        omega
      have hL'Le : l' ≤ (r.stateAt n (.inl i)).level := by
        have h1 := hNoDropMono (W.target q) hjyLtN
        rw [hLevPostY, hLevY] at h1; exact h1
      have hL'Ge : (r.stateAt n (.inl i)).level ≤ l' := by
        have hTag := sent_initiate_advertises_current_tag_or_successor run hSendA
        rw [hSrcQ] at hTag
        rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
      have hL'Eq : l' = (r.stateAt n (.inl i)).level := le_antisymm hL'Le hL'Ge
      have hNoIY : NoInstallation r (W.target q) (j_y + 1) n := by
        intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ hHdZ
        have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
          z (W.target q) q_z l_z f_z m_z tl_z u_z hEvZ hHdZ
        have hPostZ : r.stateAt (z + 1) = u_z := by simp only [Path.stateAt, hEvZ]
        have hLevZ1 : (r.stateAt (z + 1) (.inl (W.target q))).level = l_z := by
          rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level ..
        have hPostY1 : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvJy]
        have hLevY1 : (r.stateAt (j_y + 1) (.inl (W.target q))).level = l' := by
          rw [hPostY1, service_head_effect run.2 hEvJy hHdJy]; exact dispatch_initiate_sets_level ..
        have h1 := hNoDropMono (W.target q) hz1
        have h2 := hNoDropMono (W.target q) (Nat.succ_le_of_lt hz2)
        rw [Nat.succ_eq_add_one] at h2
        omega
      have hParY : (r.stateAt n (.inl (W.target q))).parent = some (W.reverse q) := by
        have hMeta := metadata_preserved_without_installation run hjyLtN hNoIY
        have hPost : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvJy]
        have hStart : (r.stateAt (j_y + 1) (.inl (W.target q))).parent = some (W.reverse q) := by
          rw [hPost, service_head_effect run.2 hEvJy hHdJy]
          simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
          cases least W.weight (List.filter (fun e => (r.stateAt j_y (.inl (W.target q))).status e == Status.basic) (W.incident (W.target q))) with
          | none => split_ifs <;> rfl
          | some _ => rfl
        exact hMeta.2.2.trans hStart
      have hNotSearchY : (r.stateAt n (.inl (W.target q))).phase ≠ .searching := by
        intro hSY
        exact hMaxJ j_y (by omega) ⟨hjyLtN, W.target q, hReachY, hSY, W.reverse q, f', u_y, tl_y,
          hEvJy, hL'Eq ▸ hHdJy, hParY, hNoIY⟩
      obtain ⟨s_r, w_r, t_r, hjyLtSr, hsrLtN, hSendR, _⟩ :=
        searching_epoch_settled_has_report_send run hjyLtN (W.source_reverse q) hEvJy hHdJy hNoIY
          (hOutEmpty (W.target q)) hNotSearchY
      have hQNePx : q ≠ p_x := by
        intro hEq
        subst hEq
        obtain ⟨j_s, hjsLtA, u_js, hEvJs, hWinJs, hCasesJs⟩ := sent_initiate_handler_cases_with_branch run hSendA
        rw [hSrcQ] at hEvJs hWinJs hCasesJs
        have hjxLeJs : j_x ≤ j_s := by
          by_contra hLt
          have hMemJx := hWinJs j_x (by omega) (by omega)
          rw [hEmptyJx] at hMemJx; cases hMemJx
        rcases hCasesJs with ⟨_, _, hBrRelay⟩ | ⟨k_t, tl_s, hHdJs, hDoneJs, ⟨_, _⟩ | ⟨_, hSucc, _, _⟩⟩
        · by_cases hEqJs : j_x = j_s
          · subst hEqJs
            have hMem1 := hWinJs (j_x + 1) (Nat.lt_succ_self j_x) (by omega)
            have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
            rw [hPostJ, service_head_effect run.2 hEvX hHdX] at hMem1
            simp only [dispatch, receiveInitiate, ↓reduceIte] at hMem1
            have hIn := probe_outbox_no_initiate' (W.incident x) W.weight _ hMem1
            rw [hEmptyJx] at hIn
            simp only [List.nil_append, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hIn
            rcases hIn with ⟨e0, ⟨_, hNe0, _⟩, hEq0⟩
            exact hNe0 (Prod.mk.inj hEq0).1
          · obtain ⟨q_in, tl_i, hHdI⟩ := hBrRelay
            exact hNoIX j_s (by omega) (hjsLtA.trans haLtN) u_js q_in l' f' .searching tl_i hEvJs hHdI.2
        · have hjxLtJs : j_x < j_s := by
            rcases eq_or_lt_of_le hjxLeJs with hE | hL
            · subst hE; rw [hHdX] at hHdJs; cases hHdJs
            · exact hL
          obtain ⟨d0, hd0LtJx, u0, lbl0, hOccJx, hRecv0⟩ :=
            inbox_head_occurrence_has_delivery W.toLinks run hHdX
          obtain ⟨s0, hs0LtD0, t0, hSend0, hMatch0⟩ := receive_has_wire_occurrence run hRecv0
          have hJoinRev : JoinCompletedAt W.toLinks r (W.reverse q) j_s := by
            refine ⟨k_t, u_js, tl_s, ?_, ?_, ?_⟩
            · rwa [W.target_reverse, hSrcQ]
            · rwa [W.target_reverse, hSrcQ, W.reverse_reverse]
            · rwa [W.target_reverse, hSrcQ, W.reverse_reverse]
          obtain ⟨l_c, a_c, d_c, t_c, u_dc, _, lbl_c, hacLtDc, hdcLtJs, hSendC, hRecvC, hOccJs, hMatchC, _, hHdC⟩ :=
            JoinCompletedAt.wire_origin run hJoinRev
          rw [W.target_reverse, hSrcQ, W.reverse_reverse] at hOccJs hHdC
          have hLevS0 : (r.stateAt s0 (.inl (W.target q))).level < (r.stateAt n (.inl i)).level := by
            have hStrictY := wave_boundary_strict_install_global run minimum distinct onePort
              j_y (W.target q) (W.reverse q) l' f' .searching tl_y u_y hEvJy hHdJy
            have hLeY := hNoDropMono (W.target q) (by omega : s0 ≤ j_y)
            omega
          obtain ⟨j_b, hjbLtS0, u_b, hEvB, hWinB, hCasesB⟩ := sent_initiate_handler_cases_with_branch run hSend0
          rw [W.source_reverse] at hEvB hWinB hCasesB
          rcases hCasesB with ⟨hEqL, _, _⟩ | ⟨k_x, tl_b, hHdB, hDoneB, ⟨_, hEqL⟩ | ⟨hLeKx, hSuccB, _, _⟩⟩
          · omega
          · omega
          · have hJoinB : JoinCompletedAt W.toLinks r q j_b := ⟨k_x, u_b, tl_b, hEvB, hHdB, hDoneB⟩
            have hBrSrcB : HasBranch (r.stateAt j_b) x q := hSrcQ ▸ hJoinB.sender_branch run
            have hBrD0 : HasBranch (r.stateAt d0) x q := branch_persists run.2 (by omega) hBrSrcB
            have hacLtS0 : a_c < s0 := by
              by_contra hGe
              have hs0LtAc : s0 < a_c := lt_of_le_of_ne (Nat.le_of_not_lt hGe) (fun hE => by
                subst hE; rw [hSend0] at hSendC; cases hSendC)
              obtain ⟨q_c, hqcLtAc, act_c, u_qc, hEvQc, hAbsQc, hWinQc⟩ :=
                sent_connect_has_staging_snapshot run hSendC
              have hEmptyJb : (r.stateAt j_b (.inl (W.target q))).outbox = [] := by
                have hP := (run.2 j_b _ _ hEvB).2 (.inl (W.target q))
                unfold Participates at hP; split at hP
                · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
                · exact hP.2.2.2.2.1
              have hjbLeQc : j_b ≤ q_c := by
                by_contra hLt
                have hMem := (hWinQc j_b (by omega) (by omega)).1
                rw [W.source_reverse, hEmptyJb] at hMem; cases hMem
              rcases eq_or_lt_of_le hjbLeQc with hEqJb | hjbLtQc
              · subst hEqJb
                have hOutB1 : (r.stateAt (j_b + 1) (.inl (W.target q))).outbox =
                    [(W.reverse q, Packet.connect 0),
                     (W.reverse q, Packet.initiate ((wake (W.incident (W.target q)) W.weight
                       {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}).level + 1)
                       (W.weight (W.reverse q)) .searching)] := by
                  have hPostB : r.stateAt (j_b + 1) = u_b := by simp only [Path.stateAt, hEvB]
                  have hEffB := service_head_effect run.2 hEvB hHdB
                  have hSleepB : (r.stateAt j_b (.inl (W.target q))).phase = .asleep := by
                    have hEqU : u_qc = u_b := by
                      rw [hEvB] at hEvQc; exact (Prod.mk.inj (Option.some.inj hEvQc)).2.symm
                    have hStagedB : (W.reverse q, Packet.connect l_c) ∈ (u_qc (.inl (W.source (W.reverse q)))).outbox := by
                      rw [hEqU, ← hPostB]; exact (hWinQc (j_b + 1) (Nat.lt_succ_self j_b) hqcLtAc).1
                    rcases actual_connect_generation run hEvQc hAbsQc hStagedB with ⟨hEvW, _⟩ | ⟨_, _, _, _, hHdI, hC⟩
                    · rw [hEvB] at hEvQc; have hA := (Prod.mk.inj (Option.some.inj hEvQc)).1
                      rw [hEvW] at hA; cases hA
                    · cases hC with
                      | wakingConnect hW | wakingTest hW =>
                        have hW1 : (r.stateAt j_b (.inl (W.source (W.reverse q)))).phase = .asleep := hW.1
                        rwa [W.source_reverse] at hW1
                      | parentReport _ | changeRoot _ => rw [W.source_reverse, hHdB] at hHdI; cases (Prod.mk.inj (List.cons.inj hHdI).1).2
                  let sB : State Port := {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}
                  have hNbB : (wake (W.incident (W.target q)) W.weight sB).status (W.reverse q) ≠ .basic :=
                    hDoneB.resolve_left (Nat.not_lt_of_ge hLeKx)
                  have hNotLtB : ¬ k_x < (wake (W.incident (W.target q)) W.weight sB).level :=
                    Nat.not_lt_of_ge hLeKx
                  rw [hPostB, hEffB]
                  change (dispatch (W.incident (W.target q)) W.weight sB (W.reverse q) (.connect k_x)).outbox = _
                  unfold dispatch receiveConnect; dsimp only
                  rw [ite_eq_right hNotLtB, ite_eq_right hNbB]
                  simp only [emit]
                  have hWakeOut : (wake (W.incident (W.target q)) W.weight sB).outbox =
                      [(W.reverse q, Packet.connect 0)] := by
                    have hBasicB : sB.status (W.reverse q) = .basic :=
                      (sleeping_quiet_at run j_b (W.target q) hSleepB).2.2 (W.reverse q)
                    unfold wake at hNbB ⊢
                    rw [ite_eq_left hSleepB] at hNbB ⊢
                    cases hLst : least W.weight (W.incident (W.target q)) with
                    | none => rw [hLst] at hNbB; exact (hNbB hBasicB).elim
                    | some q0 =>
                      rw [hLst] at hNbB
                      simp only [emit, select, Function.update_apply] at hNbB
                      split_ifs at hNbB with hq
                      · subst hq; simp [emit, select, sB, hEmptyJb]
                      · exact (hNbB hBasicB).elim
                  rw [hWakeOut]; rfl
                have hStepO : ∀ k, j_b + 1 ≤ k → k ≤ s0 →
                    (r.stateAt k (.inl (W.target q))).outbox =
                      [(W.reverse q, Packet.connect 0),
                       (W.reverse q, Packet.initiate ((wake (W.incident (W.target q)) W.weight
                         {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}).level + 1)
                         (W.weight (W.reverse q)) .searching)] ∨
                    (r.stateAt k (.inl (W.target q))).outbox =
                      [(W.reverse q, Packet.initiate ((wake (W.incident (W.target q)) W.weight
                         {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}).level + 1)
                         (W.weight (W.reverse q)) .searching)] := by
                  intro k hk1 hk2
                  induction k, hk1 using Nat.le_induction with
                  | base => exact Or.inl hOutB1
                  | succ m' hm' ih =>
                    have hIH := ih (by omega)
                    have hNeO : (r.stateAt m' (.inl (W.target q))).outbox ≠ [] := by
                      rcases hIH with h1 | h2
                      · simp [h1]
                      · simp [h2]
                    cases hEvM : r.events.get? m' with
                    | none => simp only [Path.stateAt, hEvM]; exact hIH
                    | some ap =>
                      rcases ap with ⟨actM, uM⟩
                      have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
                      rw [hPM]
                      have hPart := (run.2 m' actM uM hEvM).2 (.inl (W.target q))
                      unfold Participates at hPart; split at hPart
                      · rw [hPart]; exact hIH
                      · cases actM with
                        | send e' m'p =>
                          rcases hPart with ⟨_, _, tlO, hHdO, hEqO⟩
                          rw [hEqO]; simp only
                          rcases hIH with h1 | h2
                          · rw [h1] at hHdO; cases (List.cons.inj hHdO).2; exact Or.inr rfl
                          · rw [h2] at hHdO; cases (List.cons.inj hHdO).2
                            exfalso
                            have hMem := (hWinQc (m' + 1) (by omega) (by omega)).1
                            rw [W.source_reverse, hPM, hEqO] at hMem; cases hMem
                        | receive _ _ => rcases hPart with ⟨_, hEqO⟩; rw [hEqO]; exact hIH
                        | stop _ => rcases hPart with ⟨_, hEqO⟩; rw [hEqO]; exact hIH
                        | respond _ x' => exact x'.elim
                        | invoke _ x' =>
                          cases x'; rcases hPart with ⟨_, hEqO⟩
                          have hAw : (r.stateAt m' (.inl (W.target q))).phase ≠ .asleep := by
                            intro hAs
                            have hE := (sleeping_quiet_at run m' (W.target q) hAs).1
                            exact hNeO hE
                          rw [hEqO]; unfold wakeInput wake
                          by_cases hSt : (r.stateAt m' (.inl (W.target q))).stopped = true
                          · simp only [hSt, ↓reduceIte]; exact hIH
                          · simp only [hSt, ↓reduceIte, hAw]; exact hIH
                        | internal _ _ => exact (hNeO hPart.2.2.2.2.1).elim
                have hPartS0 := (run.2 s0 _ _ hSend0).2 (.inl (W.target q))
                have hLocalS0 : localStep W.toLinks (W.target q) (r.stateAt s0 (.inl (W.target q)))
                    (.send (W.reverse q) (.initiate (r.stateAt n (.inl i)).level f_x .searching))
                    (t0 (.inl (W.target q))) := by
                  unfold Participates at hPartS0; split at hPartS0
                  · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, W.source_reverse]
                  · exact hPartS0
                rcases hLocalS0 with ⟨_, _, tlS0, hHdS0, hEqS0⟩
                have hPostS0 : r.stateAt (s0 + 1) = t0 := by simp only [Path.stateAt, hSend0]
                have hMemS01 := (hWinQc (s0 + 1) (by omega) hs0LtAc).1
                rw [W.source_reverse, hPostS0, hEqS0] at hMemS01
                rcases hStepO s0 hjbLtS0 le_rfl with h1 | h2
                · rw [h1] at hHdS0; cases (Prod.mk.inj (List.cons.inj hHdS0).1).2
                · rw [h2] at hHdS0; cases (List.cons.inj hHdS0).2; cases hMemS01
              · have hNbJb1 : (r.stateAt (j_b + 1) (.inl (W.target q))).status (W.reverse q) ≠ .basic := by
                  have hPostB : r.stateAt (j_b + 1) = u_b := by simp only [Path.stateAt, hEvB]
                  have hEffB := service_head_effect run.2 hEvB hHdB
                  let sB : State Port := {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}
                  rw [hPostB, hEffB]
                  change (dispatch (W.incident (W.target q)) W.weight sB (W.reverse q) (.connect k_x)).status (W.reverse q) ≠ .basic
                  unfold dispatch receiveConnect; dsimp only
                  have hNotLtB : ¬ k_x < (wake (W.incident (W.target q)) W.weight sB).level :=
                    Nat.not_lt_of_ge hLeKx
                  have hNbB : (wake (W.incident (W.target q)) W.weight sB).status (W.reverse q) ≠ .basic :=
                    hDoneB.resolve_left hNotLtB
                  rw [ite_eq_right hNotLtB, ite_eq_right hNbB]
                  exact hNbB
                have hNbQc : (r.stateAt q_c (.inl (W.target q))).status (W.reverse q) ≠ .basic := by
                  have hSt : ∀ k, j_b + 1 ≤ k → (r.stateAt k (.inl (W.target q))).status (W.reverse q) ≠ .basic := by
                    intro k hk
                    induction k, hk using Nat.le_induction with
                    | base => exact hNbJb1
                    | succ m _ ih =>
                      cases hEvM : r.events.get? m with
                      | none => simp [Path.stateAt, hEvM]; exact ih
                      | some ap =>
                        rcases ap with ⟨actM, uM⟩
                        have hPM : r.stateAt (m + 1) = uM := by simp only [Path.stateAt, hEvM]
                        rw [hPM]; have hPart := (run.2 m actM uM hEvM).2 (.inl (W.target q))
                        unfold Participates at hPart; split at hPart
                        · rw [hPart]; exact ih
                        · exact (local_step_keeps_marks hPart).nonbasic _ ih
                  exact hSt q_c (Nat.succ_le_of_lt hjbLtQc)
                have hPostQc : r.stateAt (q_c + 1) = u_qc := by simp only [Path.stateAt, hEvQc]
                have hStagedQc : (W.reverse q, Packet.connect l_c) ∈ (u_qc (.inl (W.source (W.reverse q)))).outbox :=
                  hPostQc ▸ (hWinQc (q_c + 1) (Nat.lt_succ_self q_c) hqcLtAc).1
                cases hStQc : (r.stateAt q_c (.inl (W.target q))).status (W.reverse q) with
                | basic => exact hNbQc hStQc
                | branch =>
                  have hStQc' : (r.stateAt q_c (.inl (W.source (W.reverse q)))).status (W.reverse q) = .branch := by
                    rwa [W.source_reverse]
                  rcases actual_connect_generation run hEvQc hAbsQc hStagedQc with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
                  · have hB := (sleeping_quiet_at run q_c (W.source (W.reverse q)) hW.1).2.2 (W.reverse q)
                    rw [hB] at hStQc'; cases hStQc'
                  · cases hC with
                    | wakingConnect hW | wakingTest hW =>
                      have hB := (sleeping_quiet_at run q_c (W.source (W.reverse q)) hW.1).2.2 (W.reverse q)
                      rw [hB] at hStQc'; cases hStQc'
                    | parentReport hR | changeRoot hR => exact hR.2.1 hStQc'
                | rejected =>
                  exact wave_boundary_not_rejected_at_connect_staging run minimum distinct onePort
                    hEvQc hAbsQc hStagedQc (by rwa [W.source_reverse])
            have hdcLtD0 : d_c < d0 :=
              wire_occurrence_receive_lt_of_send_lt hacLtS0 hSendC hMatchC hMatch0
            have hNotAtJx := fifo_connect_before_initiate_leaves_before_install run hSrcQ hdcLtD0 hd0LtJx
              hRecvC hRecv0 hBrD0 hOccJx
            have hAbsentLater : ∀ k, j_x ≤ k → (d_c, q, Packet.connect l_c) ∉ inboxOccurrences W.toLinks r x k := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => exact hNotAtJx
              | succ m' hm' ih =>
                intro hIn
                cases hEvM : r.events.get? m' with
                | none => simp only [inboxOccurrences, hEvM] at hIn; exact ih hIn
                | some ap =>
                  rcases ap with ⟨actM, uM⟩
                  cases actM with
                  | receive e_r pkt_r =>
                    by_cases hT : W.target e_r = x
                    · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte, List.mem_append, List.mem_singleton] at hIn
                      rcases hIn with hOld | hEq
                      · exact ih hOld
                      · have := (Prod.mk.inj hEq).1; omega
                    · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hIn; exact ih hIn
                  | send _ _ | invoke _ _ | stop _ | respond _ _ =>
                    simp only [inboxOccurrences, hEvM] at hIn; exact ih hIn
                  | internal y x' =>
                    cases x'
                    by_cases hY : y = x
                    · subst y
                      simp only [inboxOccurrences, hEvM, ↓reduceIte] at hIn
                      cases hCur : inboxOccurrences W.toLinks r x m' with
                      | nil => rw [hCur] at hIn; simp at hIn
                      | cons hd tl =>
                        rw [hCur] at hIn ih
                        split_ifs at hIn
                        · simp only [List.tail_cons, List.take_succ_cons, List.take_zero,
                            List.mem_append, List.mem_singleton] at hIn
                          rcases hIn with hT | hH
                          · exact ih (List.mem_cons_of_mem _ hT)
                          · exact ih (hH ▸ List.mem_cons_self ..)
                        · exact ih (List.mem_cons_of_mem _ hIn)
                    · simp only [inboxOccurrences, hEvM, hY, ↓reduceIte] at hIn; exact ih hIn
            exact hAbsentLater j_s hjxLtJs.le (hOccJs ▸ List.mem_cons_self ..)
        · omega
      rcases sent_wire_ordinal_pending_or_delivered run hSendR hsrLtN with hW | ⟨d_r, hsrLtDr, hdrLtN, u_dr, hRecvR, _⟩
      · exfalso; have hE := hWireEmpty (W.reverse q); simp [wirePackets, hE] at hW
      · have hNotDefRep : ¬ DeferredAt (W.incident (W.target (W.reverse q))) W.weight
            (r.stateAt n (.inl (W.target (W.reverse q)))) (W.reverse (W.reverse q)) (.report w_r) := by
          rw [W.target_reverse, W.reverse_reverse, hSrcQ]
          intro hD
          simp only [DeferredAt, hParX] at hD
          exact hQNePx (Option.some.inj hD.1).symm
        obtain ⟨k_d, t_d, tl_d, hdrLtKd, hkdLtN, hEvKd, hHdKd, _⟩ :=
          quiet_delivered_nondeferred_serviced run hdrLtN hRecvR allDef hNotDefRep
        rw [W.target_reverse, hSrcQ] at hEvKd
        rw [W.target_reverse, hSrcQ, W.reverse_reverse] at hHdKd
        refine ⟨k_d, ?_, q, l', f', t_s, w_r, t_d, tl_d, hSrcQ, hSendA, hEvKd, hHdKd⟩
        simp only [debits, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, q, w_r, t_d, tl_d, hQNePx, hEvKd, hHdKd⟩
  have hSendsNodup : sends.Nodup := (List.nodup_range' ..).filter _
  have hDebitsNodup : debits.Nodup := (List.nodup_range' ..).filter _
  let fMap : Nat → Nat := fun a => if h : a ∈ sends then (hMapExists a h).choose else 0
  have hMapsTo : ∀ a ∈ sends.toFinset, fMap a ∈ debits.toFinset := by
    intro a ha
    rw [List.mem_toFinset] at ha ⊢
    simp only [fMap, dite_eq_left ha]
    exact (hMapExists a ha).choose_spec.1
  have hInj : Set.InjOn fMap (sends.toFinset : Set Nat) := by
    intro a1 ha1 a2 ha2 hEq
    rw [Finset.mem_coe, List.mem_toFinset] at ha1 ha2
    simp only [fMap, dite_eq_left ha1, dite_eq_left ha2] at hEq
    obtain ⟨_, q1, l1, f1, t1, w1, td1, tld1, hSrc1, hSend1, hEv1, hHd1⟩ := (hMapExists a1 ha1).choose_spec
    obtain ⟨_, q2, l2, f2, t2, w2, td2, tld2, hSrc2, hSend2, hEv2, hHd2⟩ := (hMapExists a2 ha2).choose_spec
    rw [hEq] at hEv1 hHd1
    rw [hHd2] at hHd1
    have hqEq : q1 = q2 := (Prod.mk.inj (List.cons.inj hHd1).1).1.symm
    subst hqEq
    by_contra hNe
    have hNotLt : ∀ {b1 b2 lb1 lb2 fb1 fb2 tb1 tb2}, j_x + 1 ≤ b1 → b1 < b2 → b2 < n →
        r.events.get? b1 = some (.send q1 (.initiate lb1 fb1 .searching), tb1) →
        r.events.get? b2 = some (.send q1 (.initiate lb2 fb2 .searching), tb2) → False := by
      intro b1 b2 lb1 lb2 fb1 fb2 tb1 tb2 hb1lo hb12 hb2n hs1 hs2
      have hAdjQ : (CompletedJoinGraph W r n).Adj x (W.target q1) := by
        have h1 := (hCert b1).ext.boundary.completedInitiate q1 lb1 fb1 .searching tb1 hs1
        rw [hSrc1] at h1
        exact completed_join_graph_mono W (hb12.trans hb2n).le h1
      have hLevY : (r.stateAt n (.inl (W.target q1))).level = (r.stateAt n (.inl i)).level := by
        rw [aligned (W.target q1), aligned i]
        exact (completedLevels_eq_of_reachable W (hReachX.trans hAdjQ.reachable)).symm
      rcases sent_wire_ordinal_pending_or_delivered run hs1 (hb12.trans hb2n) with hW | ⟨d1, hb1d1, hd1n, ud1, hr1, hm1⟩
      · exfalso; have hE := hWireEmpty q1; simp [wirePackets, hE] at hW
      rcases sent_wire_ordinal_pending_or_delivered run hs2 hb2n with hW | ⟨d2, hb2d2, hd2n, ud2, hr2, hm2⟩
      · exfalso; have hE := hWireEmpty q1; simp [wirePackets, hE] at hW
      have hd12 : d1 < d2 := wire_occurrence_receive_lt_of_send_lt hb12 hs1 hm1 hm2
      have hNotDef1 : ¬ DeferredAt (W.incident (W.target q1)) W.weight
          (r.stateAt n (.inl (W.target q1))) (W.reverse q1) (.initiate lb1 fb1 .searching) := by
        intro hD; simp [DeferredAt] at hD
      have hNotDef2 : ¬ DeferredAt (W.incident (W.target q1)) W.weight
          (r.stateAt n (.inl (W.target q1))) (W.reverse q1) (.initiate lb2 fb2 .searching) := by
        intro hD; simp [DeferredAt] at hD
      obtain ⟨j1, uj1, ltl1, _, hj1n, hEvJ1, hOcc1⟩ :=
        quiet_delivered_occurrence_serviced run hd1n hr1 allDef hNotDef1
      obtain ⟨j2, uj2, ltl2, _, hj2n, hEvJ2, hOcc2⟩ :=
        quiet_delivered_occurrence_serviced run hd2n hr2 allDef hNotDef2
      have hj1NeJ2 : j1 ≠ j2 := by
        intro hE; subst hE; rw [hOcc1] at hOcc2
        have hD := (Prod.mk.inj (List.cons.inj hOcc2).1).1; omega
      have hHdJ1 : (r.stateAt j1 (.inl (W.target q1))).inbox =
          (W.reverse q1, .initiate lb1 fb1 .searching) :: ltl1.map Prod.snd := by
        have hE := (inbox_occurrences_erase W.toLinks run (W.target q1) j1).symm
        rw [hOcc1, List.map_cons] at hE; exact hE
      have hHdJ2 : (r.stateAt j2 (.inl (W.target q1))).inbox =
          (W.reverse q1, .initiate lb2 fb2 .searching) :: ltl2.map Prod.snd := by
        have hE := (inbox_occurrences_erase W.toLinks run (W.target q1) j2).symm
        rw [hOcc2, List.map_cons] at hE; exact hE
      have hLb1Ge : (r.stateAt n (.inl i)).level ≤ lb1 := by
        have hTag := sent_initiate_advertises_current_tag_or_successor run hs1
        rw [hSrc1] at hTag
        have hLevB1 : (r.stateAt b1 (.inl x)).level = (r.stateAt n (.inl i)).level := by
          have h1 := hNoDropMono x hb1lo
          have h2 := hNoDropMono x (hb12.trans hb2n).le
          have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
          have hLevJ1 : (r.stateAt (j_x + 1) (.inl x)).level = (r.stateAt n (.inl i)).level := by
            rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
          omega
        rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
      have hLb2Ge : (r.stateAt n (.inl i)).level ≤ lb2 := by
        have hTag := sent_initiate_advertises_current_tag_or_successor run hs2
        rw [hSrc1] at hTag
        have hLevB2 : (r.stateAt b2 (.inl x)).level = (r.stateAt n (.inl i)).level := by
          have h1 := hNoDropMono x (by omega : j_x + 1 ≤ b2)
          have h2 := hNoDropMono x hb2n.le
          have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
          have hLevJ1 : (r.stateAt (j_x + 1) (.inl x)).level = (r.stateAt n (.inl i)).level := by
            rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
          omega
        rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
      rcases lt_or_gt_of_ne hj1NeJ2 with h12 | h21
      · have hPost1 : r.stateAt (j1 + 1) = uj1 := by simp only [Path.stateAt, hEvJ1]
        have hLev1 : (r.stateAt (j1 + 1) (.inl (W.target q1))).level = lb1 := by
          rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
        have hStrict2 := wave_boundary_strict_install_global run minimum distinct onePort
          j2 (W.target q1) (W.reverse q1) lb2 fb2 .searching _ uj2 hEvJ2 hHdJ2
        have hPost2 : r.stateAt (j2 + 1) = uj2 := by simp only [Path.stateAt, hEvJ2]
        have hLev2 : (r.stateAt (j2 + 1) (.inl (W.target q1))).level = lb2 := by
          rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
        have hM1 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt h12)
        have hM2 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt hj2n)
        rw [Nat.succ_eq_add_one] at hM1 hM2
        omega
      · have hPost2 : r.stateAt (j2 + 1) = uj2 := by simp only [Path.stateAt, hEvJ2]
        have hLev2 : (r.stateAt (j2 + 1) (.inl (W.target q1))).level = lb2 := by
          rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
        have hStrict1 := wave_boundary_strict_install_global run minimum distinct onePort
          j1 (W.target q1) (W.reverse q1) lb1 fb1 .searching _ uj1 hEvJ1 hHdJ1
        have hPost1 : r.stateAt (j1 + 1) = uj1 := by simp only [Path.stateAt, hEvJ1]
        have hLev1 : (r.stateAt (j1 + 1) (.inl (W.target q1))).level = lb1 := by
          rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
        have hM1 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt h21)
        have hM2 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt hj1n)
        rw [Nat.succ_eq_add_one] at hM1 hM2
        omega
    have ha1B : j_x + 1 ≤ a1 ∧ a1 < n := by
      simp only [sends, List.mem_filter, List.mem_range'] at ha1; omega
    have ha2B : j_x + 1 ≤ a2 ∧ a2 < n := by
      simp only [sends, List.mem_filter, List.mem_range'] at ha2; omega
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · exact hNotLt ha1B.1 hlt ha2B.2 hSend1 hSend2
    · exact hNotLt ha2B.1 hgt ha1B.2 hSend2 hSend1
  have hCard := Finset.card_le_card_of_injOn fMap hMapsTo hInj
  rw [List.toFinset_card_of_nodup hSendsNodup, List.toFinset_card_of_nodup hDebitsNodup] at hCard
  dsimp only [sends, debits] at hCard
  omega

/-- Local copy of `no_installation_of_live_slot` using global `WaveBoundaryCertificate`:
while `y` holds `testing = some e` across `[lo, hi]`, `y` cannot service any
`Initiate` in `[lo, hi)`. -/
private theorem wave_boundary_no_installation_of_live_slot [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {lo hi : Nat} {y : Node} {e : Port}
    (hSrc : W.source e = y)
    (hLive : ∀ k, lo ≤ k → k ≤ hi → (r.stateAt k (.inl y)).testing = some e) :
    NoInstallation r y lo hi := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  intro k hk1 hk2 u q l f mode tail hEv hHead
  have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
  have hBefore := (hCert k).ext.boundary.counts
  have hAfter : ProbeMessageInvariant W.toLinks u := hPost ▸ (hCert (k + 1)).ext.boundary.counts
  cases mode with
  | searching =>
    exact (searching_initiate_preserves_iff_no_owned_slot W.toLinks run hEv hHead hBefore).1
      hAfter e hSrc (hLive k hk1 hk2.le)
  | settled =>
    have hq := (hCert k).ext.quietWave y q l f u tail hEv hHead
    have hL := hLive k hk1 hk2.le
    rw [hL] at hq
    exact absurd hq.1 (by simp)

/-- Under global `WaveBoundaryCertificate`, any completed join `JoinCompletedAt W.toLinks r q0 c`
leaves `HasBranch (r.stateAt (c + 1)) (W.target q0) (W.reverse q0)`. -/
private theorem wave_boundary_join_completed_receiver_branch [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q0 : Port} {c : Nat}
    (hJoin : JoinCompletedAt W.toLinks r q0 c) :
    HasBranch (r.stateAt (c + 1)) (W.target q0) (W.reverse q0) := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  rcases hJoin with ⟨l_j, u_j, tl_j, hEvJ, hHdJ, hDoneJ⟩
  have hPC : r.stateAt (c + 1) = u_j := by simp only [Path.stateAt, hEvJ]
  rw [HasBranch, hPC, service_head_effect run.2 hEvJ hHdJ]
  let s0 : State Port := {r.stateAt c (.inl (W.target q0)) with inbox := tl_j}
  change (receiveConnect (W.incident (W.target q0)) W.weight s0 (W.reverse q0) l_j).status (W.reverse q0) = .branch
  unfold receiveConnect; dsimp only
  split
  · cases (wake (W.incident (W.target q0)) W.weight s0).core with
    | none => simp [select]
    | some _ => dsimp only; split <;> simp [emit, select]
  · next hNotLt =>
    have hNb : (wake (W.incident (W.target q0)) W.weight s0).status (W.reverse q0) ≠ .basic :=
      hDoneJ.resolve_left hNotLt
    split
    · next hBas => exact (hNb hBas).elim
    · have hUnrejC : (r.stateAt c (.inl (W.target q0))).status (W.reverse q0) ≠ .rejected :=
        connect_service_port_unrejected run distinct onePort hEvJ hHdJ
          (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort c))
          (fun b _ e l f md tp ev => (hCert b).ext.boundary.completedInitiate e l f md tp ev)
      have hWkSt : (wake (W.incident (W.target q0)) W.weight s0).status (W.reverse q0) ≠ .rejected := by
        unfold wake; by_cases hAs : s0.phase = .asleep
        · simp only [hAs, ↓reduceIte]
          have hB := (sleeping_quiet_at run c (W.target q0) hAs).2.2 (W.reverse q0)
          cases least W.weight (W.incident (W.target q0)) with
          | none => simp [s0, hB]
          | some p0 => unfold emit select; by_cases hE : W.reverse q0 = p0 <;> simp [hE, s0, hB]
        · simp [hAs, s0, hUnrejC]
      cases hStW : (wake (W.incident (W.target q0)) W.weight s0).status (W.reverse q0) with
      | basic => exact (hNb hStW).elim
      | rejected => exact (hWkSt hStW).elim
      | branch => exact hStW

/-- Inside a level-`L` searching epoch on one side of a cut core edge `core`,
any finite `bestWeight = some v` at step `k ≤ n` traces back to an
`AcceptExchange` at some `y` on the SAME side of `cut`, with
`x.testLevel = L` and `x.testCore = some f`. -/
theorem wave_boundary_searching_epoch_bestWeight_to_cut_accept [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n L f v : Nat} {core : Port} {root : Node}
    (_hCoreAdj : (CompletedJoinGraph W r n).Adj (W.source core) (W.target core))
    (hCoreInst1 : ∃ j1 u1 tl1, j1 < n ∧ r.events.get? j1 = some (.internal (W.source core) (), u1) ∧
      (r.stateAt j1 (.inl (W.source core))).inbox = (core, .initiate L f .searching) :: tl1)
    (hCoreInst2 : ∃ j2 u2 tl2, j2 < n ∧ r.events.get? j2 = some (.internal (W.target core) (), u2) ∧
      (r.stateAt j2 (.inl (W.target core))).inbox = (W.reverse core, .initiate L f .searching) :: tl2)
    (hLevCore1 : (r.stateAt n (.inl (W.source core))).level = L)
    (hLevCore2 : (r.stateAt n (.inl (W.target core))).level = L)
    {k : Nat} {z : Node} {j_z : Nat} {p_z : Port} {u_z : Config Node Port} {tl_z : List (Port × Packet)}
    (hkLeN : k ≤ n)
    (hjzLtK : j_z < k)
    (hEvJz : r.events.get? j_z = some (.internal z (), u_z))
    (hHdJz : (r.stateAt j_z (.inl z)).inbox = (p_z, .initiate L f .searching) :: tl_z)
    (hNoInst : NoInstallation r z (j_z + 1) k)
    (hCutReach : ((CompletedJoinGraph W r n).deleteEdges {s(W.source core, W.target core)}).Reachable root z)
    (hBest : (r.stateAt k (.inl z)).bestWeight = some v) :
    ∃ m < k, ∃ y q, ∃ x : AcceptExchange W.toLinks r m y q,
      W.weight q = v ∧
      ((CompletedJoinGraph W r n).deleteEdges {s(W.source core, W.target core)}).Reachable root y ∧
      x.testLevel = L ∧ x.testCore = some f := by
  classical
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b} y, a ≤ b → (r.stateAt a (.inl y)).level ≤ (r.stateAt b (.inl y)).level := by
    intro a b y hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k y)
  induction k using Nat.strong_induction_on generalizing z j_z p_z u_z tl_z with
  | ind k ih =>
    have hPostJz : r.stateAt (j_z + 1) = u_z := by simp only [Path.stateAt, hEvJz]
    have hBestJz1 : (r.stateAt (j_z + 1) (.inl z)).bestWeight = none := by
      rw [hPostJz, service_head_effect run.2 hEvJz hHdJz]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j_z (.inl z)).status e == Status.basic) (W.incident z)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    have hLevJz1 : (r.stateAt (j_z + 1) (.inl z)).level = L := by
      rw [hPostJz, service_head_effect run.2 hEvJz hHdJz]; exact dispatch_initiate_sets_level ..
    have hCoreJz1 : (r.stateAt (j_z + 1) (.inl z)).core = some f := by
      rw [hPostJz, service_head_effect run.2 hEvJz hHdJz]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j_z (.inl z)).status e == Status.basic) (W.incident z)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    have hParJz1 : (r.stateAt (j_z + 1) (.inl z)).parent = some p_z := by
      rw [hPostJz, service_head_effect run.2 hEvJz hHdJz]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j_z (.inl z)).status e == Status.basic) (W.incident z)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    -- Find the first step `m ∈ [j_z + 1, k)` where `bestWeight` transitions to `some v`.
    have hFind : ∀ t, j_z + 1 ≤ t → t ≤ k → (r.stateAt t (.inl z)).bestWeight = some v →
        ∃ m, j_z + 1 ≤ m ∧ m < t ∧ (r.stateAt m (.inl z)).bestWeight ≠ some v ∧
          (r.stateAt (m + 1) (.inl z)).bestWeight = some v := by
      intro t ht1 ht2 hBt
      induction t, ht1 using Nat.le_induction with
      | base => rw [hBestJz1] at hBt; cases hBt
      | succ m' hm' iht =>
        by_cases hOld : (r.stateAt m' (.inl z)).bestWeight = some v
        · obtain ⟨m, h1, h2, h3, h4⟩ := iht (by omega) hOld
          exact ⟨m, h1, h2.trans (Nat.lt_succ_self m'), h3, h4⟩
        · exact ⟨m', hm', Nat.lt_succ_self m', hOld, hBt⟩
    obtain ⟨m, hjm, hmk, hOldM, hNewM⟩ := hFind k (Nat.succ_le_of_lt hjzLtK) le_rfl hBest
    cases hEvM : r.events.get? m with
    | none => simp only [Path.stateAt, hEvM] at hNewM; exact (hOldM hNewM).elim
    | some ap =>
      rcases ap with ⟨actM, uM⟩
      have hPostM : r.stateAt (m + 1) = uM := by simp only [Path.stateAt, hEvM]
      rw [hPostM] at hNewM
      have hPart := (run.2 m actM uM hEvM).2 (.inl z)
      unfold Participates at hPart; split at hPart
      · exact (hOldM (hPart ▸ hNewM)).elim
      · rename_i hNotAbsM
        have hMetaM := metadata_preserved_without_installation run hjm
          (fun t ht1 ht2 => hNoInst t ht1 (ht2.trans hmk))
        have hLevM : (r.stateAt m (.inl z)).level = L := hMetaM.2.1.trans hLevJz1
        have hCoreM : (r.stateAt m (.inl z)).core = some f := hMetaM.1.trans hCoreJz1
        have hParM : (r.stateAt m (.inl z)).parent = some p_z := hMetaM.2.2.trans hParJz1
        -- `actM` must be `.internal z ()` servicing either `.accept` or non-parent `.report (some v)`.
        cases actM with
        | send _ _ => rcases hPart with ⟨_, _, _, _, hEq⟩; rw [hEq] at hNewM; exact (hOldM hNewM).elim
        | receive _ _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hNewM; exact (hOldM hNewM).elim
        | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hNewM; exact (hOldM hNewM).elim
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq] at hNewM
          unfold wakeInput wake at hNewM
          by_cases hSt : (r.stateAt m (.inl z)).stopped = true
          · simp only [hSt] at hNewM; exact (hOldM hNewM).elim
          · simp only [hSt] at hNewM
            by_cases hAs : (r.stateAt m (.inl z)).phase = .asleep
            · simp only [hAs, ↓reduceIte] at hNewM
              cases hLst : least W.weight (W.incident z) with
              | none => rw [hLst] at hNewM; exact (hOldM hNewM).elim
              | some _ => rw [hLst] at hNewM; simp [emit, select] at hNewM; exact (hOldM hNewM).elim
            · simp only [hAs, ↓reduceIte] at hNewM; exact (hOldM hNewM).elim
        | internal y x' =>
          cases x'
          rcases hPart with ⟨hEqY, _, _, hNeInb, _, hEqH⟩
          subst y
          obtain ⟨⟨q, pkt⟩, tlM, hHdM⟩ := List.exists_cons_of_ne_nil hNeInb
          rw [hEqH] at hNewM; unfold handle at hNewM; rw [hHdM] at hNewM
          let s0 : State Port := {r.stateAt m (.inl z) with inbox := tlM}
          change (dispatch (W.incident z) W.weight s0 q pkt).bestWeight = some v at hNewM
          have hOldS0 : s0.bestWeight ≠ some v := hOldM
          cases pkt with
          | initiate l' f' m' =>
            exact (hNoInst m hjm hmk uM q l' f' m' tlM hEvM hHdM).elim
          | connect _ =>
            exfalso; unfold dispatch receiveConnect at hNewM; dsimp only at hNewM
            have hWkB : (wake (W.incident z) W.weight s0).bestWeight = s0.bestWeight := by
              unfold wake; by_cases hAs : s0.phase = .asleep
              · simp only [hAs, ↓reduceIte]
                cases least W.weight (W.incident z) <;> simp [emit, select]
              · simp [hAs]
            split at hNewM
            · cases hC : (wake (W.incident z) W.weight s0).core with
              | none => rw [hC] at hNewM; exact hOldS0 (hWkB ▸ hNewM)
              | some _ =>
                rw [hC] at hNewM; dsimp only at hNewM
                split at hNewM <;> exact hOldS0 (hWkB ▸ hNewM)
            · split at hNewM
              · exact hOldS0 (hWkB ▸ hNewM)
              · exact hOldS0 (hWkB ▸ hNewM)
          | test _ _ =>
            exfalso; unfold dispatch receiveTest at hNewM; dsimp only at hNewM
            have hWkB : (wake (W.incident z) W.weight s0).bestWeight = s0.bestWeight := by
              unfold wake; by_cases hAs : s0.phase = .asleep
              · simp only [hAs, ↓reduceIte]
                cases least W.weight (W.incident z) <;> simp [emit, select]
              · simp [hAs]
            have hPrB : ∀ s : State Port, (probe (W.incident z) W.weight s).bestWeight = s.bestWeight := by
              intro s; unfold probe
              cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident z)) with
              | none => unfold relayReport; split_ifs <;> (try cases s.parent) <;> simp [emit]
              | some _ => simp [emit]
            have hRjB : ∀ s : State Port, (rejectBasic s q).bestWeight = s.bestWeight := by
              intro s; unfold rejectBasic; split_ifs <;> rfl
            split at hNewM
            · exact hOldS0 (hWkB ▸ hNewM)
            · split at hNewM
              · exact hOldS0 (hWkB ▸ hNewM)
              · split at hNewM
                · rw [hPrB, hRjB, hWkB] at hNewM; exact hOldS0 hNewM
                · simp only [emit] at hNewM; rw [hRjB, hWkB] at hNewM; exact hOldS0 hNewM
          | reject =>
            exfalso; unfold dispatch at hNewM
            have hPrB : ∀ s : State Port, (probe (W.incident z) W.weight s).bestWeight = s.bestWeight := by
              intro s; unfold probe
              cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident z)) with
              | none => unfold relayReport; split_ifs <;> (try cases s.parent) <;> simp [emit]
              | some _ => simp [emit]
            have hRjB : ∀ s : State Port, (rejectBasic s q).bestWeight = s.bestWeight := by
              intro s; unfold rejectBasic; split_ifs <;> rfl
            rw [hPrB, hRjB] at hNewM; exact hOldS0 hNewM
          | changeRoot =>
            exfalso; unfold dispatch followBest at hNewM
            cases hBh : s0.bestHop with
            | none => rw [hBh] at hNewM; exact hOldS0 hNewM
            | some _ => rw [hBh] at hNewM; dsimp only at hNewM; split at hNewM <;> (simp [emit, select] at hNewM; exact hOldS0 hNewM)
          | accept =>
            unfold dispatch at hNewM
            have hRelB : ∀ s : State Port, (relayReport s).bestWeight = s.bestWeight := by
              intro s; unfold relayReport; split_ifs <;> (try cases s.parent) <;> simp [emit]
            rw [hRelB] at hNewM
            unfold updateBest at hNewM; dsimp only at hNewM
            split_ifs at hNewM with hImp
            · have hWgt : W.weight q = v := Option.some.inj hNewM
              have hMemAcc : (q, Packet.accept) ∈ (r.stateAt m (.inl z)).inbox := hHdM ▸ List.mem_cons_self ..
              have hSrcQ : W.source q = z := by
                obtain ⟨d_a, _, _, _, hOccA, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHdM
                obtain ⟨_, _, _, hTgtA⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccA ▸ List.mem_cons_self ..)
                rwa [W.target_reverse] at hTgtA
              have hSlotM : (r.stateAt m (.inl z)).testing = some q := by
                have hCnt := (hCert m).ext.boundary.counts q
                rw [hSrcQ] at hCnt
                have hPos : 0 < probeMessages W.toLinks (r.stateAt m) q := by
                  unfold probeMessages
                  apply Nat.add_pos_left
                  apply Nat.add_pos_right
                  exact (buffered_count_positive W.toLinks run m hMemAcc testReply rfl).2
                split_ifs at hCnt with hEq
                · exact hEq
                · omega
              have hUnrejM : ∀ t ≤ m, (r.stateAt t (.inl z)).status q ≠ .rejected := by
                intro t ht hRej
                cases hStM : (r.stateAt m (.inl z)).status q with
                | rejected => exact active_port_unrejected_invariant.stateAt run m z q hSlotM hStM
                | basic =>
                  have hNb : ∀ k, t ≤ k → (r.stateAt k (.inl z)).status q ≠ .basic := by
                    intro k hk
                    induction k, hk using Nat.le_induction with
                    | base => rw [hRej]; simp
                    | succ m' hm' ihR =>
                      cases hEvR : r.events.get? m' with
                      | none => simpa [Path.stateAt, hEvR] using ihR
                      | some apR =>
                        rcases apR with ⟨actR, uR⟩
                        have hPR : r.stateAt (m' + 1) = uR := by simp only [Path.stateAt, hEvR]
                        rw [hPR]; have hPartR := (run.2 m' actR uR hEvR).2 (.inl z)
                        unfold Participates at hPartR; split at hPartR
                        · rw [hPartR]; exact ihR
                        · exact (local_step_keeps_marks hPartR).nonbasic _ ihR
                  exact hNb m ht hStM
                | branch =>
                  have hReachT := rejected_port_endpoints_completed_connected run distinct
                    (fun b _ e l f md tp ev => (hCert b).ext.boundary.completedInitiate e l f md tp ev)
                    (by rwa [hSrcQ] : (r.stateAt t (.inl (W.source q))).status q = .rejected)
                  rw [hSrcQ] at hReachT
                  have hNotAdjT : ¬ (CompletedJoinGraph W r t).Adj z (W.target q) := by
                    intro hA
                    rcases hA with ⟨q0, hS0, hT0, ⟨c, hc, hJ0⟩⟩ | ⟨q0, hS0, hT0, ⟨c, hc, hJ0⟩⟩
                    · have hEqQ : q0 = q := onePort (hS0.trans hSrcQ.symm) hT0
                      have hBrT : HasBranch (r.stateAt t) z q := by
                        rw [← hEqQ, ← hS0]; exact branch_persists run.2 hc.le (hJ0.sender_branch run)
                      unfold HasBranch at hBrT; rw [hRej] at hBrT; cases hBrT
                    · have hEqQ : W.reverse q0 = q :=
                        onePort ((W.source_reverse q0).trans (hT0.trans hSrcQ.symm)) ((W.target_reverse q0).trans hS0)
                      have hBrT : HasBranch (r.stateAt t) z q := by
                        rw [← hEqQ, ← hT0]
                        exact branch_persists run.2 (Nat.succ_le_of_lt hc)
                          (wave_boundary_join_completed_receiver_branch run minimum distinct onePort hJ0)
                      unfold HasBranch at hBrT; rw [hRej] at hBrT; cases hBrT
                  have hBrAdjM : (BranchGraph W (r.stateAt m)).Adj z (W.target q) :=
                    Or.inl ⟨q, hSrcQ, rfl, hStM⟩
                  have hForestM : (BranchGraph W (r.stateAt m)).IsAcyclic :=
                    minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort m)
                  obtain ⟨p⟩ := hReachT
                  have hLe : CompletedJoinGraph W r t ≤ BranchGraph W (r.stateAt m) :=
                    (completed_join_graph_mono W ht).trans (completed_join_graph_le_branch W run m)
                  have hCutLe : CompletedJoinGraph W r t ≤ (BranchGraph W (r.stateAt m)).deleteEdges {s(z, W.target q)} := by
                    intro u v huv
                    refine ⟨hLe huv, ?_⟩
                    intro hEq
                    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hEq.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hNotAdjT huv
                    · exact hNotAdjT huv.symm
                  have hCutBr : ((BranchGraph W (r.stateAt m)).deleteEdges {s(z, W.target q)}).Reachable z (W.target q) :=
                    ⟨p.mapLe hCutLe⟩
                  exact (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hForestM) hBrAdjM)) hCutBr
              obtain ⟨xchg, _, hLiveX, _⟩ := buffered_unrejected_accept_has_live_exchange run hMemAcc
                hUnrejM (fun t _ => (hCert t).ext.boundary.counts)
              have hNoInstXM : NoInstallation r z xchg.testSend m :=
                wave_boundary_no_installation_of_live_slot run minimum distinct onePort hSrcQ hLiveX
              have hTagEq : (r.stateAt m (.inl z)).level = xchg.testLevel ∧
                  (r.stateAt m (.inl z)).core = xchg.testCore := by
                by_contra hNe
                have hChg : (r.stateAt m (.inl z)).level ≠ xchg.testLevel ∨
                    (r.stateAt m (.inl z)).core ≠ xchg.testCore := by
                  by_cases hl : (r.stateAt m (.inl z)).level = xchg.testLevel
                  · exact Or.inr (fun hc => hNe ⟨hl, hc⟩)
                  · exact Or.inl hl
                obtain ⟨t0, hlo, hhi, u0, q0, l0, f0, m0, tl0, ev0, hd0⟩ :=
                  xchg.tag_change_requires_installation run hChg
                exact hNoInstXM t0 hlo hhi u0 q0 l0 f0 m0 tl0 ev0 hd0
              exact ⟨m, hmk, z, q, xchg, hWgt, hCutReach, hTagEq.1.symm.trans hLevM, hTagEq.2.symm.trans hCoreM⟩
            · exact (hOldS0 hNewM).elim
          | report w =>
            unfold dispatch receiveReport at hNewM; dsimp only at hNewM
            split_ifs at hNewM with hNotPar
            · have hRelB : ∀ s : State Port, (relayReport s).bestWeight = s.bestWeight := by
                intro s; unfold relayReport; split_ifs <;> (try cases s.parent) <;> simp [emit]
              rw [hRelB] at hNewM; unfold updateBest at hNewM; dsimp only at hNewM
              split_ifs at hNewM with hImp
              · have hwEq : w = some v := hNewM
                subst hwEq
                have hQNePz : q ≠ p_z := fun hEq => hNotPar (by rw [hParM, hEq])
                have hDeb : ChildReportDebit r z m := ⟨q, some v, uM, tlM, hEvM, hHdM, hNotPar⟩
                obtain ⟨orig⟩ := (hCert m).ext.boundary.origins z hDeb
                have hQEq : orig.debit.port = q := by
                  have hH1 := orig.debit.head
                  have hErase := inbox_occurrences_erase W.toLinks run z m
                  rw [hH1, List.map_cons] at hErase
                  rw [hHdM] at hErase
                  exact (Prod.mk.inj (List.cons.inj hErase).1).1
                have hWEq : orig.debit.value = some v := by
                  have hH1 := orig.debit.head
                  have hErase := inbox_occurrences_erase W.toLinks run z m
                  rw [hH1, List.map_cons] at hErase
                  rw [hHdM] at hErase
                  exact Packet.report.inj (Prod.mk.inj (List.cons.inj hErase).1).2
                have hReqGt : j_z < orig.epoch.requestSend :=
                  wave_boundary_no_stale_child_report_debit run minimum distinct onePort
                    (by omega) ⟨p_z, u_z, L, f, .searching, tl_z, hEvJz, hHdJz⟩ orig
                have hReqLtM : orig.epoch.requestSend < m :=
                  orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
                    (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))
                have hMetaReq := metadata_preserved_without_installation run (Nat.succ_le_of_lt hReqGt)
                  (fun t ht1 ht2 => hNoInst t ht1 (ht2.trans (hReqLtM.trans hmk)))
                have hLevReq : (r.stateAt orig.epoch.requestSend (.inl z)).level = L :=
                  hMetaReq.2.1.trans hLevJz1
                have hCoreReq : (r.stateAt orig.epoch.requestSend (.inl z)).core = some f :=
                  hMetaReq.1.trans hCoreJz1
                obtain ⟨q_s, l_s, f_s, t_s, hEvS, hSrcS, hLevS⟩ := orig.counted
                have hSendEq := orig.epoch.sendEvent
                rw [hEvS] at hSendEq
                have hActEq := PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendEq)).1
                have hPktEq := Packet.initiate.inj hActEq.2
                have hPortEq : q_s = q := hActEq.1.trans hQEq
                have hModeEq : orig.epoch.mode = .searching := hPktEq.2.2.symm
                have hLevEp : orig.epoch.level = L := by
                  rw [← hPktEq.1, hLevS, hLevReq]
                have hCoreEp : orig.epoch.core = f := by
                  have hTag := sent_initiate_advertises_current_tag_or_successor run hEvS
                  dsimp only at hTag
                  rw [hSrcS, hLevReq, hCoreReq] at hTag
                  rcases hTag with ⟨hC, _⟩ | ⟨hSucc, _, _⟩
                  · rw [← hPktEq.2.1]; exact Option.some.inj hC.symm
                  · rw [hLevS, hLevReq] at hSucc; omega
                have hSrcQ : W.source q = z := hPortEq ▸ hSrcS
                have hAdjQ : (CompletedJoinGraph W r n).Adj z (W.target q) := by
                  have h1 := (hCert orig.epoch.requestSend).ext.boundary.completedInitiate
                    orig.debit.port orig.epoch.level orig.epoch.core orig.epoch.mode
                    orig.epoch.sendState orig.epoch.sendEvent
                  rw [hQEq, hSrcQ] at h1
                  exact completed_join_graph_mono W (hReqLtM.trans (hmk.trans_le hkLeN)).le h1
                have hNotCoreEdge : s(z, W.target q) ≠ s(W.source core, W.target core) := by
                  intro hEdge
                  have hUniqueInst : ∀ {y_u j_a j_b p_a p_b u_a u_b tl_a tl_b},
                      (r.stateAt n (.inl y_u)).level = L → j_a < n → j_b < n →
                      r.events.get? j_a = some (.internal y_u (), u_a) →
                      (r.stateAt j_a (.inl y_u)).inbox = (p_a, .initiate L f .searching) :: tl_a →
                      r.events.get? j_b = some (.internal y_u (), u_b) →
                      (r.stateAt j_b (.inl y_u)).inbox = (p_b, .initiate L f .searching) :: tl_b →
                      p_a = p_b := by
                    intro y_u j_a j_b p_a p_b u_a u_b tl_a tl_b hLu hja hjb hea hha heb hhb
                    rcases lt_trichotomy j_a j_b with hlt | rfl | hgt
                    · exfalso
                      have hSt := wave_boundary_strict_install_global run minimum distinct onePort
                        j_b y_u p_b L f .searching tl_b u_b heb hhb
                      have hPostA : r.stateAt (j_a + 1) = u_a := by simp only [Path.stateAt, hea]
                      have hLevA : (r.stateAt (j_a + 1) (.inl y_u)).level = L := by
                        rw [hPostA, service_head_effect run.2 hea hha]; exact dispatch_initiate_sets_level ..
                      have hPostB : r.stateAt (j_b + 1) = u_b := by simp only [Path.stateAt, heb]
                      have hLevB : (r.stateAt (j_b + 1) (.inl y_u)).level = L := by
                        rw [hPostB, service_head_effect run.2 heb hhb]; exact dispatch_initiate_sets_level ..
                      have hM := hNoDropMono y_u (Nat.succ_le_of_lt hlt)
                      rw [Nat.succ_eq_add_one] at hM; omega
                    · rw [hha] at hhb; exact (Prod.mk.inj (List.cons.inj hhb).1).1
                    · exfalso
                      have hSt := wave_boundary_strict_install_global run minimum distinct onePort
                        j_a y_u p_a L f .searching tl_a u_a hea hha
                      have hPostA : r.stateAt (j_a + 1) = u_a := by simp only [Path.stateAt, hea]
                      have hLevA : (r.stateAt (j_a + 1) (.inl y_u)).level = L := by
                        rw [hPostA, service_head_effect run.2 hea hha]; exact dispatch_initiate_sets_level ..
                      have hPostB : r.stateAt (j_b + 1) = u_b := by simp only [Path.stateAt, heb]
                      have hLevB : (r.stateAt (j_b + 1) (.inl y_u)).level = L := by
                        rw [hPostB, service_head_effect run.2 heb hhb]; exact dispatch_initiate_sets_level ..
                      have hM := hNoDropMono y_u (Nat.succ_le_of_lt hgt)
                      rw [Nat.succ_eq_add_one] at hM; omega
                  rcases Sym2.eq_iff.mp hEdge with ⟨hZ1, hT1⟩ | ⟨hZ2, hT2⟩
                  · subst hZ1
                    obtain ⟨j1, u1, tl1, hj1, he1, hh1⟩ := hCoreInst1
                    have hPzCore : p_z = core :=
                      hUniqueInst hLevCore1 (hjzLtK.trans_le hkLeN) hj1 hEvJz hHdJz he1 hh1
                    have hQCore : q = core := onePort hSrcQ hT1
                    exact hQNePz (hQCore.trans hPzCore.symm)
                  · subst hZ2
                    obtain ⟨j2, u2, tl2, hj2, he2, hh2⟩ := hCoreInst2
                    have hPzCore : p_z = W.reverse core :=
                      hUniqueInst hLevCore2 (hjzLtK.trans_le hkLeN) hj2 hEvJz hHdJz he2 hh2
                    have hQCore : q = W.reverse core :=
                      onePort (hSrcQ.trans (W.source_reverse core).symm) (hT2.trans (W.target_reverse core).symm)
                    exact hQNePz (hQCore.trans hPzCore.symm)
                have hCutAdj : ((CompletedJoinGraph W r n).deleteEdges {s(W.source core, W.target core)}).Adj z (W.target q) :=
                  ⟨hAdjQ, by simp [hNotCoreEdge]⟩
                have hCutY : ((CompletedJoinGraph W r n).deleteEdges {s(W.source core, W.target core)}).Reachable root (W.target q) :=
                  hCutReach.trans hCutAdj.reachable
                have hSentLtK : orig.debit.sentAt < k :=
                  (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService).trans hmk
                have hBestY : (r.stateAt orig.debit.sentAt (.inl (W.target q))).bestWeight = some v := by
                  have hSnap := sent_report_has_ready_minimum run orig.debit.sendEvent
                  rw [W.source_reverse, hQEq, hWEq] at hSnap
                  exact hSnap.1
                have hEvJy : r.events.get? orig.epoch.installation =
                    some (.internal (W.target q) (), orig.epoch.installedState) := by
                  simpa [hQEq] using orig.epoch.installationEvent
                have hHdJy : (r.stateAt orig.epoch.installation (.inl (W.target q))).inbox =
                    (W.reverse q, .initiate L f .searching) :: orig.epoch.installationLabels.map Prod.snd := by
                  have hEr := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
                  rw [orig.epoch.installationHead, List.map_cons] at hEr
                  rw [hQEq, hLevEp, hCoreEp, hModeEq] at hEr
                  exact hEr.symm
                have hNoIY : NoInstallation r (W.target q) (orig.epoch.installation + 1) orig.debit.sentAt := by
                  simpa [hQEq] using orig.epoch.stable
                obtain ⟨m', hm'Lt, y', q', xchg', hWgt', hCut', hTL', hTC'⟩ :=
                  ih orig.debit.sentAt hSentLtK (hSentLtK.le.trans hkLeN)
                    orig.epoch.beforeReport hEvJy hHdJy hNoIY hCutY hBestY
                exact ⟨m', hm'Lt.trans hSentLtK, y', q', xchg', hWgt', hCut', hTL', hTC'⟩
              · exact (hOldS0 hNewM).elim
            · exfalso; simp [defer] at hNewM; exact hOldS0 hNewM
            · exfalso; unfold followBest at hNewM
              cases hBh : s0.bestHop with
              | none => rw [hBh] at hNewM; exact hOldS0 hNewM
              | some _ => rw [hBh] at hNewM; dsimp only at hNewM; split at hNewM <;> (simp [emit, select] at hNewM; exact hOldS0 hNewM)
            · exfalso; exact hOldS0 hNewM
            · exfalso; exact hOldS0 hNewM

/-- Under global `WaveBoundaryCertificate`, any node holding an active
`testing = some p` slot must be in `.searching`. -/
theorem wave_boundary_testing_some_implies_searching [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q) :
    ∀ t y, (r.stateAt t (.inl y)).testing ≠ none → (r.stateAt t (.inl y)).phase = .searching := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  intro t
  induction t with
  | zero =>
    intro y hT
    exfalso; change (r.start (.inl y)).testing ≠ none at hT
    rw [run.1 (.inl y)] at hT; exact hT rfl
  | succ t' iht =>
    intro y hT
    cases hEvT : r.events.get? t' with
    | none => simp only [Path.stateAt, hEvT] at hT ⊢; exact iht y hT
    | some apT =>
      rcases apT with ⟨actT, uT⟩
      have hPT : r.stateAt (t' + 1) = uT := by simp only [Path.stateAt, hEvT]
      rw [hPT] at hT ⊢
      have hPartT := (run.2 t' actT uT hEvT).2 (.inl y)
      unfold Participates at hPartT; split at hPartT
      · rw [hPartT] at hT ⊢; exact iht y hT
      · cases actT with
        | send _ _ => rcases hPartT with ⟨_, _, _, _, hEq⟩; rw [hEq] at hT ⊢; exact iht y hT
        | receive _ _ | stop _ => rcases hPartT with ⟨_, hEq⟩; rw [hEq] at hT ⊢; exact iht y hT
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPartT with ⟨_, hEq⟩; rw [hEq] at hT ⊢
          unfold wakeInput wake at hT ⊢
          by_cases hStp : (r.stateAt t' (.inl y)).stopped = true
          · simp only [hStp] at hT ⊢; exact iht y hT
          · simp only [hStp] at hT ⊢
            by_cases hAsT : (r.stateAt t' (.inl y)).phase = .asleep
            · exfalso
              have hTN : (r.stateAt t' (.inl y)).testing = none := by
                by_contra hNe; have hS := iht y hNe; rw [hAsT] at hS; cases hS
              simp only [hAsT, ↓reduceIte] at hT
              cases hLst : least W.weight (W.incident y) with
              | none => rw [hLst] at hT; exact hT hTN
              | some _ => rw [hLst] at hT; simp [emit, select, hTN] at hT
            · simp only [hAsT, ↓reduceIte] at hT ⊢; exact iht y hT
        | internal y' x' =>
          cases x'
          rcases hPartT with ⟨hEqY', _, _, hNeIT, _, hEqHT⟩
          subst y'
          obtain ⟨⟨qT, pktT⟩, tlT, hInbT⟩ := List.exists_cons_of_ne_nil hNeIT
          rw [hEqHT] at hT ⊢; unfold handle at hT ⊢; rw [hInbT] at hT ⊢
          let sT : State Port := {r.stateAt t' (.inl y) with inbox := tlT}
          change (dispatch (W.incident y) W.weight sT qT pktT).testing ≠ none at hT
          change (dispatch (W.incident y) W.weight sT qT pktT).phase = .searching
          have hWkT : (wake (W.incident y) W.weight sT).testing ≠ none →
              (wake (W.incident y) W.weight sT).phase = .searching := by
            intro hWT
            unfold wake at hWT ⊢
            by_cases hAsT : sT.phase = .asleep
            · exfalso
              have hTN : sT.testing = none := by
                by_contra hNe; have hS := iht y hNe; rw [hAsT] at hS; cases hS
              simp only [hAsT, ↓reduceIte] at hWT
              cases hLst : least W.weight (W.incident y) with
              | none => rw [hLst] at hWT; exact hWT hTN
              | some _ => rw [hLst] at hWT; simp [emit, select, hTN] at hWT
            · simp only [hAsT, ↓reduceIte] at hWT ⊢; exact iht y hWT
          have hRelT : ∀ s : State Port, (s.testing ≠ none → s.phase = .searching) →
              (relayReport s).testing ≠ none → (relayReport s).phase = .searching := by
            intro s hs hRT; unfold relayReport at hRT ⊢; split_ifs at hRT ⊢ with h1
            · exfalso; exact hRT (by cases s.parent <;> simp [emit, h1.2])
            · exact hs hRT
          have hPrT : ∀ s : State Port, s.phase = .searching →
              (probe (W.incident y) W.weight s).testing ≠ none →
              (probe (W.incident y) W.weight s).phase = .searching := by
            intro s hs hPT; unfold probe at hPT ⊢
            cases hLst : least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident y)) with
            | none => rw [hLst] at hPT; exact hRelT {s with testing := none} (fun h => (h rfl).elim) hPT
            | some _ => exact hs
          have hFolT : ∀ s : State Port, (s.testing ≠ none → s.phase = .searching) →
              (followBest s).testing ≠ none → (followBest s).phase = .searching := by
            intro s hs hFT; unfold followBest at hFT ⊢
            cases hB : s.bestHop with
            | none => rw [hB] at hFT; exact hs hFT
            | some pB =>
              rw [hB] at hFT; dsimp only at hFT ⊢
              by_cases hBrB : s.status pB = .branch
              · simp only [hBrB, ↓reduceIte, emit] at hFT ⊢; exact hs hFT
              · simp only [hBrB, ↓reduceIte, emit, select] at hFT ⊢; exact hs hFT
          cases pktT with
          | initiate lI fI m0 =>
            unfold dispatch receiveInitiate at hT ⊢; dsimp only at hT ⊢
            cases m0 with
            | searching => exact hPrT _ rfl hT
            | settled =>
              exfalso; simp only [reduceCtorEq, ↓reduceIte] at hT
              exact hT ((hCert t').ext.quietWave y qT lI fI uT tlT hEvT hInbT).1
          | connect lT =>
            unfold dispatch receiveConnect at hT ⊢; dsimp only at hT ⊢
            by_cases hLtC : lT < (wake (W.incident y) W.weight sT).level
            · rw [ite_eq_left hLtC] at hT ⊢
              cases hC : (wake (W.incident y) W.weight sT).core with
              | none => rw [hC] at hT; exact hWkT hT
              | some _ =>
                rw [hC] at hT; dsimp only at hT ⊢
                by_cases hSC : (wake (W.incident y) W.weight sT).phase = .searching
                · rw [ite_eq_left hSC] at hT ⊢; exact hWkT hT
                · rw [ite_eq_right hSC] at hT ⊢; exact hWkT hT
            · rw [ite_eq_right hLtC] at hT ⊢
              by_cases hBasC : (wake (W.incident y) W.weight sT).status qT = .basic
              · rw [ite_eq_left hBasC] at hT ⊢; exact hWkT hT
              · rw [ite_eq_right hBasC] at hT ⊢; exact hWkT hT
          | test lT fT =>
            unfold dispatch receiveTest at hT ⊢; dsimp only at hT ⊢
            by_cases hLtT : lT > (wake (W.incident y) W.weight sT).level
            · rw [ite_eq_left hLtT] at hT ⊢; exact hWkT hT
            · rw [ite_eq_right hLtT] at hT ⊢
              by_cases hNeC : fT ≠ (wake (W.incident y) W.weight sT).core
              · rw [ite_eq_left hNeC] at hT ⊢; exact hWkT hT
              · rw [ite_eq_right hNeC] at hT ⊢
                by_cases hEqSlot : (wake (W.incident y) W.weight sT).testing = some qT
                · rw [ite_eq_left hEqSlot] at hT ⊢
                  apply hPrT
                  · unfold rejectBasic; split_ifs <;> exact hWkT (by rw [hEqSlot]; simp)
                  · exact hT
                · rw [ite_eq_right hEqSlot] at hT ⊢
                  have hRjT : (rejectBasic (wake (W.incident y) W.weight sT) qT).testing =
                      (wake (W.incident y) W.weight sT).testing := by unfold rejectBasic; split_ifs <;> rfl
                  have hRjP : (rejectBasic (wake (W.incident y) W.weight sT) qT).phase =
                      (wake (W.incident y) W.weight sT).phase := by unfold rejectBasic; split_ifs <;> rfl
                  simp only [emit] at hT ⊢; rw [hRjT] at hT; rw [hRjP]; exact hWkT hT
          | accept =>
            unfold dispatch at hT ⊢
            exact hRelT _ (fun h => by unfold updateBest at h; split_ifs at h <;> exact (h rfl).elim) hT
          | reject =>
            unfold dispatch at hT ⊢
            have hMemRej : (qT, Packet.reject) ∈ (r.stateAt t' (.inl y)).inbox := hInbT ▸ List.mem_cons_self ..
            have hSrcQT : W.source qT = y := by
              obtain ⟨d_r, _, _, _, hOccR, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hInbT
              obtain ⟨_, _, _, hTgtR⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccR ▸ List.mem_cons_self ..)
              rwa [W.target_reverse] at hTgtR
            have hSlotT : (r.stateAt t' (.inl y)).testing = some qT := by
              have hCnt := (hCert t').ext.boundary.counts qT; rw [hSrcQT] at hCnt
              have hPos : 0 < probeMessages W.toLinks (r.stateAt t') qT := by
                unfold probeMessages; apply Nat.add_pos_left; apply Nat.add_pos_right
                exact (buffered_count_positive W.toLinks run t' hMemRej testReply rfl).2
              split_ifs at hCnt with hEq
              · exact hEq
              · omega
            apply hPrT
            · unfold rejectBasic; split_ifs <;> exact iht y (by rw [hSlotT]; simp)
            · exact hT
          | report wT =>
            unfold dispatch receiveReport at hT ⊢; dsimp only at hT ⊢
            by_cases hNP : sT.parent ≠ some qT
            · rw [ite_eq_left hNP] at hT ⊢
              exact hRelT _ (fun h => by unfold updateBest at h ⊢; split_ifs at h ⊢ <;> exact iht y h) hT
            · rw [ite_eq_right hNP] at hT ⊢
              by_cases hST : sT.phase = .searching
              · rw [ite_eq_left hST] at hT ⊢; exact hST
              · rw [ite_eq_right hST] at hT ⊢
                by_cases hImpT : improves sT.bestWeight wT = true
                · rw [ite_eq_left hImpT] at hT ⊢; exact hFolT sT (iht y) hT
                · rw [ite_eq_right hImpT] at hT ⊢
                  by_cases hHaltT : wT = none ∧ sT.bestWeight = none
                  · rw [ite_eq_left hHaltT] at hT ⊢; exact (hST (iht y hT)).elim
                  · rw [ite_eq_right hHaltT] at hT ⊢; exact iht y hT
          | changeRoot =>
            unfold dispatch at hT ⊢; exact hFolT sT (iht y) hT

set_option maxHeartbeats 400000 in
/-- Case B: in a quiet minimum-level frontier `(n, i, e)` with `0 < L` and no
`.searching` node in `i`'s `CompletedJoinGraph W r n` component, the component
reaches a contradiction via its `LogicalParticipationCore` `(core, birth)`. -/
private theorem wave_boundary_quiet_no_all_settled_component
    [Fintype Node] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j x, (r.stateAt j (.inl x)).stopped = false)
    {n : Nat} {i : Node}
    (noSend : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m, t))
    (noRecv : ∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m, t))
    (allDef : ∀ x p m, (p, m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m)
    (aligned : ∀ x, (r.stateAt n (.inl x)).level = completedLevels W r n x)
    (noBranchExit : ¬ ∃ p, (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
      HasBranch (r.stateAt n) (W.source p) p)
    (hNoHaltAt : ∀ k ≤ n, ∀ x, (r.stateAt k (.inl x)).phase ≠ .halted)
    (hPosL : 0 < (r.stateAt n (.inl i)).level)
    (hNoSearch : ∀ x, (CompletedJoinGraph W r n).Reachable i x →
      (r.stateAt n (.inl x)).phase ≠ .searching) :
    False := by
  classical
  have run := fair.1
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hTrig := wave_boundary_trigger_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b} y, a ≤ b → (r.stateAt a (.inl y)).level ≤ (r.stateAt b (.inl y)).level := by
    intro a b y hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k y)
  have hForestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort n)
  have hCompForestN : (CompletedJoinGraph W r n).IsAcyclic :=
    hForestN.anti (completed_join_graph_le_branch W run n)
  obtain ⟨hWireEmpty, hOutEmpty⟩ := fair_physically_quiet_wire_and_outbox_empty fair
    noRecv noSend (fun j _ y => live j y)
  set L := (r.stateAt n (.inl i)).level
  have hPosCompL : 0 < completedLevels W r n i := by rw [← aligned i]; exact hPosL
  obtain ⟨core, birth, hCore⟩ := positive_rank_has_logical_participation_core hPosCompL
  set x1 := W.source core
  set x2 := W.target core
  have hCoreAdj : (CompletedJoinGraph W r n).Adj x1 x2 := hCore.origin.edge_after hCore.earlier
  have hReachX1 : (CompletedJoinGraph W r n).Reachable i x1 := hCore.attached
  have hReachX2 : (CompletedJoinGraph W r n).Reachable i x2 := hReachX1.trans hCoreAdj.reachable
  have hLevComp : ∀ y, (CompletedJoinGraph W r n).Reachable i y → (r.stateAt n (.inl y)).level = L := by
    intro y hRy; rw [aligned y, ← completedLevels_eq_of_reachable W hRy, ← aligned i]
  have hLevX1 : (r.stateAt n (.inl x1)).level = L := hLevComp x1 hReachX1
  have hLevX2 : (r.stateAt n (.inl x2)).level = L := hLevComp x2 hReachX2
  -- Step 1: Extract `Initiate L (W.weight core) .searching` staged by `x2` at `birth`,
  -- and via FIFO (`fifo_connect_before_initiate_leaves_before_install`), also staged by `x1` before `j1`!
  obtain ⟨tag, afterB, tailB, hEvB, hHdB, hDoneB⟩ := hCore.origin.completed
  obtain ⟨l_c, a_c, d_c, t_c, _, _, _, hacLtDc, hdcLtB, hSendAc, _, _, _, _, hHeadAc⟩ :=
    JoinCompletedAt.wire_origin run hCore.origin.completed
  have hTagEq : tag = l_c := by
    rw [hHdB] at hHeadAc
    exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAc).1).2
  obtain ⟨q_c, hqLtAc, act_c, u_c, evQc, absQc, winQc⟩ := sent_connect_has_staging_snapshot run hSendAc
  have hPostQc : r.stateAt (q_c + 1) = u_c := by simp only [Path.stateAt, evQc]
  have hQueQc : (core, Packet.connect l_c) ∈ (u_c (.inl x1)).outbox :=
    hPostQc ▸ (winQc (q_c + 1) (Nat.lt_succ_self q_c) hqLtAc).1
  have hCompRank1 : completedLevels W r birth x1 = l_c :=
    wave_boundary_connect_pending_no_rank_increase run distinct onePort
      (fun b _ => hCert b) (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort birth))
      birth le_rfl q_c core l_c act_c u_c (hqLtAc.trans (hacLtDc.trans hdcLtB))
      evQc absQc hQueQc hCore.origin.fresh
  have hSucc : L = completedLevels W r birth x1 + 1 := by
    have hS := hCore.origin.successor; rwa [← aligned i] at hS
  have hTagL1 : tag = L - 1 := by omega
  let uB := wake (W.incident x2) W.weight {r.stateAt birth (.inl x2) with inbox := tailB}
  have hWakeLevB : uB.level = (r.stateAt birth (.inl x2)).level :=
    wake_keeps_level_of_sleep_zero
      (s := {r.stateAt birth (.inl x2) with inbox := tailB})
      (fun asleep => coreless_level_invariant.stateAt run birth x2
        (sleeping_core_invariant.stateAt run birth x2 asleep))
  have hUBLe : uB.level ≤ L - 1 := by
    have hUp := (hCert birth).ext.boundary.upper x2
    have hEq := hCore.origin.equalBelow
    dsimp only [x1, x2] at hSucc hUp hWakeLevB
    omega
  have hUBGe : L - 1 ≤ uB.level := by
    have hLeB := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
      hSendAc (Nat.le_of_lt (hacLtDc.trans hdcLtB))
    dsimp only [x2] at hWakeLevB
    omega
  have hUBEq : uB.level = L - 1 := le_antisymm hUBLe hUBGe
  have hUBNb : uB.status (W.reverse core) ≠ .basic :=
    hDoneB.resolve_left (show ¬ tag < uB.level by omega)
  have hPostB : r.stateAt (birth + 1) = afterB := by simp only [Path.stateAt, hEvB]
  have hOutB : (W.reverse core, Packet.initiate L (W.weight core) .searching) ∈
      (r.stateAt (birth + 1) (.inl x2)).outbox := by
    rw [hPostB, service_head_effect run.2 hEvB hHdB]
    change (receiveConnect (W.incident x2) W.weight {r.stateAt birth (.inl x2) with inbox := tailB}
      (W.reverse core) tag).outbox |> ((W.reverse core, Packet.initiate L (W.weight core) .searching) ∈ ·)
    unfold receiveConnect; dsimp only
    have hNotLt : ¬ tag < uB.level := by omega
    rw [ite_eq_right hNotLt, ite_eq_right hUBNb]
    simp only [emit, List.mem_append, List.mem_singleton]
    right
    have hEqL : uB.level + 1 = L := by omega
    rw [hEqL, W.weight_reverse]
  obtain ⟨s_i2, d_i2, t_i2, u_i2, hbLeSi2, hsi2LtDi2, hdi2LtN, hSendI2, hRecvI2, hMatchI2⟩ :=
    quiet_outbox_sent_and_delivered fair noSend noRecv live (Nat.succ_le_of_lt hCore.earlier)
      (by rwa [W.source_reverse])
  have hNotDefI1 : ¬ DeferredAt (W.incident x1) W.weight (r.stateAt n (.inl x1))
      core (.initiate L (W.weight core) .searching) := by
    intro hD; simp [DeferredAt] at hD
  have hNotDefI1' : ¬ DeferredAt (W.incident (W.target (W.reverse core))) W.weight
      (r.stateAt n (.inl (W.target (W.reverse core)))) (W.reverse (W.reverse core))
      (.initiate L (W.weight core) .searching) := by
    rw [W.target_reverse, W.reverse_reverse]; exact hNotDefI1
  obtain ⟨j1, u1, ltl1, hdi2LtJ1, hj1LtN, hEvJ1, hOccJ1⟩ :=
    quiet_delivered_occurrence_serviced run hdi2LtN hRecvI2 allDef hNotDefI1'
  rw [W.target_reverse] at hEvJ1
  rw [W.target_reverse, W.reverse_reverse] at hOccJ1
  have hHdJ1 : (r.stateAt j1 (.inl x1)).inbox =
      (core, .initiate L (W.weight core) .searching) :: ltl1.map Prod.snd := by
    have hEr := inbox_occurrences_erase W.toLinks run x1 j1
    rw [hOccJ1, List.map_cons] at hEr; exact hEr.symm
  have hNoI1 : NoInstallation r x1 (j1 + 1) n := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x1 qz lz fz mz tlz uz hez hhz
    have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = L := by
      rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x1)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x1 hz1
    have hM2 := hNoDropMono x1 (Nat.succ_le_of_lt hz2)
    rw [Nat.succ_eq_add_one] at hM2; omega
  have hEmptyB : (r.stateAt birth (.inl x2)).outbox = [] := by
    have hP := (run.2 birth _ _ hEvB).2 (.inl x2)
    unfold Participates at hP; split at hP
    · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, x2]
    · exact hP.2.2.2.2.1
  -- Now get `x2`'s `Connect (L - 1)` sent at `a_c2 < s_i2`, so by FIFO + `fifo_connect_before_initiate_leaves_before_install`,
  -- `x1` services `(core, .connect (L - 1))` BEFORE `j1` and stages `(core, .initiate L (W.weight core) .searching)` to `x2`!
  have hSendC2 : ∃ a_c2 t_c2, a_c2 < s_i2 ∧
      r.events.get? a_c2 = some (.send (W.reverse core) (.connect (L - 1)), t_c2) := by
    cases hSt : (r.stateAt birth (.inl x2)).status (W.reverse core) with
    | rejected =>
      exfalso
      have hAdj := rejected_port_endpoints_completed_connected run distinct
        (fun b _ e l f m t ev => (hCert b).ext.boundary.completedInitiate e l f m t ev)
        (by rwa [W.source_reverse] : (r.stateAt birth (.inl (W.source (W.reverse core)))).status (W.reverse core) = .rejected)
      rw [W.source_reverse, W.target_reverse] at hAdj
      have hCycle := completed_join_graph_mono W (r := r) (Nat.le_of_lt hCore.earlier)
      have hCutLeB : CompletedJoinGraph W r birth ≤ (CompletedJoinGraph W r n).deleteEdges {s(x1, x2)} := by
        intro u v huv
        refine ⟨hCycle huv, ?_⟩
        intro hEq
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hEq.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hCore.origin.fresh huv
        · exact hCore.origin.fresh huv.symm
      have hCutB : ((CompletedJoinGraph W r n).deleteEdges {s(x1, x2)}).Reachable x1 x2 := by
        obtain ⟨p⟩ := hAdj.symm
        exact ⟨p.mapLe hCutLeB⟩
      exact (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hCompForestN) hCoreAdj)) hCutB
    | basic =>
      -- `x2` must be `.asleep` at `birth` so `wake` selects `W.reverse core` and stages `Connect 0` before `Initiate L`.
      have hSleepB : (r.stateAt birth (.inl x2)).phase = .asleep := by
        by_contra hAw
        have hEqU : uB = {r.stateAt birth (.inl x2) with inbox := tailB} := by
          unfold uB wake; simp [hAw]
        rw [hEqU] at hUBNb
        exact hUBNb hSt
      have hL1Zero : L - 1 = 0 := by
        have hZero := coreless_level_invariant.stateAt run birth x2
          (sleeping_core_invariant.stateAt run birth x2 hSleepB)
        omega
      have hOutExact : (r.stateAt (birth + 1) (.inl x2)).outbox =
          [(W.reverse core, Packet.connect 0),
           (W.reverse core, Packet.initiate L (W.weight core) .searching)] := by
        rw [hPostB, service_head_effect run.2 hEvB hHdB]
        change (receiveConnect (W.incident x2) W.weight {r.stateAt birth (.inl x2) with inbox := tailB}
          (W.reverse core) tag).outbox = _
        unfold receiveConnect; dsimp only
        have hNotLt : ¬ tag < uB.level := by omega
        rw [ite_eq_right hNotLt, ite_eq_right hUBNb]
        have hLeast : least W.weight (W.incident x2) = some (W.reverse core) := by
          unfold uB wake at hUBNb
          simp only [hSleepB, ↓reduceIte] at hUBNb
          cases hLst : least W.weight (W.incident x2) with
          | none => rw [hLst] at hUBNb; exact (hUBNb hSt).elim
          | some p0 =>
            rw [hLst] at hUBNb
            by_cases hEqP : p0 = W.reverse core
            · exact hEqP ▸ rfl
            · simp [emit, select, Ne.symm hEqP, hSt] at hUBNb
        have hWakeOut : uB.outbox = [(W.reverse core, Packet.connect 0)] := by
          unfold uB wake; simp only [hSleepB, ↓reduceIte, hLeast, emit, select, hEmptyB, List.nil_append]
        have hEqL : uB.level + 1 = L := by dsimp only [L] at hPosL; omega
        change (emit uB (W.reverse core) (Packet.initiate (uB.level + 1) (W.weight (W.reverse core)) .searching)).outbox = _
        rw [emit, hWakeOut, hEqL, W.weight_reverse]; rfl
      -- Trace `outbox` from `birth + 1` until `s_i2`: `Connect 0` is at the head before `Initiate L`, so it is sent at `a_c2 < s_i2`.
      have hDrain : ∀ k, birth + 1 ≤ k → k ≤ s_i2 →
          (r.stateAt k (.inl x2)).outbox =
            [(W.reverse core, Packet.connect 0),
             (W.reverse core, Packet.initiate L (W.weight core) .searching)] ∨
          (∃ a_c2 t_c2, a_c2 < k ∧ r.events.get? a_c2 = some (.send (W.reverse core) (.connect 0), t_c2)) := by
        intro k hk1 hk2
        induction k, hk1 using Nat.le_induction with
        | base => exact Or.inl hOutExact
        | succ m' hm' ih =>
          rcases ih (by omega) with hBoth | ⟨a0, t0, ha0, hEv0⟩
          · have hNeO : (r.stateAt m' (.inl x2)).outbox ≠ [] := by simp [hBoth]
            cases hEvM : r.events.get? m' with
            | none => left; simpa [Path.stateAt, hEvM] using hBoth
            | some ap =>
              rcases ap with ⟨actM, uM⟩
              have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
              have hPart := (run.2 m' actM uM hEvM).2 (.inl x2)
              unfold Participates at hPart; split at hPart
              · left; rw [hPM, hPart]; exact hBoth
              · cases actM with
                | send e' pkt' =>
                  rcases hPart with ⟨_, _, tlO, hHdO, _⟩
                  rw [hBoth] at hHdO
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj hHdO).1
                  exact Or.inr ⟨m', uM, Nat.lt_succ_self m', hEvM⟩
                | receive _ _ | stop _ => left; rcases hPart with ⟨_, hEq⟩; rw [hPM, hEq]; exact hBoth
                | respond _ x' => exact x'.elim
                | invoke _ x' =>
                  cases x'; left; rcases hPart with ⟨_, hEq⟩
                  have hAw : (r.stateAt m' (.inl x2)).phase ≠ .asleep := fun hAs =>
                    hNeO (sleeping_quiet_at run m' x2 hAs).1
                  rw [hPM, hEq]; unfold wakeInput wake
                  by_cases hStp : (r.stateAt m' (.inl x2)).stopped = true
                  · simp [hStp, hBoth]
                  · simp [hStp, hAw, hBoth]
                | internal _ _ => exact (hNeO hPart.2.2.2.2.1).elim
          · exact Or.inr ⟨a0, t0, ha0.trans (Nat.lt_succ_self m'), hEv0⟩
      rcases hDrain s_i2 hbLeSi2 le_rfl with hBoth | ⟨a0, t0, ha0, hEv0⟩
      · exfalso
        have hPartS := (run.2 s_i2 _ _ hSendI2).2 (.inl x2)
        unfold Participates at hPartS; split at hPartS
        · next hA => revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, W.source_reverse, x2]
        · rcases hPartS with ⟨_, _, _, hHdS, _⟩
          rw [hBoth] at hHdS; cases (Prod.mk.inj (List.cons.inj hHdS).1).2
      · exact ⟨a0, t0, ha0, hL1Zero.symm ▸ hEv0⟩
    | branch =>
      -- `x2` had `status (W.reverse core) = .branch` at `birth` with `origin.fresh`, so `x2` staged `Connect` before `birth`!
      obtain ⟨j_b2, hjb2Lt, a_b2, t_b2, pkt_b2, hEvB2, hCtrlB2, hQueB2⟩ :=
        branch_mark_has_control_staging run birth hSt
      have hPostB2 : r.stateAt (j_b2 + 1) = t_b2 := by simp only [Path.stateAt, hEvB2]
      have hQue2 : (W.reverse core, pkt_b2) ∈ (r.stateAt (j_b2 + 1) (.inl x2)).outbox := hPostB2 ▸ hQueB2
      have hSentBefore : ∀ k, j_b2 + 1 ≤ k → k ≤ birth →
          (W.reverse core, pkt_b2) ∉ (r.stateAt k (.inl x2)).outbox →
          ∃ a_s t_s, a_s < k ∧ r.events.get? a_s = some (.send (W.reverse core) pkt_b2, t_s) := by
        intro k hk1 hk2 hNotK
        induction k, hk1 using Nat.le_induction with
        | base => exact (hNotK hQue2).elim
        | succ m' hm' ih =>
          by_cases hInM : (W.reverse core, pkt_b2) ∈ (r.stateAt m' (.inl x2)).outbox
          · cases hEvM : r.events.get? m' with
            | none => exact (hNotK (by simpa [Path.stateAt, hEvM] using hInM)).elim
            | some ap =>
              rcases ap with ⟨actM, uM⟩
              have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
              have hPart := (run.2 m' actM uM hEvM).2 (.inl x2)
              unfold Participates at hPart; split at hPart
              · exact (hNotK (by rw [hPM, hPart]; exact hInM)).elim
              · cases actM with
                | send e' pkt' =>
                  rcases hPart with ⟨_, _, tlO, hHdO, hEqO⟩
                  rw [hHdO, List.mem_cons] at hInM
                  rcases hInM with hEq | hTl
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
                    exact ⟨m', uM, Nat.lt_succ_self m', hEvM⟩
                  · exact (hNotK (by rw [hPM, hEqO]; exact hTl)).elim
                | receive _ _ | stop _ =>
                  rcases hPart with ⟨_, hEq⟩; exact (hNotK (by rw [hPM, hEq]; exact hInM)).elim
                | respond _ x' => exact x'.elim
                | invoke _ x' =>
                  cases x'; rcases hPart with ⟨_, hEq⟩
                  have hAw : (r.stateAt m' (.inl x2)).phase ≠ .asleep := fun hAs =>
                    by rw [(sleeping_quiet_at run m' x2 hAs).1] at hInM; cases hInM
                  rw [hPM, hEq] at hNotK; unfold wakeInput wake at hNotK
                  by_cases hStp : (r.stateAt m' (.inl x2)).stopped = true
                  · simp [hStp] at hNotK; exact (hNotK hInM).elim
                  · simp [hStp, hAw] at hNotK; exact (hNotK hInM).elim
                | internal _ _ => rw [hPart.2.2.2.2.1] at hInM; cases hInM
          · obtain ⟨a0, t0, ha0, hEv0⟩ := ih (by omega) hInM
            exact ⟨a0, t0, ha0.trans (Nat.lt_succ_self m'), hEv0⟩
      obtain ⟨a_s, t_s, hasLtB, hEvS⟩ := hSentBefore birth hjb2Lt le_rfl (by rw [hEmptyB]; simp)
      cases pkt_b2 with
      | connect l2 =>
        obtain ⟨q_c2, hq2Lt, act_c2, u_c2, evQc2, absQc2, winQc2⟩ := sent_connect_has_staging_snapshot run hEvS
        have hPostQc2 : r.stateAt (q_c2 + 1) = u_c2 := by simp only [Path.stateAt, evQc2]
        have hQueQc2 : (W.reverse core, Packet.connect l2) ∈ (u_c2 (.inl (W.source (W.reverse core)))).outbox :=
          hPostQc2 ▸ (winQc2 (q_c2 + 1) (Nat.lt_succ_self q_c2) hq2Lt).1
        have hFreshRev : ¬ (CompletedJoinGraph W r birth).Adj (W.source (W.reverse core)) (W.target (W.reverse core)) := by
          rw [W.source_reverse, W.target_reverse]; exact fun h => hCore.origin.fresh h.symm
        have hCompRank2 : completedLevels W r birth (W.source (W.reverse core)) = l2 :=
          wave_boundary_connect_pending_no_rank_increase run distinct onePort
            (fun b _ => hCert b) (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort birth))
            birth le_rfl q_c2 (W.reverse core) l2 act_c2 u_c2 (hq2Lt.trans hasLtB)
            evQc2 absQc2 hQueQc2 hFreshRev
        rw [W.source_reverse] at hCompRank2
        have hEqL2 : l2 = L - 1 := by
          have hEq := hCore.origin.equalBelow; dsimp only [x1, x2] at hSucc; omega
        exact ⟨a_s, t_s, hasLtB.trans (Nat.lt_of_succ_le hbLeSi2), hEqL2 ▸ hEvS⟩
      | initiate l2 f2 m2 =>
        exfalso
        have hAdj := (hCert a_s).ext.boundary.completedInitiate (W.reverse core) l2 f2 m2 t_s hEvS
        rw [W.source_reverse, W.target_reverse] at hAdj
        exact hCore.origin.fresh (completed_join_graph_mono W hasLtB.le hAdj).symm
      | test _ _ | accept | reject | report _ | changeRoot => cases hCtrlB2
  obtain ⟨a_c2, t_c2, hac2LtSi2, hEvC2⟩ := hSendC2
  rcases sent_wire_ordinal_pending_or_delivered run hEvC2 (hac2LtSi2.trans (hsi2LtDi2.trans hdi2LtN)) with
    hW | ⟨d_c2, hac2LtDc2, hdc2LtN, u_dc2, hRecvC2, hMatchC2⟩
  · exfalso; have hE := hWireEmpty (W.reverse core); simp [wirePackets, hE] at hW
  have hdc2LtDi2 : d_c2 < d_i2 := wire_occurrence_receive_lt_of_send_lt hac2LtSi2 hEvC2 hMatchC2 hMatchI2
  have hBrX1Di2 : HasBranch (r.stateAt d_i2) x1 core :=
    branch_persists run.2 (by omega) (hCore.origin.completed.sender_branch run)
  have hNotAtJ1 := fifo_connect_before_initiate_leaves_before_install run rfl hdc2LtDi2 hdi2LtJ1
    hRecvC2 hRecvI2 hBrX1Di2 hOccJ1
  -- Since `(d_c2, core, .connect (L - 1))` entered `inboxOccurrences` at `d_c2 + 1 ≤ j1` and left by `j1`,
  -- `x1` serviced it at some `birth_rev ∈ (d_c2, j1)` where `level(birth_rev, x1) ≤ L - 1` (by strict install at `j1`)!
  have hServC2 : ∃ b_rev u_rev tl_rev, d_c2 < b_rev ∧ b_rev < j1 ∧
      r.events.get? b_rev = some (.internal x1 (), u_rev) ∧
      (r.stateAt b_rev (.inl x1)).inbox = (core, .connect (L - 1)) :: tl_rev ∧
      (u_rev (.inl x1)).inbox = tl_rev := by
    have hInD1 : (d_c2, core, Packet.connect (L - 1)) ∈ inboxOccurrences W.toLinks r x1 (d_c2 + 1) := by
      simp only [inboxOccurrences, hRecvC2, W.target_reverse, x1, ↓reduceIte, W.reverse_reverse]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hWalk : ∀ k, d_c2 + 1 ≤ k → k ≤ j1 →
        (d_c2, core, Packet.connect (L - 1)) ∉ inboxOccurrences W.toLinks r x1 k →
        ∃ b_rev u_rev tl_rev, d_c2 < b_rev ∧ b_rev < k ∧
          r.events.get? b_rev = some (.internal x1 (), u_rev) ∧
          (r.stateAt b_rev (.inl x1)).inbox = (core, .connect (L - 1)) :: tl_rev ∧
          (u_rev (.inl x1)).inbox = tl_rev := by
      intro k hk1 hk2 hNotK
      induction k, hk1 using Nat.le_induction with
      | base => exact (hNotK hInD1).elim
      | succ m' hm' ih =>
        by_cases hInM : (d_c2, core, Packet.connect (L - 1)) ∈ inboxOccurrences W.toLinks r x1 m'
        · cases hEvM : r.events.get? m' with
          | none => simp only [inboxOccurrences, hEvM] at hNotK; exact (hNotK hInM).elim
          | some ap =>
            rcases ap with ⟨actM, uM⟩
            cases actM with
            | receive e_r pkt_r =>
              by_cases hT : W.target e_r = x1
              · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hNotK
                exact (hNotK (List.mem_append_left _ hInM)).elim
              · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hNotK; exact (hNotK hInM).elim
            | send _ _ | invoke _ _ | stop _ | respond _ _ =>
              simp only [inboxOccurrences, hEvM] at hNotK; exact (hNotK hInM).elim
            | internal y x' =>
              cases x'
              by_cases hY : y = x1
              · subst y
                simp only [inboxOccurrences, hEvM, ↓reduceIte] at hNotK
                cases hCur : inboxOccurrences W.toLinks r x1 m' with
                | nil => rw [hCur] at hInM; cases hInM
                | cons hd tl =>
                  rw [hCur] at hInM hNotK
                  rcases List.mem_cons.mp hInM with hHd | hTl
                  · subst hHd
                    split_ifs at hNotK with hLen
                    · exfalso; exact hNotK (List.mem_append_right _ (List.mem_singleton.mpr rfl))
                    · have hInbM : (r.stateAt m' (.inl x1)).inbox = (core, .connect (L - 1)) :: tl.map Prod.snd := by
                        rw [← inbox_occurrences_erase W.toLinks run x1 m', hCur]; rfl
                      have hPop : (uM (.inl x1)).inbox = tl.map Prod.snd := by
                        have hSh := dispatch_inbox_shape (W.incident x1) W.weight
                          {r.stateAt m' (.inl x1) with inbox := tl.map Prod.snd} core (.connect (L - 1))
                        rw [← service_head_effect run.2 hEvM hInbM] at hSh
                        rcases hSh with h1 | h2
                        · exact h1
                        · exfalso; apply hLen; rw [h2]; simp
                      exact ⟨m', uM, tl.map Prod.snd, by omega, Nat.lt_succ_self m', hEvM, hInbM, hPop⟩
                  · exfalso; split_ifs at hNotK
                    · exact hNotK (List.mem_append_left _ hTl)
                    · exact hNotK hTl
              · simp only [inboxOccurrences, hEvM, hY, ↓reduceIte] at hNotK; exact (hNotK hInM).elim
        · obtain ⟨b0, u0, tl0, h1, h2, h3, h4, h5⟩ := ih (by omega) hInM
          exact ⟨b0, u0, tl0, h1, h2.trans (Nat.lt_succ_self m'), h3, h4, h5⟩
    exact hWalk j1 (by omega) le_rfl hNotAtJ1
  obtain ⟨b_rev, u_rev, tl_rev, hdc2LtBrev, hbrevLtJ1, hEvBrev, hHdBrev, hPopBrev⟩ := hServC2
  have hLevBrevLe : (r.stateAt b_rev (.inl x1)).level ≤ L - 1 := by
    have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
      j1 x1 core L (W.weight core) .searching _ u1 hEvJ1 hHdJ1
    have hPost1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hLev1 : (r.stateAt (j1 + 1) (.inl x1)).level = L := by
      rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
    have hM := hNoDropMono x1 hbrevLtJ1.le
    omega
  have hLevBrevGe : L - 1 ≤ (r.stateAt b_rev (.inl x1)).level := by
    have hLe := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
      hEvC2 (Nat.le_of_lt (hac2LtDc2.trans hdc2LtBrev))
    rwa [W.target_reverse] at hLe
  have hOutBrev : (core, Packet.initiate L (W.weight core) .searching) ∈
      (r.stateAt (b_rev + 1) (.inl x1)).outbox := by
    have hPostR : r.stateAt (b_rev + 1) = u_rev := by simp only [Path.stateAt, hEvBrev]
    rw [hPostR, service_head_effect run.2 hEvBrev hHdBrev]
    let sR := wake (W.incident x1) W.weight {r.stateAt b_rev (.inl x1) with inbox := tl_rev}
    have hWakeLevR : sR.level = (r.stateAt b_rev (.inl x1)).level :=
      wake_keeps_level_of_sleep_zero
        (s := {r.stateAt b_rev (.inl x1) with inbox := tl_rev})
        (fun asleep => coreless_level_invariant.stateAt run b_rev x1
          (sleeping_core_invariant.stateAt run b_rev x1 asleep))
    have hNotLtR : ¬ L - 1 < sR.level := by omega
    have hNbR : sR.status core ≠ .basic := by
      intro hBas
      have hEff := service_head_effect run.2 hEvBrev hHdBrev
      rw [hEff] at hPopBrev
      change (receiveConnect (W.incident x1) W.weight {r.stateAt b_rev (.inl x1) with inbox := tl_rev}
        core (L - 1)).inbox = tl_rev at hPopBrev
      unfold receiveConnect at hPopBrev; dsimp only at hPopBrev
      rw [ite_eq_right hNotLtR, ite_eq_left hBas] at hPopBrev
      have hWakeInb : sR.inbox = tl_rev := by
        unfold sR wake; split_ifs
        · cases least W.weight (W.incident x1) <;> simp [emit, select]
        · rfl
      simp [defer] at hPopBrev
    change (core, Packet.initiate L (W.weight core) .searching) ∈
      (receiveConnect (W.incident x1) W.weight {r.stateAt b_rev (.inl x1) with inbox := tl_rev} core (L - 1)).outbox
    unfold receiveConnect; dsimp only
    rw [ite_eq_right hNotLtR, ite_eq_right hNbR]
    simp only [emit, List.mem_append, List.mem_singleton]
    right
    have hEqL : sR.level + 1 = L := by dsimp only [L] at hPosL; omega
    rw [hEqL]
  obtain ⟨s_i1, d_i1, t_i1, u_i1, hbrLeSi1, hsi1LtDi1, hdi1LtN, hSendI1, hRecvI1, _⟩ :=
    quiet_outbox_sent_and_delivered fair noSend noRecv live (by omega : b_rev + 1 ≤ n) hOutBrev
  have hNotDefI2 : ¬ DeferredAt (W.incident x2) W.weight (r.stateAt n (.inl x2))
      (W.reverse core) (.initiate L (W.weight core) .searching) := by
    intro hD; simp [DeferredAt] at hD
  obtain ⟨j2, u2, tl2, hdi1LtJ2, hj2LtN, hEvJ2, hHdJ2, _⟩ :=
    quiet_delivered_nondeferred_serviced run hdi1LtN hRecvI1 allDef hNotDefI2
  have hNoI2 : NoInstallation r x2 (j2 + 1) n := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x2 qz lz fz mz tlz uz hez hhz
    have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
    have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = L := by
      rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x2)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x2 hz1
    have hM2 := hNoDropMono x2 (Nat.succ_le_of_lt hz2)
    rw [Nat.succ_eq_add_one] at hM2; omega
  -- Step 2: Both `x1` and `x2` are non-searching at `n`, so both send Reports on `core`/`W.reverse core`
  -- and service each other's Report at `h2, h1 < n`!
  obtain ⟨s1, w1, ts1, hj1LtS1, hs1LtN, hSendR1, hBestS1⟩ :=
    searching_epoch_settled_has_report_send run hj1LtN rfl hEvJ1 hHdJ1 hNoI1 (hOutEmpty x1) (hNoSearch x1 hReachX1)
  obtain ⟨s2, w2, ts2, hj2LtS2, hs2LtN, hSendR2, hBestS2⟩ :=
    searching_epoch_settled_has_report_send run hj2LtN (W.source_reverse core) hEvJ2 hHdJ2 hNoI2 (hOutEmpty x2) (hNoSearch x2 hReachX2)
  rcases sent_wire_ordinal_pending_or_delivered run hSendR1 hs1LtN with hW | ⟨d1, hs1LtD1, hd1LtN, ud1, hRecvR1, hMatchR1⟩
  · exfalso; have hE := hWireEmpty core; simp [wirePackets, hE] at hW
  rcases sent_wire_ordinal_pending_or_delivered run hSendR2 hs2LtN with hW | ⟨d2, hs2LtD2, hd2LtN, ud2, hRecvR2, hMatchR2⟩
  · exfalso; have hE := hWireEmpty (W.reverse core); simp [wirePackets, hE] at hW
  have hNotDefR1 : ¬ DeferredAt (W.incident x2) W.weight (r.stateAt n (.inl x2)) (W.reverse core) (.report w1) := by
    intro hD; exact hNoSearch x2 hReachX2 hD.2
  have hNotDefR2 : ¬ DeferredAt (W.incident x1) W.weight (r.stateAt n (.inl x1)) core (.report w2) := by
    intro hD; exact hNoSearch x1 hReachX1 hD.2
  have hPopStep : ∀ {y : Node} {d : Nat} {p : Port} {m : Packet},
      d < n → (d, p, m) ∈ inboxOccurrences W.toLinks r y (d + 1) →
      (d, p, m) ∉ inboxOccurrences W.toLinks r y n →
      ∃ h u ltl, d < h ∧ h < n ∧
        r.events.get? h = some (.internal y (), u) ∧
        inboxOccurrences W.toLinks r y h = (d, p, m) :: ltl ∧
        (u (.inl y)).inbox = ltl.map Prod.snd := by
    intro y d p m hdLt hInD1 hNotN
    have hWalk : ∀ k, d + 1 ≤ k → k ≤ n → (d, p, m) ∉ inboxOccurrences W.toLinks r y k →
        ∃ h u ltl, d < h ∧ h < k ∧
          r.events.get? h = some (.internal y (), u) ∧
          inboxOccurrences W.toLinks r y h = (d, p, m) :: ltl ∧
          (u (.inl y)).inbox = ltl.map Prod.snd := by
      intro k hk1 hk2 hNotK
      induction k, hk1 using Nat.le_induction with
      | base => exact (hNotK hInD1).elim
      | succ m' hm' ih =>
        by_cases hInM : (d, p, m) ∈ inboxOccurrences W.toLinks r y m'
        · cases hEvM : r.events.get? m' with
          | none => simp only [inboxOccurrences, hEvM] at hNotK; exact (hNotK hInM).elim
          | some ap =>
            rcases ap with ⟨actM, uM⟩
            cases actM with
            | receive e_r pkt_r =>
              by_cases hT : W.target e_r = y
              · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hNotK; exact (hNotK (List.mem_append_left _ hInM)).elim
              · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hNotK; exact (hNotK hInM).elim
            | send _ _ | invoke _ _ | stop _ | respond _ _ =>
              simp only [inboxOccurrences, hEvM] at hNotK; exact (hNotK hInM).elim
            | internal z x' =>
              cases x'
              by_cases hZ : z = y
              · subst z
                simp only [inboxOccurrences, hEvM, ↓reduceIte] at hNotK
                cases hCur : inboxOccurrences W.toLinks r y m' with
                | nil => rw [hCur] at hInM; cases hInM
                | cons hd tl =>
                  rw [hCur] at hInM hNotK
                  rcases List.mem_cons.mp hInM with hHd | hTl
                  · subst hHd
                    split_ifs at hNotK with hLen
                    · exfalso; exact hNotK (List.mem_append_right _ (List.mem_singleton.mpr rfl))
                    · have hInbM : (r.stateAt m' (.inl y)).inbox = (p, m) :: tl.map Prod.snd := by
                        rw [← inbox_occurrences_erase W.toLinks run y m', hCur]; rfl
                      have hPop : (uM (.inl y)).inbox = tl.map Prod.snd := by
                        have hSh := dispatch_inbox_shape (W.incident y) W.weight
                          {r.stateAt m' (.inl y) with inbox := tl.map Prod.snd} p m
                        rw [← service_head_effect run.2 hEvM hInbM] at hSh
                        rcases hSh with h1' | h2'
                        · exact h1'
                        · exfalso; apply hLen; rw [h2']; simp
                      exact ⟨m', uM, tl, by omega, Nat.lt_succ_self m', hEvM, hCur, hPop⟩
                  · exfalso; split_ifs at hNotK
                    · exact hNotK (List.mem_append_left _ hTl)
                    · exact hNotK hTl
              · simp only [inboxOccurrences, hEvM, hZ, ↓reduceIte] at hNotK; exact (hNotK hInM).elim
        · obtain ⟨h0, u0, tl0, h1', h2', h3', h4', h5'⟩ := ih (by omega) hInM
          exact ⟨h0, u0, tl0, h1', h2'.trans (Nat.lt_succ_self m'), h3', h4', h5'⟩
    exact hWalk n (Nat.succ_le_of_lt hdLt) le_rfl hNotN
  have hInD1' : (d1, W.reverse core, Packet.report w1) ∈ inboxOccurrences W.toLinks r x2 (d1 + 1) := by
    simp only [inboxOccurrences, hRecvR1, x2, ↓reduceIte]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hNotN1' : (d1, W.reverse core, Packet.report w1) ∉ inboxOccurrences W.toLinks r x2 n := by
    intro hIn
    have hEr := inbox_occurrences_erase W.toLinks run x2 n
    exact hNotDefR1 (allDef x2 (W.reverse core) (.report w1) (hEr ▸ List.mem_map.mpr ⟨_, hIn, rfl⟩))
  have hInD2' : (d2, core, Packet.report w2) ∈ inboxOccurrences W.toLinks r x1 (d2 + 1) := by
    simp only [inboxOccurrences, hRecvR2, W.target_reverse, x1, ↓reduceIte, W.reverse_reverse]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hNotN2' : (d2, core, Packet.report w2) ∉ inboxOccurrences W.toLinks r x1 n := by
    intro hIn
    have hEr := inbox_occurrences_erase W.toLinks run x1 n
    exact hNotDefR2 (allDef x1 core (.report w2) (hEr ▸ List.mem_map.mpr ⟨_, hIn, rfl⟩))
  obtain ⟨h2, uh2, ltlh2, hd1LtH2, hh2LtN, hEvH2, hOccH2, hPopH2⟩ := hPopStep hd1LtN hInD1' hNotN1'
  obtain ⟨h1, uh1, ltlh1, hd2LtH1, hh1LtN, hEvH1, hOccH1, hPopH1⟩ := hPopStep hd2LtN hInD2' hNotN2'
  have hHdH2 : (r.stateAt h2 (.inl x2)).inbox = (W.reverse core, .report w1) :: ltlh2.map Prod.snd := by
    have hEr := inbox_occurrences_erase W.toLinks run x2 h2; rw [hOccH2, List.map_cons] at hEr; exact hEr.symm
  have hHdH1 : (r.stateAt h1 (.inl x1)).inbox = (core, .report w2) :: ltlh1.map Prod.snd := by
    have hEr := inbox_occurrences_erase W.toLinks run x1 h1; rw [hOccH1, List.map_cons] at hEr; exact hEr.symm
  -- Helper: `j1 < h1` and `j2 < h2`!
  have hWireSendEq : ∀ {p : Port} {a1 a2 d : Nat} {m1 m2 : Packet} {t1 t2 : Config Node Port},
      r.events.get? a1 = some (.send p m1, t1) →
      r.events.get? a2 = some (.send p m2, t2) →
      WireOccurrenceMatch r p a1 d → WireOccurrenceMatch r p a2 d → a1 = a2 := by
    intro p a1 a2 d m1 m2 t1 t2 hs1 hs2 hm1 hm2
    rcases lt_trichotomy a1 a2 with hlt | rfl | hgt
    · exact absurd (wire_occurrence_receive_lt_of_send_lt hlt hs1 hm1 hm2) (lt_irrefl d)
    · rfl
    · exact absurd (wire_occurrence_receive_lt_of_send_lt hgt hs2 hm2 hm1) (lt_irrefl d)
  have hj1LtH1 : j1 < h1 := by
    by_contra hLe
    have hNe : h1 ≠ j1 := by
      intro hE; subst hE; rw [hHdJ1] at hHdH1; cases (Prod.mk.inj (List.cons.inj hHdH1).1).2
    have hh1LtJ1 : h1 < j1 := lt_of_le_of_ne (Nat.le_of_not_gt hLe) hNe
    have hNotPar : (r.stateAt h1 (.inl x1)).parent ≠ some core := by
      intro hPar
      obtain ⟨j0, hj0Lt, u0, l0, f0, m0, tl0, hEv0, hHd0⟩ := parent_port_has_earlier_initiate run h1 hPar
      obtain ⟨d0, _, _, _, hOcc0, hRecv0⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHd0
      obtain ⟨a0, _, t0, hSend0, _⟩ := receive_has_wire_occurrence run hRecv0
      have hAdj0 : (CompletedJoinGraph W r a0).Adj x2 x1 := by
        have h1' := (hCert a0).ext.boundary.completedInitiate (W.reverse core) l0 f0 m0 t0 hSend0
        rwa [W.source_reverse, W.target_reverse] at h1'
      have hbLtA0 : birth < a0 := by
        by_contra hLe'
        exact hCore.origin.fresh (completed_join_graph_mono W (Nat.le_of_not_gt hLe') hAdj0).symm
      obtain ⟨j_s0, hjs0Lt, u_s0, hEvS0, hWinS0, hCasesS0⟩ := sent_initiate_handler_cases_with_branch run hSend0
      rw [W.source_reverse] at hEvS0 hWinS0 hCasesS0
      have hbLeJs0 : birth ≤ j_s0 := by
        by_contra hLt
        have hMemB := hWinS0 birth (by omega) hbLtA0.le
        rw [hEmptyB] at hMemB; cases hMemB
      have hL0Ge : L ≤ l0 := by
        rcases hCasesS0 with ⟨_, _, ⟨q_in0, tl_in0, _, hHdIn0⟩⟩ | ⟨k_t0, tl_s0, hHdS0, _, ⟨hLt0, hEqL0⟩ | ⟨_, hSucc0, _, _⟩⟩
        · have hStS0 := wave_boundary_strict_install_global run minimum distinct onePort
            j_s0 x2 q_in0 l0 f0 m0 tl_in0 u_s0 hEvS0 hHdIn0
          have hPostS0 : r.stateAt (j_s0 + 1) = u_s0 := by simp only [Path.stateAt, hEvS0]
          have hLevS0 : (r.stateAt (j_s0 + 1) (.inl x2)).level = l0 := by
            rw [hPostS0, service_head_effect run.2 hEvS0 hHdIn0]; exact dispatch_initiate_sets_level ..
          have hM := hNoDropMono x2 hbLeJs0; dsimp only [L] at hPosL; omega
        · have hJoin0 : JoinCompletedAt W.toLinks r core j_s0 := ⟨k_t0, u_s0, tl_s0, hEvS0, hHdS0, Or.inl hLt0⟩
          obtain ⟨l_t0, a_t0, _, _, _, _, _, _, _, hSendT0, _, _, _, _, hHdT0⟩ := JoinCompletedAt.wire_origin run hJoin0
          have hEqKt : k_t0 = l_t0 := by
            rw [hHdS0] at hHdT0; exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHdT0).1).2
          have hEqAt : a_t0 = a_c := connect_send_index_unique run hSendT0 hSendAc
          subst hEqAt; rw [hSendAc] at hSendT0
          have hEqL : l_t0 = l_c := (Packet.connect.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendT0)).1).2).symm
          have hWakeL0 : (wake (W.incident x2) W.weight {r.stateAt j_s0 (.inl x2) with inbox := tl_s0}).level =
              (r.stateAt j_s0 (.inl x2)).level :=
            wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run j_s0 x2
              (sleeping_core_invariant.stateAt run j_s0 x2 asleep))
          have hM := hNoDropMono x2 hjs0Lt.le
          dsimp only [x2] at hWakeL0 hM; rw [hWakeL0] at hLt0
          dsimp only [L] at hPosL; omega
        · have hLcLe := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
            hSendAc (by omega : a_c ≤ a0)
          dsimp only [L] at hPosL; omega
      have hPost0 : r.stateAt (j0 + 1) = u0 := by simp only [Path.stateAt, hEv0]
      have hLev0 : (r.stateAt (j0 + 1) (.inl x1)).level = l0 := by
        rw [hPost0, service_head_effect run.2 hEv0 hHd0]; exact dispatch_initiate_sets_level ..
      have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
        j1 x1 core L (W.weight core) .searching _ u1 hEvJ1 hHdJ1
      have hPost1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
      have hLev1 : (r.stateAt (j1 + 1) (.inl x1)).level = L := by
        rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
      have hM := hNoDropMono x1 (by omega : j0 + 1 ≤ j1); omega
    have hDeb1 : ChildReportDebit r x1 h1 := ⟨core, w2, uh1, ltlh1.map Prod.snd, hEvH1, hHdH1, hNotPar⟩
    obtain ⟨orig⟩ := (hCert h1).ext.boundary.origins x1 hDeb1
    have hEqD : orig.debit.deliveredAt = d2 := by
      have h1' := orig.debit.head; rw [hOccH1] at h1'
      exact (Prod.mk.inj (List.cons.inj h1').1).1.symm
    have hPortEq : orig.debit.port = core := by
      have h1' := orig.debit.head; rw [hOccH1] at h1'
      exact (Prod.mk.inj (Prod.mk.inj (List.cons.inj h1').1).2).1.symm
    have hEqS2 : orig.debit.sentAt = s2 := by
      have hEvO := orig.debit.sendEvent; rw [hPortEq] at hEvO
      have hMO : WireOccurrenceMatch r (W.reverse core) orig.debit.sentAt d2 := by
        rw [← hPortEq, ← hEqD]; exact orig.debit.matchOrdinal
      exact hWireSendEq hEvO hSendR2 hMO hMatchR2
    obtain ⟨q_s, l_s, f_s, t_s, hEvS, hSrcS, hLevS⟩ := orig.counted
    have hSendEq := orig.epoch.sendEvent; rw [hEvS] at hSendEq
    have hPktEq := Packet.initiate.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendEq)).1).2
    have hLsLt : orig.epoch.level < L := by
      have hReqLtJ1 : orig.epoch.requestSend < j1 :=
        (orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
          (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))).trans hh1LtJ1
      have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
        j1 x1 core L (W.weight core) .searching _ u1 hEvJ1 hHdJ1
      have hPost1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
      have hLev1 : (r.stateAt (j1 + 1) (.inl x1)).level = L := by
        rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
      have hM := hNoDropMono x1 hReqLtJ1.le
      rw [← hPktEq.1, hLevS]; omega
    -- Yet `orig.epoch.installation < orig.debit.sentAt = s2` installs `orig.epoch.level < L` at `x2`,
    -- with `orig.epoch.stable` until `s2`, while `j2 < s2` installs `L` at `x2`!
    have hLevS2 : (r.stateAt s2 (.inl x2)).level = L := by
      have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj2LtS2)
        (fun z hz1 hz2 => hNoI2 z hz1 (hz2.trans hs2LtN))
      have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
      have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = L := by
        rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
      exact hMeta.2.1.trans hL2
    have hLevS2' : (r.stateAt s2 (.inl x2)).level = orig.epoch.level := by
      have hStb := orig.epoch.stable; rw [hPortEq, hEqS2] at hStb
      have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt (hEqS2 ▸ orig.epoch.beforeReport)) hStb
      have hEvI := orig.epoch.installationEvent; rw [hPortEq] at hEvI
      have hHdI : (r.stateAt orig.epoch.installation (.inl x2)).inbox =
          (W.reverse core, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
            orig.epoch.installationLabels.map Prod.snd := by
        have hEr := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
        rw [orig.epoch.installationHead, List.map_cons, hPortEq] at hEr; exact hEr.symm
      have hPI : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvI]
      have hLI : (r.stateAt (orig.epoch.installation + 1) (.inl x2)).level = orig.epoch.level := by
        rw [hPI, service_head_effect run.2 hEvI hHdI]; exact dispatch_initiate_sets_level ..
      exact hMeta.2.1.trans hLI
    omega
  have hj2LtH2 : j2 < h2 := by
    -- Notice `h2 > d1 > s1 > j1 > d_i2 > s_i2 > birth` and `j2` could be checked symmetrically, OR:
    by_contra hLe
    have hNe : h2 ≠ j2 := by
      intro hE; subst hE; rw [hHdJ2] at hHdH2; cases (Prod.mk.inj (List.cons.inj hHdH2).1).2
    have hh2LtJ2 : h2 < j2 := lt_of_le_of_ne (Nat.le_of_not_gt hLe) hNe
    have hNotPar : (r.stateAt h2 (.inl x2)).parent ≠ some (W.reverse core) := by
      intro hPar
      obtain ⟨j0, hj0Lt, u0, l0, f0, m0, tl0, hEv0, hHd0⟩ := parent_port_has_earlier_initiate run h2 hPar
      obtain ⟨d0, _, _, _, hOcc0, hRecv0⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHd0
      obtain ⟨a0, _, t0, hSend0, _⟩ := receive_has_wire_occurrence run hRecv0
      rw [W.reverse_reverse] at hSend0
      have hAdj0 : (CompletedJoinGraph W r a0).Adj x1 x2 :=
        (hCert a0).ext.boundary.completedInitiate core l0 f0 m0 t0 hSend0
      have hbLtA0 : birth < a0 := by
        by_contra hLe'
        exact hCore.origin.fresh (completed_join_graph_mono W (Nat.le_of_not_gt hLe') hAdj0)
      obtain ⟨j_s0, hjs0Lt, u_s0, hEvS0, hWinS0, hCasesS0⟩ := sent_initiate_handler_cases_with_branch run hSend0
      have hL0Ge : L ≤ l0 := by
        rcases hCasesS0 with ⟨_, _, ⟨q_in0, tl_in0, _, hHdIn0⟩⟩ | ⟨k_t0, tl_s0, hHdS0, _, ⟨hLt0, hEqL0⟩ | ⟨_, hSucc0, _, _⟩⟩
        · have hStS0 := wave_boundary_strict_install_global run minimum distinct onePort
            j_s0 x1 q_in0 l0 f0 m0 tl_in0 u_s0 hEvS0 hHdIn0
          have hPostS0 : r.stateAt (j_s0 + 1) = u_s0 := by simp only [Path.stateAt, hEvS0]
          have hLevS0 : (r.stateAt (j_s0 + 1) (.inl x1)).level = l0 := by
            rw [hPostS0, service_head_effect run.2 hEvS0 hHdIn0]; exact dispatch_initiate_sets_level ..
          have hBrJs0 : HasBranch (r.stateAt j_s0) x1 core := by
            have hEff := service_head_effect run.2 hEvS0 hHdIn0
            have hMem1 := hWinS0 (j_s0 + 1) (Nat.lt_succ_self j_s0) hjs0Lt
            have hP : r.stateAt (j_s0 + 1) = u_s0 := by simp only [Path.stateAt, hEvS0]
            rw [hP, hEff] at hMem1
            have hEmptyS0 : (r.stateAt j_s0 (.inl x1)).outbox = [] := by
              have hPart := (run.2 j_s0 _ _ hEvS0).2 (.inl x1)
              unfold Participates at hPart; split at hPart
              · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, x1]
              · exact hPart.2.2.2.2.1
            cases m0 with
            | searching =>
              simp only [dispatch, receiveInitiate, ↓reduceIte] at hMem1
              have hIn := probe_outbox_no_initiate' (W.incident (W.source core)) W.weight _ hMem1
              dsimp only [x1] at hEmptyS0
              rw [hEmptyS0] at hIn
              simp only [List.nil_append, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hIn
              rcases hIn with ⟨e0, ⟨_, _, hBr0⟩, hEq0⟩
              have hE : e0 = core := (Prod.mk.inj hEq0).1
              subst hE; simpa [HasBranch, x1] using hBr0
            | settled =>
              dsimp only [x1] at hEmptyS0
              simp only [dispatch, receiveInitiate, reduceCtorEq, ↓reduceIte, hEmptyS0, List.nil_append,
                List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hMem1
              rcases hMem1 with ⟨e0, ⟨_, _, hBr0⟩, hEq0⟩
              have hE : e0 = core := (Prod.mk.inj hEq0).1
              subst hE; simpa [HasBranch, x1] using hBr0
          have hQcLtJs0 : q_c < j_s0 := by
            by_contra hLe'
            have hBrQc : HasBranch (r.stateAt q_c) x1 core := branch_persists run.2 (Nat.le_of_not_gt hLe') hBrJs0
            rcases actual_connect_generation run evQc absQc hQueQc with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
            · have hB := (sleeping_quiet_at run q_c x1 hW.1).2.2 core; rw [hBrQc] at hB; cases hB
            · cases hC with
              | wakingConnect hW | wakingTest hW =>
                have hB := (sleeping_quiet_at run q_c x1 hW.1).2.2 core; rw [hBrQc] at hB; cases hB
              | parentReport hR | changeRoot hR => exact hR.2.1 hBrQc
          have hLevQc : (r.stateAt q_c (.inl x1)).level = l_c := by
            rcases actual_connect_generation run evQc absQc hQueQc with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
            · have hZ := coreless_level_invariant.stateAt run q_c x1 (sleeping_core_invariant.stateAt run q_c x1 hW.1)
              have hL0 := hW.2.2; omega
            · cases hC with
              | wakingConnect hW | wakingTest hW =>
                have hZ := coreless_level_invariant.stateAt run q_c x1 (sleeping_core_invariant.stateAt run q_c x1 hW.1)
                have hL0 := hW.2.2; omega
              | parentReport hR | changeRoot hR => exact hR.2.2.symm
          have hM := hNoDropMono x1 hQcLtJs0.le; dsimp only [L] at hPosL; omega
        · have hJoin0 : JoinCompletedAt W.toLinks r (W.reverse core) j_s0 := by
            refine ⟨k_t0, u_s0, tl_s0, ?_, ?_, ?_⟩
            · rwa [W.target_reverse]
            · rwa [W.target_reverse, W.reverse_reverse]
            · rw [W.target_reverse, W.reverse_reverse]; exact Or.inl hLt0
          obtain ⟨l_t0, a_t0, _, _, _, _, _, _, _, hSendT0, _, _, _, _, hHdT0⟩ := JoinCompletedAt.wire_origin run hJoin0
          rw [W.target_reverse, W.reverse_reverse] at hHdT0
          have hEqKt : k_t0 = l_t0 := by
            rw [hHdS0] at hHdT0; exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHdT0).1).2
          have hEqAt : a_t0 = a_c2 := connect_send_index_unique run hSendT0 hEvC2
          subst hEqAt; rw [hEvC2] at hSendT0
          have hEqL : l_t0 = L - 1 := (Packet.connect.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendT0)).1).2).symm
          have hWakeL0 : (wake (W.incident x1) W.weight {r.stateAt j_s0 (.inl x1) with inbox := tl_s0}).level =
              (r.stateAt j_s0 (.inl x1)).level :=
            wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run j_s0 x1
              (sleeping_core_invariant.stateAt run j_s0 x1 asleep))
          have hM := hNoDropMono x1 hjs0Lt.le
          dsimp only [x1] at hWakeL0 hM; rw [hWakeL0] at hLt0
          dsimp only [L] at hPosL; omega
        · obtain ⟨d_t0, _, _, hdLtJs0, _, hRecvT0⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHdS0
          obtain ⟨a_t0, haLtDt0, _, hSendT0, _⟩ := receive_has_wire_occurrence run hRecvT0
          have hEqAt : a_t0 = a_c2 := connect_send_index_unique run hSendT0 hEvC2
          have hGe := wave_boundary_sent_connect_level_le_target run minimum distinct onePort hEvC2 (by omega : a_c2 ≤ a0)
          rw [W.target_reverse] at hGe
          dsimp only [L] at hPosL; omega
      have hPost0 : r.stateAt (j0 + 1) = u0 := by simp only [Path.stateAt, hEv0]
      have hLev0 : (r.stateAt (j0 + 1) (.inl x2)).level = l0 := by
        rw [hPost0, service_head_effect run.2 hEv0 hHd0]; exact dispatch_initiate_sets_level ..
      have hSt2 := wave_boundary_strict_install_global run minimum distinct onePort
        j2 x2 (W.reverse core) L (W.weight core) .searching _ u2 hEvJ2 hHdJ2
      have hPost2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
      have hLev2 : (r.stateAt (j2 + 1) (.inl x2)).level = L := by
        rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
      have hM := hNoDropMono x2 (by omega : j0 + 1 ≤ j2); omega
    have hDeb2 : ChildReportDebit r x2 h2 := ⟨W.reverse core, w1, uh2, ltlh2.map Prod.snd, hEvH2, hHdH2, hNotPar⟩
    obtain ⟨orig⟩ := (hCert h2).ext.boundary.origins x2 hDeb2
    have hEqD : orig.debit.deliveredAt = d1 := by
      have h1' := orig.debit.head; rw [hOccH2] at h1'
      exact (Prod.mk.inj (List.cons.inj h1').1).1.symm
    have hPortEq : orig.debit.port = W.reverse core := by
      have h1' := orig.debit.head; rw [hOccH2] at h1'
      exact (Prod.mk.inj (Prod.mk.inj (List.cons.inj h1').1).2).1.symm
    have hEqS1 : orig.debit.sentAt = s1 := by
      have hEvO := orig.debit.sendEvent; rw [hPortEq, W.reverse_reverse] at hEvO
      have hMO : WireOccurrenceMatch r core orig.debit.sentAt d1 := by
        rw [← W.reverse_reverse core, ← hPortEq, ← hEqD]; exact orig.debit.matchOrdinal
      exact hWireSendEq hEvO hSendR1 hMO hMatchR1
    obtain ⟨q_s, l_s, f_s, t_s, hEvS, hSrcS, hLevS⟩ := orig.counted
    have hSendEq := orig.epoch.sendEvent; rw [hEvS] at hSendEq
    have hPktEq := Packet.initiate.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendEq)).1).2
    have hLsLt : orig.epoch.level < L := by
      have hReqLtJ2 : orig.epoch.requestSend < j2 :=
        (orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
          (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))).trans hh2LtJ2
      have hSt2 := wave_boundary_strict_install_global run minimum distinct onePort
        j2 x2 (W.reverse core) L (W.weight core) .searching _ u2 hEvJ2 hHdJ2
      have hPost2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
      have hLev2 : (r.stateAt (j2 + 1) (.inl x2)).level = L := by
        rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
      have hM := hNoDropMono x2 hReqLtJ2.le
      rw [← hPktEq.1, hLevS]; omega
    have hLevS1 : (r.stateAt s1 (.inl x1)).level = L := by
      have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj1LtS1)
        (fun z hz1 hz2 => hNoI1 z hz1 (hz2.trans hs1LtN))
      have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
      have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = L := by
        rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
      exact hMeta.2.1.trans hL1
    have hLevS1' : (r.stateAt s1 (.inl x1)).level = orig.epoch.level := by
      have hStb := orig.epoch.stable; rw [hPortEq, W.target_reverse, hEqS1] at hStb
      have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt (hEqS1 ▸ orig.epoch.beforeReport)) hStb
      have hEvI := orig.epoch.installationEvent; rw [hPortEq, W.target_reverse] at hEvI
      have hHdI : (r.stateAt orig.epoch.installation (.inl x1)).inbox =
          (core, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
            orig.epoch.installationLabels.map Prod.snd := by
        have hEr := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
        rw [orig.epoch.installationHead, List.map_cons, hPortEq, W.target_reverse, W.reverse_reverse] at hEr
        exact hEr.symm
      have hPI : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvI]
      have hLI : (r.stateAt (orig.epoch.installation + 1) (.inl x1)).level = orig.epoch.level := by
        rw [hPI, service_head_effect run.2 hEvI hHdI]; exact dispatch_initiate_sets_level ..
      exact hMeta.2.1.trans hLI
    omega
  -- Now both `h1 ∈ (j1, n)` and `h2 ∈ (j2, n)` have `parent = some core` / `some (W.reverse core)` and `phase ≠ .searching`!
  have hParH1 : (r.stateAt h1 (.inl x1)).parent = some core := by
    have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj1LtH1)
      (fun z hz1 hz2 => hNoI1 z hz1 (hz2.trans hh1LtN))
    have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hStart : (r.stateAt (j1 + 1) (.inl x1)).parent = some core := by
      rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j1 (.inl x1)).status e == Status.basic) (W.incident x1)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    exact hMeta.2.2.trans hStart
  have hParH2 : (r.stateAt h2 (.inl x2)).parent = some (W.reverse core) := by
    have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj2LtH2)
      (fun z hz1 hz2 => hNoI2 z hz1 (hz2.trans hh2LtN))
    have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
    have hStart : (r.stateAt (j2 + 1) (.inl x2)).parent = some (W.reverse core) := by
      rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j2 (.inl x2)).status e == Status.basic) (W.incident x2)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    exact hMeta.2.2.trans hStart
  have hNSH1 : (r.stateAt h1 (.inl x1)).phase ≠ .searching := by
    intro hS
    have hEff := service_head_effect run.2 hEvH1 hHdH1
    rw [hEff] at hPopH1
    simp only [dispatch, receiveReport, hParH1, ne_eq, not_true_eq_false, ↓reduceIte, hS, defer] at hPopH1
    have hLen := congrArg List.length hPopH1; simp at hLen
  have hNSH2 : (r.stateAt h2 (.inl x2)).phase ≠ .searching := by
    intro hS
    have hEff := service_head_effect run.2 hEvH2 hHdH2
    rw [hEff] at hPopH2
    simp only [dispatch, receiveReport, hParH2, ne_eq, not_true_eq_false, ↓reduceIte, hS, defer] at hPopH2
    have hLen := congrArg List.length hPopH2; simp at hLen
  -- Step 3: Reusable `followBest` chain contradiction!
  have hFollowContradiction : ∀ k z j_z p_z u_z tl_z,
      k < n → (CompletedJoinGraph W r n).Reachable i z →
      j_z < k → r.events.get? j_z = some (.internal z (), u_z) →
      (r.stateAt j_z (.inl z)).inbox = (p_z, .initiate L (W.weight core) .searching) :: tl_z →
      NoInstallation r z (j_z + 1) n →
      (r.stateAt k (.inl z)).bestWeight ≠ none →
      (∀ (q_f : Port), (r.stateAt k (.inl z)).bestHop = some q_f →
        ((r.stateAt k (.inl z)).status q_f = .branch →
          (q_f, Packet.changeRoot) ∈ (r.stateAt (k + 1) (.inl z)).outbox) ∧
        ((r.stateAt k (.inl z)).status q_f ≠ .branch →
          (q_f, Packet.connect L) ∈ (r.stateAt (k + 1) (.inl z)).outbox ∧
          HasBranch (r.stateAt (k + 1)) z q_f)) →
      False := by
    have hRec : ∀ d k z j_z p_z u_z tl_z,
        n - k ≤ d → k < n → (CompletedJoinGraph W r n).Reachable i z →
        j_z < k → r.events.get? j_z = some (.internal z (), u_z) →
        (r.stateAt j_z (.inl z)).inbox = (p_z, .initiate L (W.weight core) .searching) :: tl_z →
        NoInstallation r z (j_z + 1) n →
        (r.stateAt k (.inl z)).bestWeight ≠ none →
        (∀ (q_f : Port), (r.stateAt k (.inl z)).bestHop = some q_f →
          ((r.stateAt k (.inl z)).status q_f = .branch →
            (q_f, Packet.changeRoot) ∈ (r.stateAt (k + 1) (.inl z)).outbox) ∧
          ((r.stateAt k (.inl z)).status q_f ≠ .branch →
            (q_f, Packet.connect L) ∈ (r.stateAt (k + 1) (.inl z)).outbox ∧
            HasBranch (r.stateAt (k + 1)) z q_f)) →
        False := by
      intro d
      induction d with
      | zero => intro k _ _ _ _ _ hd hk; omega
      | succ d ih =>
        intro k z j_z p_z u_z tl_z hd hk hReachZ hjzLtK hEvJz hHdJz hNoIZ hBwNe hAct
        have hHopNe : (r.stateAt k (.inl z)).bestHop ≠ none :=
          (bestWeight_some_has_bestHop_invariant W.toLinks).stateAt run k z hBwNe
        cases hHop : (r.stateAt k (.inl z)).bestHop with
        | none => exact hHopNe hHop
        | some q_f =>
          by_cases hBrQf : (r.stateAt k (.inl z)).status q_f = .branch
          · have hOutCR := (hAct q_f hHop).1 hBrQf
            have hSrcQf : W.source q_f = z :=
              outbox_packet_at_source run hOutCR
            obtain ⟨s_cr, d_cr, t_cr, u_cr, hkLeScr, hscrLtDcr, hdcrLtN, hSendCR, hRecvCR, _⟩ :=
              quiet_outbox_sent_and_delivered fair noSend noRecv live (Nat.succ_le_of_lt hk) (hSrcQf ▸ hOutCR)
            have hNotDefCR : ¬ DeferredAt (W.incident (W.target q_f)) W.weight
                (r.stateAt n (.inl (W.target q_f))) (W.reverse q_f) .changeRoot := by
              intro hD; simp [DeferredAt] at hD
            obtain ⟨k', u', tl', hdcrLtK', hk'LtN, hEvK', hHdK', _⟩ :=
              quiet_delivered_nondeferred_serviced run hdcrLtN hRecvCR allDef hNotDefCR
            -- `W.target q_f` is in `C` because `q_f` is `.branch` at `k` → `.branch` at `n` → `noBranchExit`!
            have hReachNext : (CompletedJoinGraph W r n).Reachable i (W.target q_f) := by
              by_contra hNotR
              have hBrN : HasBranch (r.stateAt n) (W.source q_f) q_f :=
                hSrcQf.symm ▸ branch_persists run.2 hk.le hBrQf
              exact noBranchExit ⟨q_f, hSrcQf.symm ▸ hReachZ, hNotR, hBrN⟩
            -- By `wave_boundary_changeRoot_window_requires_report_or_earlier_double_trigger` + `hTrig`,
            -- `s_cr` originates from a non-parent `.report (some v)` at `a_bh < j_y < s_cr` on `z`!
            obtain ⟨j_y, hjyLtScr, u_y, p_y, m_y, tl_y, hEvJy, hHdJy, _, _, hTrigJy, hWinJy, hArmCR⟩ :=
              wave_boundary_changeRoot_window_requires_report_or_earlier_double_trigger run onePort
                (Nat.lt_succ_self s_cr) (fun b _ => hCert b) hSendCR
            rw [hSrcQf] at hEvJy hHdJy hTrigJy hWinJy hArmCR
            rcases hArmCR with ⟨c_m, hcmLt, u_c, p_c, m_c, tl_c, hEvC, hHdC, hNoIC, hTrigC⟩ |
              ⟨a_bh, habhLt, u_a, v_a, tl_a, hEvA, hHdA, hNotParA, hNoIA, _⟩
            · exact (hTrig j_y).1 z c_m u_c p_c m_c tl_c u_y p_y m_y tl_y hcmLt hNoIC hEvC hHdC hTrigC hEvJy hHdJy hTrigJy
            · have hDebA : ChildReportDebit r z a_bh := ⟨q_f, some v_a, u_a, tl_a, hEvA, hHdA, hNotParA⟩
              obtain ⟨orig⟩ := (hCert a_bh).ext.boundary.origins z hDebA
              have hQEq : orig.debit.port = q_f := by
                have hEr := inbox_occurrences_erase W.toLinks run z a_bh
                rw [orig.debit.head, List.map_cons] at hEr; rw [hHdA] at hEr
                exact (Prod.mk.inj (List.cons.inj hEr).1).1
              have hWEq : orig.debit.value = some v_a := by
                have hEr := inbox_occurrences_erase W.toLinks run z a_bh
                rw [orig.debit.head, List.map_cons] at hEr; rw [hHdA] at hEr
                exact Packet.report.inj (Prod.mk.inj (List.cons.inj hEr).1).2
              -- Since `j_y` is in `z`'s level-`L` epoch (`j_z < k ≤ s_cr`, wait: `j_y ≥ k`? Actually `j_y` could be `k` or later,
              -- and `NoInstallation r z (j_z + 1) n` + `NoInstallation r z a_bh j_y` ensures `j_z < a_bh`?
              -- Let's check: `j_y ≥ k` because `outbox(k, z)`? No, `k` was an `.internal z ()` so `outbox(k, z) = []`?
              -- Even simpler: `j_z < j_y`? What if `j_y ≤ j_z`? If `j_y ≤ j_z`, `s_cr > k > j_z`, so `(q_f, .changeRoot) ∈ outbox(j_z, z)`,
              -- contradicting `outbox(j_z, z) = []` (since `j_z` is `.internal z ()`)! So `j_z < j_y`, and `hNoIA` gives `j_z < a_bh`!
              have hEmptyJz : (r.stateAt j_z (.inl z)).outbox = [] := by
                have hP := (run.2 j_z _ _ hEvJz).2 (.inl z)
                unfold Participates at hP; split at hP
                · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
                · exact hP.2.2.2.2.1
              have hjzLtAbh : j_z < a_bh := by
                by_contra hLe
                have hNe : a_bh ≠ j_z := by
                  intro hE; subst hE; rw [hHdJz] at hHdA; cases (Prod.mk.inj (List.cons.inj hHdA).1).2
                have habhLtJz : a_bh < j_z := lt_of_le_of_ne (Nat.le_of_not_gt hLe) hNe
                have hjzLtJy : j_z < j_y := by
                  by_contra hLe'
                  rcases eq_or_lt_of_le (Nat.le_of_not_gt hLe') with hE | hLt
                  · subst hE; rw [hHdJz] at hHdJy
                    rcases hTrigJy with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> cases (Prod.mk.inj (List.cons.inj hHdJy).1).2
                  · have hMem := hWinJy j_z hLt (by omega)
                    rw [hEmptyJz] at hMem; cases hMem
                exact hNoIA j_z habhLtJz.le hjzLtJy u_z p_z L (W.weight core) .searching tl_z hEvJz hHdJz
              have hReqGt : j_z < orig.epoch.requestSend :=
                wave_boundary_no_stale_child_report_debit run minimum distinct onePort
                  hjzLtAbh ⟨p_z, u_z, L, W.weight core, .searching, tl_z, hEvJz, hHdJz⟩ orig
              have hReqLtAbh : orig.epoch.requestSend < a_bh :=
                orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
                  (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))
              have hPostJz : r.stateAt (j_z + 1) = u_z := by simp only [Path.stateAt, hEvJz]
              have hLevJz1 : (r.stateAt (j_z + 1) (.inl z)).level = L := by
                rw [hPostJz, service_head_effect run.2 hEvJz hHdJz]; exact dispatch_initiate_sets_level ..
              have hCoreJz1 : (r.stateAt (j_z + 1) (.inl z)).core = some (W.weight core) := by
                rw [hPostJz, service_head_effect run.2 hEvJz hHdJz]
                simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
                cases least W.weight (List.filter (fun e => (r.stateAt j_z (.inl z)).status e == Status.basic) (W.incident z)) with
                | none => split_ifs <;> rfl
                | some _ => rfl
              have hMetaReq := metadata_preserved_without_installation run (Nat.succ_le_of_lt hReqGt)
                (fun t ht1 ht2 => hNoIZ t ht1 (ht2.trans (hReqLtAbh.trans (habhLt.trans (hjyLtScr.trans (hscrLtDcr.trans hdcrLtN))))))
              obtain ⟨q_s, l_s, f_s, t_s, hEvS, hSrcS, hLevS⟩ := orig.counted
              have hSendEq := orig.epoch.sendEvent; rw [hEvS] at hSendEq
              have hPktEq := Packet.initiate.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendEq)).1).2
              have hModeEp : orig.epoch.mode = .searching := hPktEq.2.2.symm
              have hLevEp : orig.epoch.level = L := by
                rw [← hPktEq.1, hLevS, hMetaReq.2.1, hLevJz1]
              have hCoreEp : orig.epoch.core = W.weight core := by
                have hTag := sent_initiate_advertises_current_tag_or_successor run hEvS
                dsimp only at hTag
                rw [hSrcS, hMetaReq.2.1, hLevJz1, hMetaReq.1, hCoreJz1] at hTag
                rcases hTag with ⟨hC, _⟩ | ⟨hSucc', _, _⟩
                · rw [← hPktEq.2.1]; exact Option.some.inj hC.symm
                · rw [hLevS, hMetaReq.2.1, hLevJz1] at hSucc'; omega
              have hEvJy' : r.events.get? orig.epoch.installation =
                  some (.internal (W.target q_f) (), orig.epoch.installedState) := by
                simpa [hQEq] using orig.epoch.installationEvent
              have hHdJy' : (r.stateAt orig.epoch.installation (.inl (W.target q_f))).inbox =
                  (W.reverse q_f, .initiate L (W.weight core) .searching) :: orig.epoch.installationLabels.map Prod.snd := by
                have hEr := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
                rw [orig.epoch.installationHead, List.map_cons, hQEq, hLevEp, hCoreEp, hModeEp] at hEr
                exact hEr.symm
              have hNoINext : NoInstallation r (W.target q_f) (orig.epoch.installation + 1) n := by
                intro t ht1 ht2 ut qt lt ft mt tlt het hht
                have hSt := wave_boundary_strict_install_global run minimum distinct onePort
                  t (W.target q_f) qt lt ft mt tlt ut het hht
                have hP' : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvJy']
                have hL' : (r.stateAt (orig.epoch.installation + 1) (.inl (W.target q_f))).level = L := by
                  rw [hP', service_head_effect run.2 hEvJy' hHdJy']; exact dispatch_initiate_sets_level ..
                have hPT : r.stateAt (t + 1) = ut := by simp only [Path.stateAt, het]
                have hLT : (r.stateAt (t + 1) (.inl (W.target q_f))).level = lt := by
                  rw [hPT, service_head_effect run.2 het hht]; exact dispatch_initiate_sets_level ..
                have hM1 := hNoDropMono (W.target q_f) ht1
                have hM2 := hNoDropMono (W.target q_f) (Nat.succ_le_of_lt ht2)
                have hLN := hLevComp (W.target q_f) hReachNext
                rw [Nat.succ_eq_add_one] at hM2; omega
              have hSentLtK' : orig.debit.sentAt < k' :=
                (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService).trans
                  (habhLt.trans (hjyLtScr.trans (hscrLtDcr.trans hdcrLtK')))
              have hBestSent : (r.stateAt orig.debit.sentAt (.inl (W.target q_f))).bestWeight = some v_a := by
                have hSnap := sent_report_has_ready_minimum run orig.debit.sendEvent
                rw [W.source_reverse, hQEq, hWEq] at hSnap; exact hSnap.1
              have hBwK' : (r.stateAt k' (.inl (W.target q_f))).bestWeight ≠ none := by
                have hInstLtSent := orig.epoch.beforeReport
                have hPers := local_minimum_persists_without_installation run.2 hSentLtK'.le
                  (fun t ht1 ht2 => hNoINext t (by omega) (ht2.trans hk'LtN))
                rw [hBestSent] at hPers
                intro hNone; rw [hNone] at hPers; cases hPers
              have hActK' : ∀ (q_n : Port), (r.stateAt k' (.inl (W.target q_f))).bestHop = some q_n →
                  ((r.stateAt k' (.inl (W.target q_f))).status q_n = .branch →
                    (q_n, Packet.changeRoot) ∈ (r.stateAt (k' + 1) (.inl (W.target q_f))).outbox) ∧
                  ((r.stateAt k' (.inl (W.target q_f))).status q_n ≠ .branch →
                    (q_n, Packet.connect L) ∈ (r.stateAt (k' + 1) (.inl (W.target q_f))).outbox ∧
                    HasBranch (r.stateAt (k' + 1)) (W.target q_f) q_n) := by
                intro q_n hHopN
                have hPostK' : r.stateAt (k' + 1) = u' := by simp only [Path.stateAt, hEvK']
                have hEffK' := service_head_effect run.2 hEvK' hHdK'
                have hLevK' : (r.stateAt k' (.inl (W.target q_f))).level = L := by
                  have hMeta := metadata_preserved_without_installation run
                    (Nat.succ_le_of_lt (orig.epoch.beforeReport.trans hSentLtK'))
                    (fun t ht1 ht2 => hNoINext t ht1 (ht2.trans hk'LtN))
                  have hP' : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvJy']
                  have hL' : (r.stateAt (orig.epoch.installation + 1) (.inl (W.target q_f))).level = L := by
                    rw [hP', service_head_effect run.2 hEvJy' hHdJy']; exact dispatch_initiate_sets_level ..
                  exact hMeta.2.1.trans hL'
                constructor
                · intro hBrN
                  rw [hPostK', hEffK']
                  simp [dispatch, followBest, hHopN, hBrN, emit]
                · intro hNbN
                  constructor
                  · rw [hPostK', hEffK']; simp [dispatch, followBest, hHopN, hNbN, emit, select, hLevK']
                  · rw [HasBranch, hPostK', hEffK']; simp [dispatch, followBest, hHopN, hNbN, emit, select]
              exact ih k' (W.target q_f) orig.epoch.installation (W.reverse q_f) orig.epoch.installedState
                (orig.epoch.installationLabels.map Prod.snd)
                (by omega) hk'LtN hReachNext (orig.epoch.beforeReport.trans hSentLtK')
                hEvJy' hHdJy' hNoINext hBwK' hActK'
          · -- Base case: `status q_f ≠ .branch`, so `followBest` emits `(q_f, .connect L)` and marks `q_f` as `.branch`!
            obtain ⟨hOutConn, hBrNext⟩ := (hAct q_f hHop).2 hBrQf
            have hSrcQf : W.source q_f = z :=
              outbox_packet_at_source run hOutConn
            have hReachTgt : (CompletedJoinGraph W r n).Reachable i (W.target q_f) := by
              by_contra hNotR
              have hBrN : HasBranch (r.stateAt n) (W.source q_f) q_f :=
                hSrcQf.symm ▸ branch_persists run.2 (Nat.succ_le_of_lt hk) hBrNext
              exact noBranchExit ⟨q_f, hSrcQf.symm ▸ hReachZ, hNotR, hBrN⟩
            -- Since `z` and `W.target q_f` are in `C` and `BranchGraph W (r.stateAt n)` is acyclic with `HasBranch n z q_f`,
            -- `CompletedJoinGraph W r n` MUST contain edge `(z, W.target q_f)`!
            have hCompAdj : (CompletedJoinGraph W r n).Adj z (W.target q_f) := by
              have hBrAdj : (BranchGraph W (r.stateAt n)).Adj z (W.target q_f) :=
                Or.inl ⟨q_f, hSrcQf, rfl, branch_persists run.2 (Nat.succ_le_of_lt hk) hBrNext⟩
              have hCompReach : (CompletedJoinGraph W r n).Reachable z (W.target q_f) :=
                hReachZ.symm.trans hReachTgt
              by_contra hNotAdj
              obtain ⟨p⟩ := hCompReach
              have hLe := completed_join_graph_le_branch W run n
              have hCutLe : CompletedJoinGraph W r n ≤ (BranchGraph W (r.stateAt n)).deleteEdges {s(z, W.target q_f)} := by
                intro u v huv
                refine ⟨hLe huv, ?_⟩
                intro hEq
                rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hEq.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hNotAdj huv
                · exact hNotAdj huv.symm
              have hCutBr : ((BranchGraph W (r.stateAt n)).deleteEdges {s(z, W.target q_f)}).Reachable z (W.target q_f) :=
                ⟨p.mapLe hCutLe⟩
              exact (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hForestN) hBrAdj)) hCutBr
            obtain ⟨a_z, d_z, t_z, u_z', hkLeAz, hazLtDz, hdzLtN, hSendZ, hRecvZ, _⟩ :=
              quiet_outbox_sent_and_delivered fair noSend noRecv live (Nat.succ_le_of_lt hk) (hSrcQf ▸ hOutConn)
            have hBrTgtN : HasBranch (r.stateAt n) (W.target q_f) (W.reverse q_f) := by
              rcases hCompAdj with ⟨q0, hS0, hT0, ⟨c, hcLt, hJoin0⟩⟩ | ⟨q0, hS0, hT0, ⟨c, hcLt, hJoin0⟩⟩
              · have hEqQ : q0 = q_f := onePort (hS0.trans hSrcQf.symm) hT0
                rw [← hEqQ]
                exact branch_persists run.2 (Nat.succ_le_of_lt hcLt)
                  (wave_boundary_join_completed_receiver_branch run minimum distinct onePort hJoin0)
              · have hEqQ : q0 = W.reverse q_f :=
                  onePort (hS0.trans (W.source_reverse q_f).symm)
                    (hT0.trans (hSrcQf.symm.trans (W.target_reverse q_f).symm))
                rw [← hEqQ, ← hS0]; exact branch_persists run.2 hcLt.le (hJoin0.sender_branch run)
            have hNotDefZ : ¬ DeferredAt (W.incident (W.target q_f)) W.weight
                (r.stateAt n (.inl (W.target q_f))) (W.reverse q_f) (.connect L) := by
              intro hD
              have hWkBr : (wake (W.incident (W.target q_f)) W.weight (r.stateAt n (.inl (W.target q_f)))).status (W.reverse q_f) = .branch := by
                unfold wake
                by_cases hAs : (r.stateAt n (.inl (W.target q_f))).phase = .asleep
                · exfalso; have hB := (sleeping_quiet_at run n (W.target q_f) hAs).2.2 (W.reverse q_f)
                  unfold HasBranch at hBrTgtN; rw [hBrTgtN] at hB; cases hB
                · unfold HasBranch at hBrTgtN; simp [hAs, hBrTgtN]
              unfold DeferredAt CompletedConnect at hD; exact hD (Or.inr (by simp [hWkBr]))
            obtain ⟨c_z, uc_z, tlc_z, hdzLtCz, hczLtN, hEvCz, hHdCz, hPopCz⟩ :=
              quiet_delivered_nondeferred_serviced run hdzLtN hRecvZ allDef hNotDefZ
            -- At `c_z < n`, `W.target q_f` services `(W.reverse q_f, .connect L)` and does NOT defer it!
            -- Since `level(c_z, W.target q_f) ≤ level(n, W.target q_f) = L` and `L ≤ level(c_z, W.target q_f)`
            -- (by `wave_boundary_sent_connect_level_le_target`), `level(c_z, W.target q_f) = L`!
            -- So `receiveConnect` emits `(W.reverse q_f, .initiate (L + 1) ...)`!
            -- Delivered and installed at `z` before `n`, raising `level(n, z) ≥ L + 1 > L`, CONTRADICTION!!
            have hLevCzLe : (r.stateAt c_z (.inl (W.target q_f))).level ≤ L := by
              have h1 := hNoDropMono (W.target q_f) hczLtN.le
              rw [hLevComp (W.target q_f) hReachTgt] at h1; exact h1
            have hLevCzGe : L ≤ (r.stateAt c_z (.inl (W.target q_f))).level :=
              wave_boundary_sent_connect_level_le_target run minimum distinct onePort hSendZ (hazLtDz.trans hdzLtCz).le
            have hOutUp : (W.reverse q_f, Packet.initiate (L + 1) (W.weight (W.reverse q_f)) .searching) ∈
                (r.stateAt (c_z + 1) (.inl (W.target q_f))).outbox := by
              have hPCz : r.stateAt (c_z + 1) = uc_z := by simp only [Path.stateAt, hEvCz]
              have hEffCz := service_head_effect run.2 hEvCz hHdCz
              let sC := wake (W.incident (W.target q_f)) W.weight {r.stateAt c_z (.inl (W.target q_f)) with inbox := tlc_z}
              have hWakeLC : sC.level = (r.stateAt c_z (.inl (W.target q_f))).level :=
                wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run c_z (W.target q_f)
                  (sleeping_core_invariant.stateAt run c_z (W.target q_f) asleep))
              have hNotLtC : ¬ L < sC.level := by omega
              have hNbC : sC.status (W.reverse q_f) ≠ .basic := by
                intro hBas
                rw [hEffCz] at hPopCz
                change (W.reverse q_f, Packet.connect L) ∉
                  (receiveConnect (W.incident (W.target q_f)) W.weight
                    {r.stateAt c_z (.inl (W.target q_f)) with inbox := tlc_z} (W.reverse q_f) L).inbox at hPopCz
                unfold receiveConnect at hPopCz; dsimp only at hPopCz
                rw [ite_eq_right hNotLtC, ite_eq_left hBas] at hPopCz
                exact hPopCz (List.mem_append_right _ (List.mem_singleton.mpr rfl))
              rw [hPCz, hEffCz]
              change (W.reverse q_f, Packet.initiate (L + 1) (W.weight (W.reverse q_f)) .searching) ∈
                (receiveConnect (W.incident (W.target q_f)) W.weight
                  {r.stateAt c_z (.inl (W.target q_f)) with inbox := tlc_z} (W.reverse q_f) L).outbox
              unfold receiveConnect; dsimp only
              rw [ite_eq_right hNotLtC, ite_eq_right hNbC]
              simp only [emit, List.mem_append, List.mem_singleton]
              right; have hEqL : sC.level = L := by omega
              rw [hEqL]
            obtain ⟨_, d_up, _, _, _, _, hdupLtN, _, hRecvUp, _⟩ :=
              quiet_outbox_sent_and_delivered fair noSend noRecv live (Nat.succ_le_of_lt hczLtN)
                (by rwa [W.source_reverse])
            have hNotDefUp : ¬ DeferredAt (W.incident z) W.weight (r.stateAt n (.inl z))
                q_f (.initiate (L + 1) (W.weight (W.reverse q_f)) .searching) := by
              intro hD; simp [DeferredAt] at hD
            have hNotDefUp' : ¬ DeferredAt (W.incident (W.target (W.reverse q_f))) W.weight
                (r.stateAt n (.inl (W.target (W.reverse q_f)))) (W.reverse (W.reverse q_f))
                (.initiate (L + 1) (W.weight (W.reverse q_f)) .searching) := by
              rw [W.target_reverse, W.reverse_reverse, hSrcQf]; exact hNotDefUp
            obtain ⟨j_up, u_up, tl_up, _, hjupLtN, hEvUp, hHdUp, _⟩ :=
              quiet_delivered_nondeferred_serviced run hdupLtN hRecvUp allDef hNotDefUp'
            rw [W.target_reverse, hSrcQf] at hEvUp
            rw [W.target_reverse, W.reverse_reverse, hSrcQf] at hHdUp
            have hPostUp : r.stateAt (j_up + 1) = u_up := by simp only [Path.stateAt, hEvUp]
            have hLevUp : (r.stateAt (j_up + 1) (.inl z)).level = L + 1 := by
              rw [hPostUp, service_head_effect run.2 hEvUp hHdUp]; exact dispatch_initiate_sets_level ..
            have hMN := hNoDropMono z (Nat.succ_le_of_lt hjupLtN)
            rw [hLevUp, hLevComp z hReachZ] at hMN; omega
    intro k z j_z p_z u_z tl_z hk hR hjz hEv hHd hNoI hBw hAct
    exact hRec n k z j_z p_z u_z tl_z (Nat.sub_le n k) hk hR hjz hEv hHd hNoI hBw hAct
  -- Step 4: Compare `bw1 := (r.stateAt h1 (.inl x1)).bestWeight`, `bw2 := (r.stateAt h2 (.inl x2)).bestWeight`, `w1`, `w2`!
  set bw1 := (r.stateAt h1 (.inl x1)).bestWeight
  set bw2 := (r.stateAt h2 (.inl x2)).bestWeight
  have hMakeFollow : ∀ {k : Nat} {x : Node} {p_r : Port} {w_r : Option Nat} {u : Config Node Port} {tl : List (Port × Packet)},
      r.events.get? k = some (.internal x (), u) →
      (r.stateAt k (.inl x)).inbox = (p_r, .report w_r) :: tl →
      (r.stateAt k (.inl x)).parent = some p_r →
      (r.stateAt k (.inl x)).phase ≠ .searching →
      (r.stateAt k (.inl x)).level = L →
      improves (r.stateAt k (.inl x)).bestWeight w_r = true →
      ∀ (q_f : Port), (r.stateAt k (.inl x)).bestHop = some q_f →
        ((r.stateAt k (.inl x)).status q_f = .branch →
          (q_f, Packet.changeRoot) ∈ (r.stateAt (k + 1) (.inl x)).outbox) ∧
        ((r.stateAt k (.inl x)).status q_f ≠ .branch →
          (q_f, Packet.connect L) ∈ (r.stateAt (k + 1) (.inl x)).outbox ∧
          HasBranch (r.stateAt (k + 1)) x q_f) := by
    intro k x p_r w_r u tl hEv hHd hPar hNS hLev hImp q_f hHop
    have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
    have hEff := service_head_effect run.2 hEv hHd
    constructor
    · intro hBr
      rw [hPost, hEff]
      simp [dispatch, receiveReport, hPar, hNS, hImp, followBest, hHop, hBr, emit]
    · intro hNb
      constructor
      · rw [hPost, hEff]; simp [dispatch, receiveReport, hPar, hNS, hImp, followBest, hHop, hNb, emit, select, hLev]
      · rw [HasBranch, hPost, hEff]; simp [dispatch, receiveReport, hPar, hNS, hImp, followBest, hHop, hNb, emit, select]
  have hLevH1 : (r.stateAt h1 (.inl x1)).level = L := by
    have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj1LtH1)
      (fun z hz1 hz2 => hNoI1 z hz1 (hz2.trans hh1LtN))
    have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = L := by
      rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
    exact hMeta.2.1.trans hL1
  have hLevH2 : (r.stateAt h2 (.inl x2)).level = L := by
    have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj2LtH2)
      (fun z hz1 hz2 => hNoI2 z hz1 (hz2.trans hh2LtN))
    have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
    have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = L := by
      rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
    exact hMeta.2.1.trans hL2
  by_cases hImp1 : improves bw1 w2 = true
  · have hBwNe : bw1 ≠ none := by intro hE; simp [hE, improves] at hImp1
    exact hFollowContradiction h1 x1 j1 core u1 _ hh1LtN hReachX1 hj1LtH1 hEvJ1 hHdJ1 hNoI1 hBwNe
      (hMakeFollow hEvH1 hHdH1 hParH1 hNSH1 hLevH1 hImp1)
  by_cases hImp2 : improves bw2 w1 = true
  · have hBwNe : bw2 ≠ none := by intro hE; simp [hE, improves] at hImp2
    exact hFollowContradiction h2 x2 j2 (W.reverse core) u2 _ hh2LtN hReachX2 hj2LtH2 hEvJ2 hHdJ2 hNoI2 hBwNe
      (hMakeFollow hEvH2 hHdH2 hParH2 hNSH2 hLevH2 hImp2)
  by_cases hHalt1 : w2 = none ∧ bw1 = none
  · have hPostH1 : r.stateAt (h1 + 1) = uh1 := by simp only [Path.stateAt, hEvH1]
    have hHalt : (r.stateAt (h1 + 1) (.inl x1)).phase = .halted := by
      rw [hPostH1, service_head_effect run.2 hEvH1 hHdH1]
      have hB1 : (r.stateAt h1 (.inl x1)).bestWeight = none := hHalt1.2
      simp [dispatch, receiveReport, hParH1, hNSH1, hB1, hHalt1.1, improves]
    exact hNoHaltAt (h1 + 1) (Nat.succ_le_of_lt hh1LtN) x1 hHalt
  by_cases hHalt2 : w1 = none ∧ bw2 = none
  · have hPostH2 : r.stateAt (h2 + 1) = uh2 := by simp only [Path.stateAt, hEvH2]
    have hHalt : (r.stateAt (h2 + 1) (.inl x2)).phase = .halted := by
      rw [hPostH2, service_head_effect run.2 hEvH2 hHdH2]
      have hB2 : (r.stateAt h2 (.inl x2)).bestWeight = none := hHalt2.2
      simp [dispatch, receiveReport, hParH2, hNSH2, hB2, hHalt2.1, improves]
    exact hNoHaltAt (h2 + 1) (Nat.succ_le_of_lt hh2LtN) x2 hHalt
  -- Otherwise: compare `bw1 ≤ w1` and `bw2 ≤ w2` (Wait: `h1` might be `< s1` if `x1` staged `Report w1` at `q1 < h1 < s1`!
  -- In ALL cases `bw1` and `w1` are both at `x1` after `x1` settled, so `bw1 = w1` or at least `candidateWeight bw1 ≤ candidateWeight w1`
  -- wait: if `h1 < s1`, `local_minimum_persists_without_installation` gives `candidateWeight w1 ≤ candidateWeight bw1`!
  -- Let's check BOTH directions! Wait: after `x1` is `.settled` (`reportsDue = 0 ∧ testing = none`), can `bestWeight` EVER change without installation?
  -- NO! Because `updateBest` ONLY runs on `Accept` (requires `testing ≠ none`) or non-parent `Report` (requires `0 < reportsDue`)!
  -- Even simpler: `bw1 = (r.stateAt n (.inl x1)).bestWeight` AND `w1 = (r.stateAt n (.inl x1)).bestWeight`!
  -- Wait: is `bestWeight` constant from `h1` to `n` and from `s1` to `n`?
  -- Let's check: `local_minimum_persists_without_installation` ALREADY gives:
  --   `candidateWeight (r.stateAt n (.inl x1)).bestWeight ≤ candidateWeight bw1` AND `≤ candidateWeight w1`!
  -- Wait: if `bw1 = none`, can `w1 = some _`? Only if `h1 < s1` AND `x1` updated `bestWeight` in `[h1, s1)` while `.settled`!
  -- So a 12-line helper: once `(r.stateAt k (.inl x)).phase ≠ .searching` in `(j_x, n)` with `NoInstallation`, `bestWeight` is CONSTANT!
  have hConstBw : ∀ {j_x k1 k2 : Nat} {px : Port} {ux : Config Node Port} {tlx : List (Port × Packet)},
      ∀ (x : Node), j_x < k1 → k1 ≤ k2 → k2 ≤ n →
      r.events.get? j_x = some (.internal x (), ux) →
      (r.stateAt j_x (.inl x)).inbox = (px, .initiate L (W.weight core) .searching) :: tlx →
      NoInstallation r x (j_x + 1) n →
      (r.stateAt k1 (.inl x)).phase ≠ .searching →
      (r.stateAt k2 (.inl x)).bestWeight = (r.stateAt k1 (.inl x)).bestWeight := by
    intro j_x k1 k2 px ux tlx x hjxK1 hk12 hk2N hEvJx hHdJx hNoIX hNS1
    have hNonS : ∀ t, k1 ≤ t → t ≤ k2 → (r.stateAt t (.inl x)).phase ≠ .searching := by
      intro t ht1 ht2
      induction t, ht1 using Nat.le_induction with
      | base => exact hNS1
      | succ m' hm' ih =>
        have hIH := ih (by omega)
        cases hEvM : r.events.get? m' with
        | none => simpa [Path.stateAt, hEvM] using hIH
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
          rw [hPM]; have hPart := (run.2 m' actM uM hEvM).2 (.inl x)
          unfold Participates at hPart; split at hPart
          · rw [hPart]; exact hIH
          · cases actM with
            | send _ _ => rcases hPart with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hIH
            | receive _ _ | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq]; exact hIH
            | respond _ x' => exact x'.elim
            | invoke _ x' =>
              cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput wake
              by_cases hStp : (r.stateAt m' (.inl x)).stopped = true
              · simp only [hStp, ↓reduceIte]; exact hIH
              · simp only [hStp]
                by_cases hAsM : (r.stateAt m' (.inl x)).phase = .asleep
                · simp only [hAsM, ↓reduceIte]; cases least W.weight (W.incident x) <;> simp [emit, select]
                · simp only [hAsM, ↓reduceIte]; exact hIH
            | internal y x' =>
              cases x'
              rcases hPart with ⟨hEqY, _, _, hNeI, _, hEqH⟩
              subst y
              obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
              rw [hEqH]; unfold handle; rw [hInb]
              let s0 : State Port := {r.stateAt m' (.inl x) with inbox := tl}
              have hWk : (wake (W.incident x) W.weight s0).phase ≠ .searching := by
                unfold wake; by_cases hAsM : s0.phase = .asleep
                · simp only [hAsM, ↓reduceIte]; cases least W.weight (W.incident x) <;> simp [emit, select]
                · simp only [hAsM, ↓reduceIte]; exact hIH
              have hRel : ∀ s : State Port, s.phase ≠ .searching → (relayReport s).phase ≠ .searching := by
                intro s hs; unfold relayReport; split_ifs <;> (try cases s.parent) <;> simp [emit, hs]
              have hFol : ∀ s : State Port, s.phase ≠ .searching → (followBest s).phase ≠ .searching := by
                intro s hs; unfold followBest; cases s.bestHop with
                | none => exact hs
                | some _ => dsimp only; split_ifs <;> simp [emit, select, hs]
              have hPr : ∀ s : State Port, s.phase ≠ .searching → (probe (W.incident x) W.weight s).phase ≠ .searching := by
                intro s hs; unfold probe; cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident x)) with
                | none => exact hRel {s with testing := none} hs
                | some _ => exact hs
              cases pkt with
              | initiate l' f' m0 => exact (hNoIX m' (by omega) (by omega) uM q l' f' m0 tl hEvM hInb).elim
              | connect _ =>
                unfold dispatch receiveConnect; dsimp only; split
                · cases (wake (W.incident x) W.weight s0).core <;> (try split) <;> exact hWk
                · split <;> exact hWk
              | test _ _ =>
                unfold dispatch receiveTest; dsimp only; split
                · exact hWk
                · split
                  · exact hWk
                  · split
                    · apply hPr; unfold rejectBasic; split_ifs <;> exact hWk
                    · unfold rejectBasic; split_ifs <;> exact hWk
              | accept => unfold dispatch; apply hRel; unfold updateBest; split_ifs <;> exact hIH
              | reject => unfold dispatch; apply hPr; unfold rejectBasic; split_ifs <;> exact hIH
              | report _ =>
                unfold dispatch receiveReport; dsimp only
                split_ifs <;> first
                  | exact hIH
                  | exact hFol _ hIH
                  | (apply hRel; unfold updateBest; split_ifs <;> exact hIH)
                  | simp
              | changeRoot => exact hFol _ hIH
    -- Now prove `bestWeight` doesn't change on `[k1, k2]` because neither `Accept` nor non-parent `Report` can fire while non-searching!
    induction k2, hk12 using Nat.le_induction with
    | base => rfl
    | succ m' hm' ih =>
      rw [← ih (by omega) (fun t ht1 ht2 => hNonS t ht1 (by omega))]
      have hNSm := hNonS m' hm' (by omega)
      cases hEvM : r.events.get? m' with
      | none => simp [Path.stateAt, hEvM]
      | some ap =>
        rcases ap with ⟨actM, uM⟩
        have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
        rw [hPM]; have hPart := (run.2 m' actM uM hEvM).2 (.inl x)
        unfold Participates at hPart; split at hPart
        · rw [hPart]
        · cases actM with
          | send _ _ => rcases hPart with ⟨_, _, _, _, hEq⟩; rw [hEq]
          | receive _ _ | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq]
          | respond _ x' => exact x'.elim
          | invoke _ x' =>
            cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput wake
            by_cases hStp : (r.stateAt m' (.inl x)).stopped = true
            · simp [hStp]
            · simp only [hStp]
              by_cases hAsM : (r.stateAt m' (.inl x)).phase = .asleep
              · simp only [hAsM, ↓reduceIte]; cases least W.weight (W.incident x) <;> simp [emit, select]
              · simp [hAsM]
          | internal y x' =>
            cases x'
            rcases hPart with ⟨hEqY, _, _, hNeI, _, hEqH⟩
            subst y
            obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
            rw [hEqH]; unfold handle; rw [hInb]
            let s0 : State Port := {r.stateAt m' (.inl x) with inbox := tl}
            change (dispatch (W.incident x) W.weight s0 q pkt).bestWeight = s0.bestWeight
            have hWk : (wake (W.incident x) W.weight s0).bestWeight = s0.bestWeight := by
              unfold wake; by_cases hAsM : s0.phase = .asleep
              · simp only [hAsM, ↓reduceIte]; cases least W.weight (W.incident x) <;> simp [emit, select]
              · simp [hAsM]
            have hPr : ∀ s : State Port, (probe (W.incident x) W.weight s).bestWeight = s.bestWeight := by
              intro s; unfold probe; cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident x)) with
              | none => unfold relayReport; split_ifs <;> (try cases s.parent) <;> simp [emit]
              | some _ => simp [emit]
            have hRj : ∀ s : State Port, (rejectBasic s q).bestWeight = s.bestWeight := by
              intro s; unfold rejectBasic; split_ifs <;> rfl
            cases pkt with
            | initiate l' f' m0 => exact (hNoIX m' (by omega) (by omega) uM q l' f' m0 tl hEvM hInb).elim
            | connect _ =>
              unfold dispatch receiveConnect; dsimp only; split
              · cases (wake (W.incident x) W.weight s0).core with
                | none => exact hWk
                | some _ => dsimp only; split <;> exact hWk
              · split <;> exact hWk
            | test _ _ =>
              unfold dispatch receiveTest; dsimp only; split
              · exact hWk
              · split
                · exact hWk
                · split
                  · rw [hPr, hRj, hWk]
                  · simp only [emit]; rw [hRj, hWk]
            | reject => unfold dispatch; rw [hPr, hRj]
            | changeRoot =>
              unfold dispatch followBest; cases s0.bestHop with
              | none => rfl
              | some _ => dsimp only; split <;> rfl
            | accept =>
              exfalso
              have hMemAcc : (q, Packet.accept) ∈ (r.stateAt m' (.inl x)).inbox := hInb ▸ List.mem_cons_self ..
              have hSrcQ : W.source q = x := by
                obtain ⟨d_a, _, _, _, hOccA, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hInb
                obtain ⟨_, _, _, hTgtA⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccA ▸ List.mem_cons_self ..)
                rwa [W.target_reverse] at hTgtA
              have hSlot : (r.stateAt m' (.inl x)).testing = some q := by
                have hCnt := (hCert m').ext.boundary.counts q; rw [hSrcQ] at hCnt
                have hPos : 0 < probeMessages W.toLinks (r.stateAt m') q := by
                  unfold probeMessages
                  apply Nat.add_pos_left; apply Nat.add_pos_right
                  exact (buffered_count_positive W.toLinks run m' hMemAcc testReply rfl).2
                split_ifs at hCnt with hEq
                · exact hEq
                · omega
              exact hNSm (wave_boundary_testing_some_implies_searching run minimum distinct onePort m' x (by rw [hSlot]; simp))
            | report w =>
              unfold dispatch receiveReport; dsimp only
              by_cases hNP : s0.parent ≠ some q
              · rw [ite_eq_left hNP]
                exfalso
                have hDeb : ChildReportDebit r x m' := ⟨q, w, uM, tl, hEvM, hInb, hNP⟩
                have hPos := wave_boundary_positive_reportsDue_global run minimum distinct onePort m' x hDeb
                have hZero := wave_boundary_nonsearching_reportsDue_zero run minimum distinct onePort m' x hNSm
                omega
              · rw [ite_eq_right hNP]
                by_cases hST : s0.phase = .searching
                · exact (hNSm hST).elim
                · rw [ite_eq_right hST]
                  by_cases hImpT : improves s0.bestWeight w = true
                  · rw [ite_eq_left hImpT]
                    unfold followBest; cases hBh : s0.bestHop with
                    | none => rfl
                    | some pB => dsimp only; by_cases hBrB : s0.status pB = .branch <;> simp [hBrB, emit, select]
                  · rw [ite_eq_right hImpT]
                    by_cases hHT : w = none ∧ s0.bestWeight = none <;> simp [hHT]
  have hNSs1 : (r.stateAt s1 (.inl x1)).phase ≠ .searching := by
    have hSnap := sent_report_has_ready_minimum run hSendR1
    exact fun hS => by
      obtain ⟨_, _, hDue | hTest⟩ := searching_work_invariant.stateAt run s1 x1 hS
      · rw [hSnap.2.1] at hDue; omega
      · exact hTest hSnap.2.2.1
  have hNSs2 : (r.stateAt s2 (.inl x2)).phase ≠ .searching := by
    have hSnap := sent_report_has_ready_minimum run hSendR2
    rw [W.source_reverse] at hSnap
    exact fun hS => by
      obtain ⟨_, _, hDue | hTest⟩ := searching_work_invariant.stateAt run s2 x2 hS
      · rw [hSnap.2.1] at hDue; omega
      · exact hTest hSnap.2.2.1
  have hBw1EqW1 : bw1 = w1 := by
    have hN1 := hConstBw x1 hj1LtH1 hh1LtN.le le_rfl hEvJ1 hHdJ1 hNoI1 hNSH1
    have hN1' := hConstBw x1 hj1LtS1 hs1LtN.le le_rfl hEvJ1 hHdJ1 hNoI1 hNSs1
    dsimp only [bw1]; rw [← hN1, hN1', hBestS1]
  have hBw2EqW2 : bw2 = w2 := by
    have hN2 := hConstBw x2 hj2LtH2 hh2LtN.le le_rfl hEvJ2 hHdJ2 hNoI2 hNSH2
    have hN2' := hConstBw x2 hj2LtS2 hs2LtN.le le_rfl hEvJ2 hHdJ2 hNoI2 hNSs2
    dsimp only [bw2]; rw [← hN2, hN2', hBestS2]
  -- Now `bw1 = w1`, `bw2 = w2`, `¬ improves w1 w2`, `¬ improves w2 w1`, `¬ (w1 = none ∧ w2 = none)` → `w1 = some v ∧ w2 = some v`!
  rw [hBw1EqW1] at hImp1 hHalt1
  rw [hBw2EqW2] at hImp2 hHalt2
  cases hw1 : w1 with
  | none =>
    cases hw2 : w2 with
    | none => exact hHalt2 ⟨hw1, hw2⟩
    | some v2 => rw [hw1, hw2] at hImp2; simp [improves] at hImp2
  | some v1 =>
    cases hw2 : w2 with
    | none => rw [hw1, hw2] at hImp1; simp [improves] at hImp1
    | some v2 =>
      rw [hw1, hw2] at hImp1 hImp2
      simp only [improves, decide_eq_true_eq, not_lt] at hImp1 hImp2
      have hvEq : v1 = v2 := le_antisymm hImp2 hImp1
      subst hvEq
      -- Trace both `bw1 = some v1` (at `h1`) and `bw2 = some v1` (at `h2`) to `AcceptExchange`s on opposite sides of `cut`!
      have hCoreInst1 : ∃ j u tl, j < n ∧ r.events.get? j = some (.internal x1 (), u) ∧
          (r.stateAt j (.inl x1)).inbox = (core, .initiate L (W.weight core) .searching) :: tl :=
        ⟨j1, u1, _, hj1LtN, hEvJ1, hHdJ1⟩
      have hCoreInst2 : ∃ j u tl, j < n ∧ r.events.get? j = some (.internal x2 (), u) ∧
          (r.stateAt j (.inl x2)).inbox = (W.reverse core, .initiate L (W.weight core) .searching) :: tl :=
        ⟨j2, u2, _, hj2LtN, hEvJ2, hHdJ2⟩
      obtain ⟨m1, hm1Lt, y1, q1, xchg1, hWgt1, hCut1, hTL1, hTC1⟩ :=
        wave_boundary_searching_epoch_bestWeight_to_cut_accept run minimum distinct onePort
          hCoreAdj hCoreInst1 hCoreInst2 hLevX1 hLevX2 hh1LtN.le hj1LtH1 hEvJ1 hHdJ1
          (fun t ht1 ht2 => hNoI1 t ht1 (ht2.trans hh1LtN)) (SimpleGraph.Reachable.refl _) (hBw1EqW1.trans hw1)
      obtain ⟨m2, hm2Lt, y2, q2, xchg2, hWgt2, hCut2, hTL2, hTC2⟩ :=
        wave_boundary_searching_epoch_bestWeight_to_cut_accept run minimum distinct onePort
          hCoreAdj hCoreInst1 hCoreInst2 hLevX1 hLevX2 hh2LtN.le hj2LtH2 hEvJ2 hHdJ2
          (fun t ht1 ht2 => hNoI2 t ht1 (ht2.trans hh2LtN)) (SimpleGraph.Reachable.refl _) (hBw2EqW2.trans hw2)
      -- By `distinct`, `W.weight q1 = v1 = W.weight q2` forces `s(y1, W.target q1) = s(y2, W.target q2)`!
      have hEdgeEq : s(y1, W.target q1) = s(y2, W.target q2) := by
        have hSrc1 := xchg1.sourcePort
        have hSrc2 := xchg2.sourcePort
        have hMem1 : s(y1, W.target q1) ∈ W.graph.edgeSet := by
          rw [← hSrc1]; exact (W.adjacent_iff ..).2 ⟨q1, rfl, rfl⟩
        have hMem2 : s(y2, W.target q2) ∈ W.graph.edgeSet := by
          rw [← hSrc2]; exact (W.adjacent_iff ..).2 ⟨q2, rfl, rfl⟩
        have hW1 : W.edgeWeight s(y1, W.target q1) = v1 := by
          rw [← hSrc1, ← W.correct_weight q1]; exact hWgt1
        have hW2 : W.edgeWeight s(y2, W.target q2) = v1 := by
          rw [← hSrc2, ← W.correct_weight q2]; exact hWgt2
        exact distinct hMem1 hMem2 (hW1.trans hW2.symm)
      rcases Sym2.eq_iff.mp hEdgeEq with ⟨hYEq, _⟩ | ⟨hY1T2, hT1Y2⟩
      · -- `y1 = y2`: contradicts `LogicalParticipationCore.split_at_core`!
        subst hYEq
        have hReachY1 : (CompletedJoinGraph W r n).Reachable i y1 :=
          hReachX1.trans (hCut1.mono (SimpleGraph.deleteEdges_le _))
        have hCoreY1 : LogicalParticipationCore W r n y1 core birth :=
          hCore.along_component hReachY1.symm
        exact (hCoreY1.split_at_core hCompForestN).2 ⟨hCut1, hCut2⟩
      · -- `W.target q1 = y2` and `y1 = W.target q2`: `xchg1.replyForeign` contradicts `wave_boundary_same_completed_rank_same_core`!
        have hReachY1 : (CompletedJoinGraph W r n).Reachable i y1 :=
          hReachX1.trans (hCut1.mono (SimpleGraph.deleteEdges_le _))
        have hReachY2 : (CompletedJoinGraph W r n).Reachable i y2 :=
          hReachX2.trans (hCut2.mono (SimpleGraph.deleteEdges_le _))
        have hRepLtN : xchg1.replyService < n :=
          (xchg1.timeSend.trans (xchg1.timeDelivery.trans xchg1.timeBuffered)).trans (hm1Lt.trans hh1LtN)
        have hWakeLevR : (wake (W.incident y2) W.weight
            {r.stateAt xchg1.replyService (.inl y2) with inbox := xchg1.replyTail}).level =
            (r.stateAt xchg1.replyService (.inl y2)).level :=
          wake_keeps_level_of_sleep_zero (fun asleep => coreless_level_invariant.stateAt run xchg1.replyService y2
            (sleeping_core_invariant.stateAt run xchg1.replyService y2 asleep))
        have hRepLevGe : L ≤ (r.stateAt xchg1.replyService (.inl y2)).level := by
          have hR := xchg1.replyReady
          rw [hT1Y2, hTL1, hWakeLevR] at hR; exact hR
        have hRepLevLe : (r.stateAt xchg1.replyService (.inl y2)).level ≤ L := by
          have hM := hNoDropMono y2 hRepLtN.le
          rw [hLevComp y2 hReachY2] at hM; exact hM
        have hRepLevEq : (r.stateAt xchg1.replyService (.inl y2)).level = L := le_antisymm hRepLevLe hRepLevGe
        have hRepCoreNe : (r.stateAt xchg1.replyService (.inl y2)).core ≠ none := by
          intro hNone
          have hZ := coreless_level_invariant.stateAt run xchg1.replyService y2 hNone
          omega
        cases hRepCore : (r.stateAt xchg1.replyService (.inl y2)).core with
        | none => exact hRepCoreNe hRepCore
        | some f_r =>
          have hWakeCoreR : (wake (W.incident y2) W.weight
              {r.stateAt xchg1.replyService (.inl y2) with inbox := xchg1.replyTail}).core = some f_r := by
            unfold wake
            by_cases hAs : (r.stateAt xchg1.replyService (.inl y2)).phase = .asleep
            · exfalso
              have hN := sleeping_core_invariant.stateAt run xchg1.replyService y2 hAs
              rw [hRepCore] at hN; cases hN
            · simp [hAs, hRepCore]
          have hSameCore : f_r = W.weight core := by
            -- Compare `(xchg1.replyService, y2)` with `(h1, x1)` (both at level `L = completedLevels W r n y2`!)
            have hCoreH1 : (r.stateAt h1 (.inl x1)).core = some (W.weight core) := by
              have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj1LtH1)
                (fun z hz1 hz2 => hNoI1 z hz1 (hz2.trans hh1LtN))
              have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
              have hC1 : (r.stateAt (j1 + 1) (.inl x1)).core = some (W.weight core) := by
                rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]
                simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
                cases least W.weight (List.filter (fun e => (r.stateAt j1 (.inl x1)).status e == Status.basic) (W.incident x1)) with
                | none => split_ifs <;> rfl
                | some _ => rfl
              exact hMeta.1.trans hC1
            exact wave_boundary_same_completed_rank_same_core run distinct onePort
              hRepLtN.le hh1LtN.le le_rfl hRepCore hCoreH1 hRepLevEq hLevH1
              (hReachY2.symm.trans hReachX1) (by rw [← aligned y2, hLevComp y2 hReachY2])
              (fun m _ => hCert m) hForestN
          have hFor := xchg1.replyForeign
          rw [hT1Y2, hTC1, hWakeCoreR, hSameCore] at hFor
          exact hFor rfl

/-- Unconditional `noQuietFrontier` for live woken fair executions of GHS on
graphs with distinct edge weights and unique oriented ports. -/
theorem noQuietFrontier_global
    [Fintype Node] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j x, (r.stateAt j (.inl x)).stopped = false)
    (woken : ∀ x, ∃ k, (r.stateAt k (.inl x)).phase ≠ .asleep) :
    ¬ ∃ n i e,
      (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m, t)) ∧
      (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m, t)) ∧
      (∀ x p m, (p, m) ∈ (r.stateAt n (.inl x)).inbox →
        DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m) ∧
      (∀ x, (r.stateAt n (.inl x)).level = completedLevels W r n x) ∧
      (∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level) ∧
      (¬ ∃ p, (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
        HasBranch (r.stateAt n) (W.source p) p) ∧
      (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
      (r.stateAt n (.inl (W.source e))).status e = .basic := by
  rintro ⟨n, i, e, noSend, noRecv, allDef, aligned, minLev, noBranchExit, hReachSrc, hNotReachTgt, hBasicE⟩
  by_cases hZeroL : (r.stateAt n (.inl i)).level = 0
  · -- Level-0 case: `CompletedJoinGraph W r n` has no edges out of `i` (`completedLevels = 0`),
    -- so `W.source e = i` and `i` has an incident port `e`. Since `woken i`, `i` woke up and marked
    -- its minimum incident port `p0` as `.branch`, contradicting `noBranchExit`!
    have hCompZero : completedLevels W r n i = 0 := by rw [← aligned i]; exact hZeroL
    have hAdjPosRank : ∀ {u v : Node}, (CompletedJoinGraph W r n).Adj u v → 0 < completedLevels W r n u := by
      intro u v hAdj
      have hStep0 : ∀ k, (CompletedJoinGraph W r k).Adj u v → 0 < completedLevels W r k u := by
        intro k
        induction k with
        | zero =>
          intro h0
          rcases h0 with ⟨_, _, _, ⟨c, hc, _⟩⟩ | ⟨_, _, _, ⟨c, hc, _⟩⟩ <;> omega
        | succ m ih =>
          intro hAdjM
          by_cases hOld : (CompletedJoinGraph W r m).Adj u v
          · exact (ih hOld).trans_le (completedLevels_mono W (Nat.le_succ m) u)
          · by_cases hPosM : 0 < completedLevels W r m u
            · exact hPosM.trans_le (completedLevels_mono W (Nat.le_succ m) u)
            · have hZu : completedLevels W r m u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hPosM)
              by_cases hPosV : 0 < completedLevels W r m v
              · have hEqUV := completedLevels_eq_of_reachable W hAdjM.reachable
                have hLeV := completedLevels_mono W (r := r) (show m ≤ m + 1 from Nat.le_succ m) v
                omega
              · have hZv : completedLevels W r m v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hPosV)
                have hFresh : ∃ e_f, JoinCompletedAt W.toLinks r e_f m ∧
                    ¬ (CompletedJoinGraph W r m).Adj (W.source e_f) (W.target e_f) ∧
                    s(W.source e_f, W.target e_f) = s(u, v) := by
                  rcases hAdjM with ⟨e_f, hSu, hTv, ⟨c, hc, hJoin⟩⟩ | ⟨e_f, hSv, hTu, ⟨c, hc, hJoin⟩⟩
                  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | rfl
                    · exact (hOld (Or.inl ⟨e_f, hSu, hTv, ⟨c, hlt, hJoin⟩⟩)).elim
                    · exact ⟨e_f, hJoin, by rwa [hSu, hTv], by rw [hSu, hTv]⟩
                  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | rfl
                    · exact (hOld (Or.inr ⟨e_f, hSv, hTu, ⟨c, hlt, hJoin⟩⟩)).elim
                    · exact ⟨e_f, hJoin, by rw [hSv, hTu]; exact fun h => hOld h.symm, by rw [hSv, hTu, Sym2.eq_swap]⟩
                obtain ⟨e_f, hJoinF, hMissF, hEdgeF⟩ := hFresh
                have hAt := congrFun (completedLevels_at_fresh_join W hJoinF hMissF) u
                rcases Sym2.eq_iff.mp hEdgeF with ⟨hSu, hTv⟩ | ⟨hSv, hTu⟩
                · rw [hSu, hTv, hZu, hZv] at hAt
                  rw [hAt]; simp [joinedLevels, joinedLevel]
                · rw [hSv, hTu, hZu, hZv] at hAt
                  rw [hAt]; simp [joinedLevels, joinedLevel]
      exact hStep0 n hAdj
    have hSrcEqI : W.source e = i := by
      by_contra hNe
      obtain ⟨p⟩ := hReachSrc
      cases p with
      | nil => exact hNe rfl
      | @cons _ v _ hAdj _ =>
        have hPos := hAdjPosRank hAdj
        omega
    -- Waking is irreversible: if `phase(k, i) ≠ .asleep` for some `k ≤ n`, then `phase(n, i) ≠ .asleep`.
    have hAwakePersists : ∀ {a b : Nat}, a ≤ b → (r.stateAt a (.inl i)).phase ≠ .asleep →
        (r.stateAt b (.inl i)).phase ≠ .asleep := by
      intro a b hab hAw
      induction b, hab using Nat.le_induction with
      | base => exact hAw
      | succ m' hm' ih =>
        intro hAs
        have hSt := (sleeping_quiet_at fair.1 (m' + 1) i hAs)
        cases hEvM : r.events.get? m' with
        | none => simp only [Path.stateAt, hEvM] at hAs; exact ih hAs
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
          rw [hPM] at hAs
          have hPart := (fair.1.2 m' actM uM hEvM).2 (.inl i)
          unfold Participates at hPart; split at hPart
          · rw [hPart] at hAs; exact ih hAs
          · cases actM with
            | send _ _ => rcases hPart with ⟨_, _, _, _, hEq⟩; rw [hEq] at hAs; exact ih hAs
            | receive _ _ | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hAs; exact ih hAs
            | respond _ x' => exact x'.elim
            | invoke _ x' =>
              cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq] at hAs
              unfold wakeInput wake at hAs
              by_cases hStp : (r.stateAt m' (.inl i)).stopped = true
              · simp only [hStp] at hAs; exact ih hAs
              · simp only [hStp] at hAs
                by_cases hAsM : (r.stateAt m' (.inl i)).phase = .asleep
                · exact ih hAsM
                · simp only [hAsM, ↓reduceIte] at hAs; exact ih hAs
            | internal y x' =>
              cases x'
              rcases hPart with ⟨_, _, _, hNeI, _, hEqH⟩
              obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
              rw [hEqH] at hAs; unfold handle at hAs; rw [hInb] at hAs
              let s0 : State Port := {r.stateAt m' (.inl i) with inbox := tl}
              have hWk : (wake (W.incident i) W.weight s0).phase ≠ .asleep := by
                unfold wake; split_ifs
                · cases least W.weight (W.incident i) <;> simp [emit, select]
                · exact ih
              have hRel : ∀ s : State Port, s.phase ≠ .asleep → (relayReport s).phase ≠ .asleep := by
                intro s hs; unfold relayReport; split_ifs <;> (try cases s.parent) <;> simp [emit, hs]
              have hFol : ∀ s : State Port, s.phase ≠ .asleep → (followBest s).phase ≠ .asleep := by
                intro s hs; unfold followBest; cases s.bestHop with
                | none => exact hs
                | some _ => dsimp only; split_ifs <;> simp [emit, select, hs]
              have hPr : ∀ s : State Port, s.phase ≠ .asleep → (probe (W.incident i) W.weight s).phase ≠ .asleep := by
                intro s hs; unfold probe; cases least W.weight (List.filter (fun e => s.status e == Status.basic) (W.incident i)) with
                | none => exact hRel {s with testing := none} hs
                | some _ => exact hs
              cases pkt with
              | initiate _ _ m0 =>
                unfold dispatch receiveInitiate at hAs; dsimp only at hAs
                cases m0 with
                | searching => exact hPr _ (by simp) hAs
                | settled => simp at hAs
              | connect lC =>
                unfold dispatch receiveConnect at hAs; dsimp only at hAs
                by_cases hLtC : lC < (wake (W.incident i) W.weight s0).level
                · rw [ite_eq_left hLtC] at hAs
                  cases hC : (wake (W.incident i) W.weight s0).core with
                  | none => rw [hC] at hAs; exact hWk hAs
                  | some _ =>
                    rw [hC] at hAs; dsimp only at hAs
                    by_cases hSC : (wake (W.incident i) W.weight s0).phase = .searching
                    · rw [ite_eq_left hSC] at hAs; exact hWk hAs
                    · rw [ite_eq_right hSC] at hAs; exact hWk hAs
                · rw [ite_eq_right hLtC] at hAs
                  by_cases hBasC : (wake (W.incident i) W.weight s0).status q = .basic
                  · rw [ite_eq_left hBasC] at hAs; exact hWk hAs
                  · rw [ite_eq_right hBasC] at hAs; exact hWk hAs
              | test lT fT =>
                unfold dispatch receiveTest at hAs; dsimp only at hAs
                by_cases hLtT : lT > (wake (W.incident i) W.weight s0).level
                · rw [ite_eq_left hLtT] at hAs; exact hWk hAs
                · rw [ite_eq_right hLtT] at hAs
                  by_cases hNeC : fT ≠ (wake (W.incident i) W.weight s0).core
                  · rw [ite_eq_left hNeC] at hAs; exact hWk hAs
                  · rw [ite_eq_right hNeC] at hAs
                    by_cases hEqSlot : (wake (W.incident i) W.weight s0).testing = some q
                    · rw [ite_eq_left hEqSlot] at hAs
                      exact hPr _ (by unfold rejectBasic; split_ifs <;> exact hWk) hAs
                    · rw [ite_eq_right hEqSlot] at hAs; simp only [emit] at hAs
                      unfold rejectBasic at hAs; split_ifs at hAs <;> exact hWk hAs
              | accept => exact hRel _ (by unfold updateBest; split_ifs <;> exact ih) hAs
              | reject => exact hPr _ (by unfold rejectBasic; split_ifs <;> exact ih) hAs
              | report wR =>
                unfold dispatch receiveReport at hAs; dsimp only at hAs
                by_cases hNP : s0.parent ≠ some q
                · rw [ite_eq_left hNP] at hAs
                  exact hRel _ (by unfold updateBest; split_ifs <;> exact ih) hAs
                · rw [ite_eq_right hNP] at hAs
                  by_cases hST : s0.phase = .searching
                  · rw [ite_eq_left hST] at hAs; exact ih hAs
                  · rw [ite_eq_right hST] at hAs
                    by_cases hImpR : improves s0.bestWeight wR = true
                    · rw [ite_eq_left hImpR] at hAs; exact hFol s0 ih hAs
                    · rw [ite_eq_right hImpR] at hAs
                      by_cases hHaltR : wR = none ∧ s0.bestWeight = none
                      · rw [ite_eq_left hHaltR] at hAs; cases hAs
                      · rw [ite_eq_right hHaltR] at hAs; exact ih hAs
              | changeRoot => unfold dispatch at hAs; dsimp only at hAs; exact hFol s0 ih hAs
    -- Helper: when `noRecv` holds for `≥ n`, any inbox item at `k ≥ n` was already in `inbox(n, i)`.
    have hInbSubN : ∀ k ≥ n, ∀ x, x ∈ (r.stateAt k (.inl i)).inbox → x ∈ (r.stateAt n (.inl i)).inbox := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _ h; exact h
      | succ m' hm' ih =>
        intro x hx
        cases hEvM : r.events.get? m' with
        | none => exact ih x (by simpa [Path.stateAt, hEvM] using hx)
        | some ap =>
          rcases ap with ⟨actM, uM⟩
          have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
          rw [hPM] at hx
          have hPart := (fair.1.2 m' actM uM hEvM).2 (.inl i)
          unfold Participates at hPart; split at hPart
          · exact ih x (hPart ▸ hx)
          · cases actM with
            | send e' m'p => exact (noSend m' hm' e' m'p uM hEvM).elim
            | receive e' m'p => exact (noRecv m' hm' e' m'p uM hEvM).elim
            | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hx; exact ih x hx
            | respond _ x' => exact x'.elim
            | invoke _ x' =>
              cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq] at hx
              unfold wakeInput wake at hx
              by_cases hStp : (r.stateAt m' (.inl i)).stopped = true
              · simp only [hStp, ↓reduceIte] at hx; exact ih x hx
              · simp only [hStp] at hx
                by_cases hAsM : (r.stateAt m' (.inl i)).phase = .asleep
                · simp only [hAsM, ↓reduceIte] at hx
                  cases hLst : least W.weight (W.incident i) with
                  | none => rw [hLst] at hx; exact ih x hx
                  | some _ => rw [hLst] at hx; simp only [emit, select] at hx; exact ih x hx
                · simp only [hAsM, ↓reduceIte] at hx; exact ih x hx
            | internal y x' =>
              cases x'
              rcases hPart with ⟨_, _, _, hNeI, _, hEqH⟩
              obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
              have hSh := dispatch_inbox_shape (W.incident i) W.weight {r.stateAt m' (.inl i) with inbox := tl} q pkt
              rw [hEqH] at hx; unfold handle at hx; rw [hInb] at hx
              rcases hSh with h1 | h2
              · rw [h1] at hx; exact ih x (hInb ▸ List.mem_cons_of_mem _ hx)
              · rw [h2, List.mem_append, List.mem_singleton] at hx
                rcases hx with hT | hH
                · exact ih x (hInb ▸ List.mem_cons_of_mem _ hT)
                · exact ih x (hInb ▸ hH ▸ List.mem_cons_self ..)
    have hAwakeN : (r.stateAt n (.inl i)).phase ≠ .asleep := by
      obtain ⟨k, hkAw⟩ := woken i
      by_cases hkn : k ≤ n
      · exact hAwakePersists hkn hkAw
      · intro hAsN
        have hFirst : ∃ j, n ≤ j ∧ j < k ∧ (r.stateAt j (.inl i)).phase = .asleep ∧
            (r.stateAt (j + 1) (.inl i)).phase ≠ .asleep := by
          have hWalk : ∀ t, n ≤ t → t ≤ k → (r.stateAt t (.inl i)).phase ≠ .asleep →
              ∃ j, n ≤ j ∧ j < t ∧ (r.stateAt j (.inl i)).phase = .asleep ∧
                (r.stateAt (j + 1) (.inl i)).phase ≠ .asleep := by
            intro t ht1 ht2 hAwT
            induction t, ht1 using Nat.le_induction with
            | base => exact (hAwT hAsN).elim
            | succ m' hm' ih =>
              by_cases hAsM : (r.stateAt m' (.inl i)).phase = .asleep
              · exact ⟨m', hm', Nat.lt_succ_self m', hAsM, hAwT⟩
              · obtain ⟨j, h1, h2, h3, h4⟩ := ih (by omega) hAsM
                exact ⟨j, h1, h2.trans (Nat.lt_succ_self m'), h3, h4⟩
          exact hWalk k (by omega) le_rfl hkAw
        obtain ⟨j, hnj, hjk, hAsJ, hAwJ1⟩ := hFirst
        have hIncNe : W.incident i ≠ [] := by
          intro hNil
          have hMem := (W.incident_exact i e).mpr hSrcEqI
          rw [hNil] at hMem; cases hMem
        obtain ⟨p0, hLeast⟩ : ∃ p0, least W.weight (W.incident i) = some p0 := by
          cases hL : least W.weight (W.incident i) with
          | none =>
            exfalso
            cases hInc : W.incident i with
            | nil => exact hIncNe hInc
            | cons hd tl => rw [hInc] at hL; unfold least at hL; cases hLt : least W.weight tl <;> rw [hLt] at hL <;> cases hL
          | some p0 => exact ⟨p0, rfl⟩
        have hOutJ1 : (p0, Packet.connect 0) ∈ (r.stateAt (j + 1) (.inl i)).outbox := by
          cases hEvJ : r.events.get? j with
          | none => simp only [Path.stateAt, hEvJ] at hAwJ1; exact (hAwJ1 hAsJ).elim
          | some ap =>
            rcases ap with ⟨actJ, uJ⟩
            have hPJ : r.stateAt (j + 1) = uJ := by simp only [Path.stateAt, hEvJ]
            rw [hPJ] at hAwJ1 ⊢
            have hPart := (fair.1.2 j actJ uJ hEvJ).2 (.inl i)
            unfold Participates at hPart; split at hPart
            · rw [hPart] at hAwJ1; exact (hAwJ1 hAsJ).elim
            · cases actJ with
              | send e' m' => exact (noSend j hnj e' m' uJ hEvJ).elim
              | receive e' m' => exact (noRecv j hnj e' m' uJ hEvJ).elim
              | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hAwJ1; exact (hAwJ1 hAsJ).elim
              | respond _ x' => exact x'.elim
              | invoke y x' =>
                cases x'; rcases hPart with ⟨_, hEq⟩; rw [hEq]
                unfold wakeInput wake
                simp [live j i, hAsJ, hLeast, emit, select]
              | internal y x' =>
                cases x'
                rcases hPart with ⟨_, _, _, hNeI, _, hEqH⟩
                obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
                rw [hEqH]; unfold handle; rw [hInb]
                let s0 : State Port := {r.stateAt j (.inl i) with inbox := tl}
                have hWkOut : (p0, Packet.connect 0) ∈ (wake (W.incident i) W.weight s0).outbox := by
                  unfold wake; simp [s0, hAsJ, hLeast, emit, select]
                cases pkt with
                | initiate l0 f0 m0 =>
                  exfalso
                  have hInbN := hInbSubN j hnj (q, .initiate l0 f0 m0) (hInb ▸ List.mem_cons_self ..)
                  have hD := allDef i q (.initiate l0 f0 m0) hInbN; simp [DeferredAt] at hD
                | connect lC =>
                  unfold dispatch receiveConnect; dsimp only
                  by_cases hLtC : lC < (wake (W.incident i) W.weight s0).level
                  · rw [ite_eq_left hLtC]
                    cases (wake (W.incident i) W.weight s0).core with
                    | none => exact hWkOut
                    | some _ => dsimp only; split_ifs <;> exact List.mem_append_left _ hWkOut
                  · rw [ite_eq_right hLtC]
                    by_cases hBasC : (wake (W.incident i) W.weight s0).status q = .basic
                    · rw [ite_eq_left hBasC]; exact hWkOut
                    · rw [ite_eq_right hBasC]; exact List.mem_append_left _ hWkOut
                | test lT fT =>
                  unfold dispatch receiveTest; dsimp only
                  by_cases hLtT : lT > (wake (W.incident i) W.weight s0).level
                  · rw [ite_eq_left hLtT]; exact hWkOut
                  · rw [ite_eq_right hLtT]
                    by_cases hNeC : fT ≠ (wake (W.incident i) W.weight s0).core
                    · rw [ite_eq_left hNeC]; exact List.mem_append_left _ hWkOut
                    · rw [ite_eq_right hNeC]
                      have hRj : (p0, Packet.connect 0) ∈ (rejectBasic (wake (W.incident i) W.weight s0) q).outbox := by
                        unfold rejectBasic; split_ifs <;> exact hWkOut
                      by_cases hEqSlot : (wake (W.incident i) W.weight s0).testing = some q
                      · rw [ite_eq_left hEqSlot]
                        unfold probe; cases least W.weight _ with
                        | none =>
                          unfold relayReport; split_ifs
                          · cases (rejectBasic (wake (W.incident i) W.weight s0) q).parent with
                            | none => exact hRj
                            | some _ => exact List.mem_append_left _ hRj
                          · exact hRj
                        | some _ => exact List.mem_append_left _ hRj
                      · rw [ite_eq_right hEqSlot]; exact List.mem_append_left _ hRj
                | accept | reject | report _ | changeRoot =>
                  exfalso
                  have hInbN := hInbSubN j hnj (q, _) (hInb ▸ List.mem_cons_self ..)
                  have hD := allDef i q _ hInbN; simp [DeferredAt, hAsN] at hD
        -- `(p0, .connect 0) ∈ outbox(j + 1, i)` contradicts `fair_physically_quiet_wire_and_outbox_empty` at `j + 1`!
        have hOutE := (fair_physically_quiet_wire_and_outbox_empty fair
          (fun m (hm : j + 1 ≤ m) => noRecv m (by omega)) (fun m (hm : j + 1 ≤ m) => noSend m (by omega))
          (fun t _ y => live t y)).2 i
        rw [hOutE] at hOutJ1; cases hOutJ1
    -- Since `phase(n, i) ≠ .asleep` and `W.incident i ≠ []`, `i` woke up at some `j < n` and marked `least` as `.branch`!
    have hIncNe : W.incident i ≠ [] := by
      intro hNil; have hMem := (W.incident_exact i e).mpr hSrcEqI; rw [hNil] at hMem; cases hMem
    obtain ⟨p0, hLeast⟩ : ∃ p0, least W.weight (W.incident i) = some p0 := by
      cases hL : least W.weight (W.incident i) with
      | none =>
        exfalso
        cases hInc : W.incident i with
        | nil => exact hIncNe hInc
        | cons hd tl => rw [hInc] at hL; unfold least at hL; cases hLt : least W.weight tl <;> rw [hLt] at hL <;> cases hL
      | some p0 => exact ⟨p0, rfl⟩
    have hBrN : ∃ p, p ∈ W.incident i ∧ HasBranch (r.stateAt n) i p := by
      -- Find the first step `j < n` where `i` transitions from `.asleep` to `≠ .asleep`!
      have hAs0 : (r.stateAt 0 (.inl i)).phase = .asleep := by
        change (r.start (.inl i)).phase = .asleep; rw [fair.1.1 (.inl i)]; rfl
      have hWalk : ∀ t ≤ n, (r.stateAt t (.inl i)).phase ≠ .asleep →
          ∃ p, p ∈ W.incident i ∧ HasBranch (r.stateAt t) i p := by
        intro t ht hAwT
        induction t with
        | zero => exact (hAwT hAs0).elim
        | succ m' ih =>
          by_cases hAsM : (r.stateAt m' (.inl i)).phase = .asleep
          · cases hEvM : r.events.get? m' with
            | none => simp only [Path.stateAt, hEvM] at hAwT; exact (hAwT hAsM).elim
            | some ap =>
              rcases ap with ⟨actM, uM⟩
              have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
              rw [hPM] at hAwT ⊢
              have hPart := (fair.1.2 m' actM uM hEvM).2 (.inl i)
              unfold Participates at hPart; split at hPart
              · rw [hPart] at hAwT; exact (hAwT hAsM).elim
              · cases actM with
                | send _ _ => rcases hPart with ⟨_, _, _, _, hEq⟩; rw [hEq] at hAwT; exact (hAwT hAsM).elim
                | receive _ _ | stop _ => rcases hPart with ⟨_, hEq⟩; rw [hEq] at hAwT; exact (hAwT hAsM).elim
                | respond _ x' => exact x'.elim
                | invoke _ x' =>
                  cases x'; rcases hPart with ⟨_, hEq⟩
                  refine ⟨p0, (least_spec W.weight hLeast).1, ?_⟩
                  unfold HasBranch; rw [hEq]; unfold wakeInput wake
                  simp [live m' i, hAsM, hLeast, emit, select]
                | internal y x' =>
                  cases x'
                  rcases hPart with ⟨hEqY, _, _, hNeI, _, hEqH⟩
                  subst y
                  obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNeI
                  let s0 : State Port := {r.stateAt m' (.inl i) with inbox := tl}
                  have hWkBr : (wake (W.incident i) W.weight s0).status p0 = .branch := by
                    unfold wake; simp [s0, hAsM, hLeast, emit, select]
                  cases pkt with
                  | initiate l0 f0 m0 =>
                    -- `Initiate` on `q` means `q` was already in `CompletedJoinGraph` (`completedInitiate`), contradicting `hCompZero`!
                    exfalso
                    obtain ⟨d0, _, _, _, hOcc0, hRecv0⟩ := inbox_head_occurrence_has_delivery W.toLinks fair.1 hInb
                    obtain ⟨a0, _, t0, hSend0, _⟩ := receive_has_wire_occurrence fair.1 hRecv0
                    have hAdj0 := (wave_boundary_certificate_global fair.1 minimum distinct onePort a0).ext.boundary.completedInitiate
                      (W.reverse q) l0 f0 m0 t0 hSend0
                    obtain ⟨_, _, _, hTgtQ⟩ :=
                      inbox_occurrence_label_is_delivery W.toLinks (hOcc0 ▸ List.mem_cons_self ..)
                    rw [hTgtQ] at hAdj0
                    have hPos := hAdjPosRank (completed_join_graph_mono W (by omega) hAdj0.symm)
                    omega
                  | connect lC =>
                    refine ⟨p0, (least_spec W.weight hLeast).1, ?_⟩
                    unfold HasBranch; rw [hEqH]; unfold handle; rw [hInb]
                    unfold dispatch receiveConnect; dsimp only
                    by_cases hLtC : lC < (wake (W.incident i) W.weight s0).level
                    · rw [ite_eq_left hLtC]
                      cases (wake (W.incident i) W.weight s0).core with
                      | none =>
                        unfold select
                        by_cases hEq : p0 = q
                        · subst hEq; simp
                        · simp only [Function.update_of_ne hEq]; exact hWkBr
                      | some _ =>
                        dsimp only; split_ifs
                        · unfold emit select; by_cases hEq : p0 = q
                          · subst hEq; simp
                          · simp only [Function.update_of_ne hEq]; exact hWkBr
                        · unfold emit select; by_cases hEq : p0 = q
                          · subst hEq; simp
                          · simp only [Function.update_of_ne hEq]; exact hWkBr
                    · rw [ite_eq_right hLtC]
                      by_cases hBasC : (wake (W.incident i) W.weight s0).status q = .basic
                      · rw [ite_eq_left hBasC]; exact hWkBr
                      · rw [ite_eq_right hBasC]; exact hWkBr
                  | test lT fT =>
                    refine ⟨p0, (least_spec W.weight hLeast).1, ?_⟩
                    have hRj : (rejectBasic (wake (W.incident i) W.weight s0) q).status p0 = .branch := by
                      unfold rejectBasic; split_ifs with h1
                      · by_cases hEq : p0 = q
                        · subst hEq; rw [hWkBr] at h1; cases h1
                        · simp [hEq, hWkBr]
                      · exact hWkBr
                    unfold HasBranch; rw [hEqH]; unfold handle; rw [hInb]
                    unfold dispatch receiveTest; dsimp only
                    by_cases hLtT : lT > (wake (W.incident i) W.weight s0).level
                    · rw [ite_eq_left hLtT]; exact hWkBr
                    · rw [ite_eq_right hLtT]
                      by_cases hNeC : fT ≠ (wake (W.incident i) W.weight s0).core
                      · rw [ite_eq_left hNeC]; exact hWkBr
                      · rw [ite_eq_right hNeC]
                        by_cases hEqSlot : (wake (W.incident i) W.weight s0).testing = some q
                        · rw [ite_eq_left hEqSlot]
                          unfold probe; cases least W.weight _ with
                          | none => unfold relayReport; split_ifs <;> (try cases (rejectBasic (wake (W.incident i) W.weight s0) q).parent) <;> exact hRj
                          | some _ => exact hRj
                        · rw [ite_eq_right hEqSlot]; exact hRj
                  | accept | reject =>
                    exfalso
                    have hSrcQ : W.source q = i := by
                      obtain ⟨d_p, _, _, _, hOccP, _⟩ := inbox_head_occurrence_has_delivery W.toLinks fair.1 hInb
                      obtain ⟨_, _, _, hTgtP⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccP ▸ List.mem_cons_self ..)
                      rwa [W.target_reverse] at hTgtP
                    have hSlot : (r.stateAt m' (.inl i)).testing = some q := by
                      have hCnt := (wave_boundary_certificate_global fair.1 minimum distinct onePort m').ext.boundary.counts q
                      rw [hSrcQ] at hCnt
                      have hPos : 0 < probeMessages W.toLinks (r.stateAt m') q := by
                        unfold probeMessages; apply Nat.add_pos_left; apply Nat.add_pos_right
                        exact (buffered_count_positive W.toLinks fair.1 m' (hInb ▸ List.mem_cons_self ..) testReply rfl).2
                      split_ifs at hCnt with hEq
                      · exact hEq
                      · omega
                    have hS := wave_boundary_testing_some_implies_searching fair.1 minimum distinct onePort m' i (by rw [hSlot]; simp)
                    rw [hAsM] at hS; cases hS
                  | report wR =>
                    exfalso
                    by_cases hNP : (r.stateAt m' (.inl i)).parent ≠ some q
                    · have hDeb : ChildReportDebit r i m' := ⟨q, wR, uM, tl, hEvM, hInb, hNP⟩
                      have hPos := wave_boundary_positive_reportsDue_global fair.1 minimum distinct onePort m' i hDeb
                      have hZero := wave_boundary_nonsearching_reportsDue_zero fair.1 minimum distinct onePort m' i (by rw [hAsM]; decide)
                      omega
                    · have hNP' : (r.stateAt m' (.inl i)).parent = some q := Classical.not_not.mp hNP
                      obtain ⟨j_p, hj_p, u_p, l_p, f_p, m_p, tl_p, hEvP, hHdP⟩ := parent_port_has_earlier_initiate fair.1 m' hNP'
                      have hPostP : r.stateAt (j_p + 1) = u_p := by simp only [Path.stateAt, hEvP]
                      have hAwP1 : (r.stateAt (j_p + 1) (.inl i)).phase ≠ .asleep := by
                        rw [hPostP, service_head_effect fair.1.2 hEvP hHdP]
                        unfold dispatch receiveInitiate; dsimp only
                        cases m_p with
                        | searching =>
                          unfold probe; cases least W.weight _ with
                          | none => unfold relayReport; split_ifs <;> (try cases some q) <;> simp [emit]
                          | some _ => simp [emit]
                        | settled => simp
                      exact hAwakePersists (show j_p + 1 ≤ m' by omega) hAwP1 hAsM
                  | changeRoot =>
                    exfalso; rw [hEqH] at hAwT; unfold handle at hAwT; rw [hInb] at hAwT
                    unfold dispatch followBest at hAwT; dsimp only at hAwT
                    cases hBh : (r.stateAt m' (.inl i)).bestHop with
                    | none => rw [hBh] at hAwT; exact hAwT hAsM
                    | some pB => rw [hBh] at hAwT; dsimp only at hAwT; split_ifs at hAwT <;> simp [emit, select, hAsM] at hAwT
          · obtain ⟨p, hMem, hBr⟩ := ih (by omega) hAsM
            exact ⟨p, hMem, branch_persists fair.1.2 (Nat.le_succ m') hBr⟩
      exact hWalk n le_rfl hAwakeN
    obtain ⟨p, hMemP, hBrP⟩ := hBrN
    have hSrcP : W.source p = i := (W.incident_exact i p).mp hMemP
    have hNotReachP : ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) := by
      intro hR
      obtain ⟨w⟩ := hR
      cases w with
      | nil => exact W.graph.ne_of_adj ((W.adjacent_iff ..).2 ⟨p, rfl, rfl⟩) hSrcP
      | @cons _ v _ hAdj _ => exact (Nat.not_lt_zero _ (hCompZero ▸ hAdjPosRank hAdj))
    exact noBranchExit ⟨p, hSrcP.symm ▸ SimpleGraph.Reachable.refl i, hNotReachP, hSrcP.symm ▸ hBrP⟩
  · -- Level > 0 case: Case A (`wave_boundary_quiet_no_searching_in_component`) + Case B (`wave_boundary_quiet_no_all_settled_component`)!
    have hPosL : 0 < (r.stateAt n (.inl i)).level := Nat.pos_of_ne_zero hZeroL
    have hNoSearch := wave_boundary_quiet_no_searching_in_component fair minimum distinct onePort live
      noSend noRecv allDef aligned minLev
    have noHalt : ∀ k ≤ n, ∀ x, (r.stateAt k (.inl x)).phase ≠ .halted := by
      intro k before x halted
      have connected := haltImpliesConnected_global fair.1
        (minimum.1.2.connected.mono minimum.1.1) minimum distinct onePort k x halted
      exact hNotReachTgt ((connected i (W.target e)).mono (completed_join_graph_mono W before))
    exact wave_boundary_quiet_no_all_settled_component fair minimum distinct onePort live
      noSend noRecv allDef aligned noBranchExit noHalt hPosL hNoSearch

/-- Fair GHS executions reach the MST. At positive completed rank the unique
logical core identifies its larger-UID endpoint. This conclusion is about the
completed join graph and does not assert an output event. -/
theorem fair_execution_reaches_mst_and_core_leader_global
    [Fintype Node] [Finite Port] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (uid : Node → Nat) (uidInj : Function.Injective uid) :
    ∃ k, CompletedJoinGraph W r k = T ∧
      ∀ x0, 0 < completedLevels W r k x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r k x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r k x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  rcases fair_alignment_or_connected_global fair networkConnected minimum distinct onePort live woken with
    hAligned | ⟨k, hSpan⟩
  · exact fair_execution_reaches_mst_and_core_leader fair networkConnected distinct onePort live
      (fun k => (wave_boundary_certificate_global fair.1 minimum distinct onePort k).ext.boundary)
      woken hAligned
      (haltImpliesConnected_global fair.1 networkConnected minimum distinct onePort)
      (oneChangeRootPerLevel_global fair.1 minimum distinct onePort)
      (noQuietFrontier_global fair minimum distinct onePort live woken)
      minimum uid uidInj
  · have hIncl : BranchGraph W (r.stateAt k) ≤ T :=
      branch_graph_le_mst_global fair.1 minimum distinct onePort k
    have hEqT : CompletedJoinGraph W r k = T :=
      completed_join_graph_eq_mst_of_spanning fair.1 minimum hIncl hSpan
    refine ⟨k, hEqT, fun x0 hPos => ?_⟩
    exact (spanning_mst_elects_unique_core_leader fair.1 uidInj minimum hIncl hSpan hPos).2


/-- In a nonsingleton connected network, fairness forces an actual process
to halt. A completed tree alone only identifies the logical core. -/
theorem fair_execution_eventually_halts_global
    [Fintype Node] [Nontrivial Node] [Finite Port] [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (uid : Node → Nat) (uidInj : Function.Injective uid) :
    ∃ k i, (r.stateAt k (.inl i)).phase = .halted := by
  classical
  by_contra! noHalt
  have forest k := minimum.1.2.isAcyclic.anti
    (branch_graph_le_mst_global fair.1 minimum distinct onePort k)
  have upper k := (wave_boundary_certificate_global fair.1 minimum distinct onePort k).ext.boundary.upper
  rcases branch_forest_eventual_local_deferrals_or_reciprocal W fair live onePort forest with
    ⟨quiet, notSent, notReceived, _⟩ | ⟨_, p, _, unbounded, _⟩
  · obtain ⟨align, alignedFrom⟩ :=
      fair_alignment_of_no_halt_global fair minimum distinct onePort live woken noHalt
    obtain ⟨spanAt, spanning, _⟩ :=
      fair_execution_reaches_mst_and_core_leader_global fair networkConnected distinct onePort
        live woken minimum uid uidInj
    choose wakeAt awakeAt using woken
    let awakeBound := Finset.univ.sup wakeAt
    let cut := max quiet (max align (max spanAt awakeBound))
    have quietBefore : quiet ≤ cut := le_max_left ..
    have alignBefore : align ≤ cut := (le_max_left ..).trans (le_max_right ..)
    have spanBefore : spanAt ≤ cut :=
      (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
    have wakeBefore (x) : wakeAt x ≤ cut :=
      (Finset.le_sup (f := wakeAt) (Finset.mem_univ x)).trans
        ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have eventuallyDeferred (x) :=
      fair_quiescent_active_inbox_only_deferred (i := x) fair
        (fun k later => notReceived k (quietBefore.trans later))
        (fun k later => notSent k (quietBefore.trans later))
        (fun k _ => live k x)
        (fun k later => awake_persists fair.1 ((wakeBefore x).trans later) (awakeAt x))
        (fun k _ => noHalt k x)
    choose relaxed _ deferredFrom using eventuallyDeferred
    let n := max cut (Finset.univ.sup relaxed)
    have later : cut ≤ n := le_max_left ..
    have noSend k (after : n ≤ k) := notSent k (quietBefore.trans (later.trans after))
    have noRecv k (after : n ≤ k) := notReceived k (quietBefore.trans (later.trans after))
    have allDef x := deferredFrom x n
      ((Finset.le_sup (f := relaxed) (Finset.mem_univ x)).trans (le_max_right ..))
    have aligned := alignedFrom n (alignBefore.trans later)
    have preconnected : (CompletedJoinGraph W r n).Preconnected := by
      intro x y
      have reach : (CompletedJoinGraph W r spanAt).Reachable x y :=
        spanning.symm ▸ minimum.1.2.connected x y
      exact reach.mono (completed_join_graph_mono W (spanBefore.trans later))
    let i : Node := Classical.choice (inferInstance : Nonempty Node)
    have minLev (x) : (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level := by
      rw [aligned i, aligned x, completedLevels_eq_of_reachable W (preconnected i x)]
    have positive : 0 < (r.stateAt n (.inl i)).level :=
      (aligned i).symm ▸ completedLevels_pos_of_preconnected preconnected i
    have noSearching := wave_boundary_quiet_no_searching_in_component fair minimum distinct
      onePort live noSend noRecv allDef aligned minLev
    exact wave_boundary_quiet_no_all_settled_component fair minimum distinct onePort live
      noSend noRecv allDef aligned (by rintro ⟨q, _, outside, _⟩; exact outside (preconnected i _))
      (fun k _ x => noHalt k x) positive noSearching
  · exact not_unbounded_changeRoot_of_one_per_level fair.1 forest upper
      (oneChangeRootPerLevel_global fair.1 minimum distinct onePort) unbounded


end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.IOA.AsyncGHSPositiveSettledWaveEpoch

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `∀ b < a, ExtendedBoundaryCertificate W r b`, every physical `.settled`
`Initiate` send at `k_a < a` on port `e` was staged at some `b_a < k_a` on
`W.source e` where `W.source e` was ALREADY quiet (`testing = none ∧ reportsDue = 0`),
with continuous outbox residence `(b_a, k_a]`, and any strictly earlier physical
`Initiate` send `k_0 < k_a` on `e` must occur strictly before `b_a`. -/
theorem settled_send_staging_sender_quiet
    (run : r.IsExecution (network W.toLinks)) {a e l f k_a v_a}
    (hEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b)
    (hkaLtA : k_a < a)
    (hSentA : r.events.get? k_a = some (.send e (.initiate l f .settled), v_a)) :
    ∃ b_a < k_a, ∃ u_a,
      r.events.get? b_a = some (.internal (W.source e) (), u_a) ∧
      (∀ h, b_a < h → h ≤ k_a →
        (e, Packet.initiate l f .settled) ∈ (r.stateAt h (.inl (W.source e))).outbox) ∧
      (r.stateAt b_a (.inl (W.source e))).testing = none ∧
      (r.stateAt b_a (.inl (W.source e))).reportsDue = 0 ∧
      (∀ k_0 l' f' mode' v_0, k_0 < k_a →
        r.events.get? k_0 = some (.send e (.initiate l' f' mode'), v_0) →
        k_0 < b_a) := by
  obtain ⟨b_a, hbaLt, u_a, evBA, hWin, hCases⟩ := sent_initiate_handler_cases run hSentA
  have hbaLtA : b_a < a := hbaLt.trans hkaLtA
  have hQuietBA : (r.stateAt b_a (.inl (W.source e))).testing = none ∧
      (r.stateAt b_a (.inl (W.source e))).reportsDue = 0 := by
    rcases hCases with ⟨_, p, tail, _, hHeadBA⟩ | ⟨tag, tail, hHeadBA, _, hAbs | hAnn⟩
    · exact (hEarlier b_a hbaLtA).quietWave (W.source e) p l f u_a tail evBA hHeadBA
    · -- Absorption: `mode = .settled` forces `(wake ...).phase ≠ .searching`, hence `phase ≠ .searching` at `b_a`
      have hNotSearchBA : (r.stateAt b_a (.inl (W.source e))).phase ≠ .searching := by
        intro hS
        have hPost : r.stateAt (b_a + 1) = u_a := by simp only [Path.stateAt, evBA]
        have hQueued : (e, Packet.initiate l f .settled) ∈ (u_a (.inl (W.source e))).outbox :=
          hPost ▸ hWin (b_a + 1) (Nat.lt_succ_self b_a) hbaLt
        have hEff := service_head_effect run.2 evBA hHeadBA
        -- Outbox at `b_a` is empty because `evBA` is an internal service
        have hPart : Participates (process W.toLinks (W.source e))
            (r.stateAt b_a (.inl (W.source e))) (.internal (W.source e) ()) (u_a (.inl (W.source e))) :=
          (run.2 b_a _ u_a evBA).2 (.inl (W.source e))
        have hStep : localStep W.toLinks (W.source e)
            (r.stateAt b_a (.inl (W.source e))) (.internal (W.source e) ()) (u_a (.inl (W.source e))) := by
          simpa [Participates, process, PointToPoint.role, PointToPoint.control] using hPart
        obtain ⟨_, _, _, _, hOutEmpty, _⟩ := hStep
        let s : State Port := r.stateAt b_a (.inl (W.source e))
        have hOutEq : (u_a (.inl (W.source e))).outbox =
            (receiveConnect (W.incident (W.source e)) W.weight {s with inbox := tail} e tag).outbox := by
          rw [hEff]; rfl
        rw [hOutEq] at hQueued
        have hWakeId : wake (W.incident (W.source e)) W.weight {s with inbox := tail} =
            {s with inbox := tail} := by
          simp [wake, s, hS]
        have hTagLt : tag < s.level := by
          have h1 := hAbs.1
          change tag < (wake (W.incident (W.source e)) W.weight {s with inbox := tail}).level at h1
          rwa [hWakeId] at h1
        unfold receiveConnect at hQueued
        rw [hWakeId] at hQueued
        dsimp only [] at hQueued
        rw [ite_eq_left hTagLt] at hQueued
        cases hCore : s.core with
        | none =>
          rw [hCore] at hQueued
          simp [select, s, hOutEmpty] at hQueued
        | some c =>
          rw [hCore] at hQueued
          dsimp only [] at hQueued
          rw [ite_eq_left (by simp [s, hS])] at hQueued
          simp [emit, select, s, hOutEmpty] at hQueued
      by_contra hNotQuiet
      have hNQ : (r.stateAt b_a (.inl (W.source e))).testing ≠ none ∨
          0 < (r.stateAt b_a (.inl (W.source e))).reportsDue := by
        by_cases hT : (r.stateAt b_a (.inl (W.source e))).testing = none
        · right
          have hNe0 : (r.stateAt b_a (.inl (W.source e))).reportsDue ≠ 0 :=
            fun h0 => hNotQuiet ⟨hT, h0⟩
          exact Nat.pos_of_ne_zero hNe0
        · exact Or.inl hT
      have hSearchBA := (nonquiet_before_first_interruption_is_searching run
        (fun m hm => (hEarlier m (hm.trans hbaLtA)).quietWave)
        (fun m hm => (hEarlier m (hm.trans hbaLtA)).boundary.counts)
        hNQ).1
      exact hNotSearchBA hSearchBA
    · cases hAnn.2.2.2
  refine ⟨b_a, hbaLt, u_a, evBA, hWin, hQuietBA.1, hQuietBA.2, ?_⟩
  intro k_0 l' f' mode' v_0 hk0Lt hSent0
  by_contra hGe
  have hLe : b_a ≤ k_0 := Nat.le_of_not_gt hGe
  have hInOut : (e, Packet.initiate l f .settled) ∈ (r.stateAt (k_0 + 1) (.inl (W.source e))).outbox :=
    hWin (k_0 + 1) (Nat.lt_succ_of_le hLe) (Nat.succ_le_of_lt hk0Lt)
  have hPost0 : r.stateAt (k_0 + 1) = v_0 := by simp only [Path.stateAt, hSent0]
  rw [hPost0] at hInOut
  exact initiate_send_drains_its_port run hSent0 l f .settled hInOut

/-- While a process remains in `.searching` phase throughout `(s_i, a]`, it
cannot stage a `.report` on any port during `[s_i + 1, a)`. -/
theorem searching_interval_stages_no_report
    (run : r.IsExecution (network W.toLinks)) {i s_i a}
    (hSearch : ∀ h, s_i < h → h ≤ a → (r.stateAt h (.inl i)).phase = .searching)
    {k q w v} (hkLo : s_i < k) (hkHi : k < a)
    (hEv : r.events.get? k = some (.internal i (), v))
    (hQueued : (q, Packet.report w) ∈ (v (.inl i)).outbox) :
    False := by
  have hPost : r.stateAt (k + 1) = v := by simp only [Path.stateAt, hEv]
  have hSearchNext : (v (.inl i)).phase = .searching :=
    hPost ▸ hSearch (k + 1) (hkLo.trans (Nat.lt_succ_self k)) hkHi
  have hPart : Participates (process W.toLinks i) (r.stateAt k (.inl i))
      (.internal i ()) (v (.inl i)) := (run.2 k _ v hEv).2 (.inl i)
  have hStep : localStep W.toLinks i (r.stateAt k (.inl i))
      (.internal i ()) (v (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control] using hPart
  obtain ⟨_, _, _, hNonEmpty, hOutEmpty, hEq⟩ := hStep
  rcases List.exists_cons_of_ne_nil hNonEmpty with ⟨⟨p, pkt⟩, tail, hHead⟩
  let s : State Port := r.stateAt k (.inl i)
  have hEff : v (.inl i) = dispatch (W.incident i) W.weight {s with inbox := tail} p pkt := by
    rw [hEq]; unfold handle; rw [show s.inbox = (p, pkt) :: tail from hHead]
  have hRelaySettled : ∀ (st : State Port),
      (q, Packet.report w) ∉ st.outbox →
      (q, Packet.report w) ∈ (relayReport st).outbox →
      (relayReport st).phase = .settled := by
    intro st hAbsSt hMemSt
    unfold relayReport at hMemSt ⊢
    split at hMemSt
    · rename_i hCond
      rw [ite_eq_left hCond]
      cases hP : st.parent with
      | none => rw [hP] at hMemSt; exact (hAbsSt hMemSt).elim
      | some _ => simp [emit]
    · exact (hAbsSt hMemSt).elim
  have hProbeSettled : ∀ (st : State Port),
      (q, Packet.report w) ∉ st.outbox →
      (q, Packet.report w) ∈ (probe (W.incident i) W.weight st).outbox →
      (probe (W.incident i) W.weight st).phase = .settled := by
    intro st hAbsSt hMemSt
    unfold probe at hMemSt ⊢
    cases hL : least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident i)) with
    | none =>
      rw [hL] at hMemSt
      exact hRelaySettled {st with testing := none} hAbsSt hMemSt
    | some _ =>
      rw [hL] at hMemSt
      simp [emit] at hMemSt
      exact (hAbsSt hMemSt).elim
  have hNoFollow : ∀ (st : State Port),
      (q, Packet.report w) ∉ st.outbox →
      (q, Packet.report w) ∉ (followBest st).outbox := by
    intro st hAbsSt hMemSt
    unfold followBest at hMemSt
    cases hBH : st.bestHop with
    | none => rw [hBH] at hMemSt; exact hAbsSt hMemSt
    | some b =>
      rw [hBH] at hMemSt
      dsimp only [] at hMemSt
      split at hMemSt <;> (simp [emit, select] at hMemSt; exact hAbsSt hMemSt)
  have hSettled : (v (.inl i)).phase = .settled := by
    rw [hEff] at hQueued ⊢
    cases pkt with
    | connect lv =>
      unfold dispatch receiveConnect at hQueued
      dsimp only [] at hQueued
      let wS := wake (W.incident i) W.weight {s with inbox := tail}
      have hNoWake : (q, Packet.report w) ∉ wS.outbox := by
        unfold wS wake; split
        · cases least W.weight (W.incident i) <;> simp [emit, select, s, hOutEmpty]
        · simp [s, hOutEmpty]
      change (q, Packet.report w) ∈ (if lv < wS.level then
        let joined := select wS p
        match wS.core with
        | none => joined
        | some f => if wS.phase = .searching then
            emit {joined with reportsDue := wS.reportsDue + 1} p (.initiate wS.level f .searching)
          else emit joined p (.initiate wS.level f .settled)
        else if wS.status p = .basic then defer wS p (.connect lv)
        else emit wS p (.initiate (wS.level + 1) (W.weight p) .searching)).outbox at hQueued
      split at hQueued
      · dsimp only [] at hQueued
        cases hC : wS.core with
        | none => rw [hC] at hQueued; exact (hNoWake hQueued).elim
        | some _ =>
          rw [hC] at hQueued; dsimp only [] at hQueued
          split at hQueued <;> (simp [emit, select] at hQueued; exact (hNoWake hQueued).elim)
      · split at hQueued
        · exact (hNoWake hQueued).elim
        · simp [emit] at hQueued; exact (hNoWake hQueued).elim
    | initiate lv c md =>
      unfold dispatch receiveInitiate at hQueued ⊢
      dsimp only [] at hQueued ⊢
      have hNoMap : (q, Packet.report w) ∉ s.outbox ++
          List.map (fun e => (e, Packet.initiate lv c md))
            (List.filter (fun e => e != p && s.status e == Status.branch) (W.incident i)) := by
        simp [s, hOutEmpty]
      split at hQueued
      · rename_i hM
        subst hM
        simp only [ite_true] at hQueued ⊢
        exact hProbeSettled _ hNoMap hQueued
      · exact (hNoMap hQueued).elim
    | test lv c =>
      unfold dispatch receiveTest at hQueued ⊢
      dsimp only [] at hQueued ⊢
      let wS := wake (W.incident i) W.weight {s with inbox := tail}
      have hNoWake : (q, Packet.report w) ∉ wS.outbox := by
        unfold wS wake; split
        · cases least W.weight (W.incident i) <;> simp [emit, select, s, hOutEmpty]
        · simp [s, hOutEmpty]
      split at hQueued
      · exact (hNoWake hQueued).elim
      · rename_i hNotGt
        rw [ite_eq_right hNotGt]
        split at hQueued
        · simp [emit] at hQueued; exact (hNoWake hQueued).elim
        · rename_i hSameC
          rw [ite_eq_right hSameC]
          split at hQueued
          · rename_i hCross
            rw [ite_eq_left hCross]
            exact hProbeSettled _ (by unfold rejectBasic; split <;> exact hNoWake) hQueued
          · simp [emit] at hQueued
            have hNoRej : (q, Packet.report w) ∉ (rejectBasic wS p).outbox := by
              unfold rejectBasic; split <;> exact hNoWake
            exact (hNoRej hQueued).elim
    | accept =>
      exact hRelaySettled _ (by unfold updateBest; split <;> simp [s, hOutEmpty]) hQueued
    | reject =>
      exact hProbeSettled _ (by unfold rejectBasic; split <;> simp [s, hOutEmpty]) hQueued
    | report rwVal =>
      unfold dispatch receiveReport at hQueued ⊢
      dsimp only [] at hQueued ⊢
      by_cases hPar : s.parent ≠ some p
      · rw [ite_eq_left hPar] at hQueued ⊢
        exact hRelaySettled _ (by unfold updateBest; split <;> simp [s, hOutEmpty]) hQueued
      · rw [ite_eq_right hPar] at hQueued
        split at hQueued
        · simp [defer, s, hOutEmpty] at hQueued
        · split at hQueued
          · exact (hNoFollow {s with inbox := tail} (by simp [s, hOutEmpty]) hQueued).elim
          · split at hQueued <;> simp [s, hOutEmpty] at hQueued
    | changeRoot =>
      exact (hNoFollow {s with inbox := tail} (by simp [s, hOutEmpty]) hQueued).elim
  rw [hSettled] at hSearchNext
  cases hSearchNext


end DistributedAlgorithms.GHS.Protocol


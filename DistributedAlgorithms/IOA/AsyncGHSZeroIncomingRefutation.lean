import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryMasterV3
import DistributedAlgorithms.IOA.AsyncGHSBasicAcceptQuietTag
import DistributedAlgorithms.IOA.AsyncGHSIncidentRestartHistory
import DistributedAlgorithms.IOA.AsyncGHSInitiateStagingCount
import DistributedAlgorithms.IOA.AsyncGHSInitiateJoinOrder
import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchPaths
import DistributedAlgorithms.IOA.AsyncGHSInboxBarrier
import DistributedAlgorithms.IOA.AsyncGHSWakeAnnouncement
import DistributedAlgorithms.IOA.AsyncGHSCorelessCompletedLinks

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem coreless_before_le (run : r.IsExecution (network W.toLinks)) {i : Node} {a b : Nat}
    (hab : a ≤ b) (hNone : (r.stateAt b (.inl i)).core = none) :
    (r.stateAt a (.inl i)).core = none := by
  by_contra hSome
  exact core_present_persists run hab hSome hNone

private theorem installation_origin_payload_eq
    (run : r.IsExecution (network W.toLinks)) {j i p l f mode tail}
    (orig : InstallationOrigin W.toLinks r j)
    (hWire : orig.wire = W.reverse p)
    (hHead : (r.stateAt j (.inl i)).inbox = (p, .initiate l f mode) :: tail) :
    orig.level = l ∧ orig.core = f ∧ orig.mode = mode := by
  have hpSrc : W.source p = i :=
    (inbox_packet_has_receive run j (hHead ▸ List.mem_cons_self ..)).1
  have hTgt : W.target orig.wire = i := by rw [hWire, W.target_reverse, hpSrc]
  have hMap := inbox_occurrences_erase W.toLinks run i j
  have hOcc := orig.head
  rw [hTgt] at hOcc
  rw [hOcc] at hMap
  simp only [List.map_cons] at hMap
  rw [hHead] at hMap
  have hFirst := (List.cons.inj hMap).1
  have hPkt := congrArg Prod.snd hFirst
  cases hPkt
  exact ⟨rfl, rfl, rfl⟩

private theorem installation_origin_sent_lt
    (run : r.IsExecution (network W.toLinks)) {j}
    (orig : InstallationOrigin W.toLinks r j) :
    orig.sentAt < j := by
  obtain ⟨a, haLt, u, hSent, hOrd⟩ := receive_has_wire_occurrence run orig.delivered
  have hEq := wire_occurrence_send_unique orig.sent hSent orig.ordinal hOrd
  have hSD : orig.sentAt < orig.deliveredAt := hEq ▸ haLt
  have hDJ : orig.deliveredAt < j :=
    (inbox_occurrence_label_is_delivery W.toLinks (orig.head ▸ List.mem_cons_self ..)).1
  exact hSD.trans hDJ

/-- Extracts the base `SettledAbsorption` hop of any physical `.settled`
`Initiate` send, retaining BOTH the exact `InstallationOrigin` link on the
first relay (if any) and the continuous outbox window `(stage, sendAt0]` from
`abs.service` to the base-hop send `sendAt0`. -/
private theorem settled_send_window_base_hop
    (run : r.IsExecution (network W.toLinks)) (sendAt : Nat)
    {e l f t} (sent : r.events.get? sendAt = some (.send e (.initiate l f .settled), t)) :
    (∃ stage < sendAt, Nonempty (SettledAbsorption W.toLinks r e stage l f) ∧
      ∀ h, stage < h → h ≤ sendAt →
        (e, Packet.initiate l f .settled) ∈ (r.stateAt h (.inl (W.source e))).outbox) ∨
    (∃ root sendAt0 stage b1 e1 u1 tail1 v0,
      stage < sendAt0 ∧ sendAt0 < b1 ∧ b1 < sendAt ∧
      e1 ≠ W.reverse root ∧
      HasBranch (r.stateAt b1) (W.target root) e1 ∧
      r.events.get? b1 = some (.internal (W.target root) (), u1) ∧
      (r.stateAt b1 (.inl (W.target root))).inbox = (W.reverse root, .initiate l f .settled) :: tail1 ∧
      r.events.get? sendAt0 = some (.send root (.initiate l f .settled), v0) ∧
      (∃ orig : InstallationOrigin W.toLinks r b1, orig.wire = root ∧ orig.sentAt = sendAt0) ∧
      Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      ∀ h, stage < h → h ≤ sendAt0 →
        (root, Packet.initiate l f .settled) ∈ (r.stateAt h (.inl (W.source root))).outbox) := by
  induction sendAt using Nat.strong_induction_on generalizing e t with
  | ind sendAt ih =>
    obtain ⟨j, hjs, aAct, u, evJ, hAbsent, hWindow⟩ :=
      staged_packet_has_stable_window run sendAt (sent_packet_in_outbox run sent)
    have hPost : r.stateAt (j + 1) = u := by simp only [Path.stateAt, evJ]
    have hQueued : (e, Packet.initiate l f .settled) ∈ (u (.inl (W.source e))).outbox :=
      hPost ▸ (hWindow (j + 1) (Nat.lt_succ_self j) hjs).1
    have hPart : Participates (process W.toLinks (W.source e))
        (r.stateAt j (.inl (W.source e))) aAct (u (.inl (W.source e))) :=
      (run.2 j aAct u evJ).2 (.inl (W.source e))
    unfold Participates at hPart
    split at hPart
    · exact (hAbsent (hPart ▸ hQueued)).elim
    · have hMove : localStep W.toLinks (W.source e)
          (r.stateAt j (.inl (W.source e))) aAct (u (.inl (W.source e))) := hPart
      rcases local_outbox_origin
          (cause := fun cur p pkt =>
            ∃ mode', mode' = .settled ∧
              InitiateOrigin (W.incident (W.source e)) W.weight cur p pkt e l f mode')
          (fun _ h => wake_no_initiate h)
          (fun _ _ _ h => (dispatch_initiate_origin h).imp_right (fun hc => ⟨.settled, rfl, hc⟩))
          hMove hQueued with hPrev | ⟨p, pkt, tail, rfl, hHead, mode', hModeEq, hCause⟩
      · exact (hAbsent hPrev).elim
      · cases hCause with
        | forward _ hBranch hDiff =>
          subst hModeEq
          obtain ⟨orig, hOrigWire⟩ := installation_has_origin_on_input_wire run evJ hHead
          obtain ⟨hl, hf, hm⟩ := installation_origin_payload_eq run orig hOrigWire hHead
          have hOrigSent : r.events.get? orig.sentAt =
              some (.send (W.reverse p) (.initiate l f .settled), orig.sentState) := by
            have h1 := orig.sent
            rwa [hOrigWire, hl, hf, hm] at h1
          have hOrigLt : orig.sentAt < j := installation_origin_sent_lt run orig
          have hTarget : W.target (W.reverse p) = W.source e := by
            rw [W.target_reverse]
            exact (inbox_packet_has_receive run j (hHead ▸ List.mem_cons_self ..)).1
          rcases ih orig.sentAt (hOrigLt.trans hjs) hOrigSent with
            ⟨stage, hStageLt, abs, hWin0⟩ |
            ⟨root, sendAt0, stage, b1, e1, u1, tail1, v0, h1, h2, h3, h4, h5, h6, h7, h8, h9, abs, hWin0⟩
          · refine Or.inr ⟨W.reverse p, orig.sentAt, stage, j, e, u, tail, orig.sentState,
              hStageLt, hOrigLt, hjs, ?_, ?_, ?_, ?_, hOrigSent, ⟨orig, hOrigWire, rfl⟩, abs, hWin0⟩
            · rw [W.reverse_reverse]; exact hDiff
            · rwa [hTarget]
            · rwa [hTarget]
            · rwa [hTarget, W.reverse_reverse]
          · exact Or.inr ⟨root, sendAt0, stage, b1, e1, u1, tail1, v0,
              h1, h2, h3.trans (hOrigLt.trans hjs), h4, h5, h6, h7, h8, h9, abs, hWin0⟩
        | absorb hLower hCore =>
          have hNoSearch : (wake (W.incident (W.source e)) W.weight
              {r.stateAt j (.inl (W.source e)) with inbox := tail}).phase ≠ .searching := by
            intro hS
            rw [ite_eq_left hS] at hModeEq
            cases hModeEq
          obtain ⟨_, kC, hBeforeC, vC, hConn, hLevC, hBrC⟩ :=
            inbox_connect_has_level_witness run (hHead ▸ List.mem_cons_self ..)
          exact Or.inl ⟨j, hjs,
            ⟨⟨_, kC, vC, u, tail, hBeforeC, hConn, hLevC, hBrC, evJ, hHead, hLower, rfl, hCore, hNoSearch⟩⟩,
            fun h h1 h2 => (hWindow h h1 h2).1⟩
        | announce =>
          cases hModeEq

/-- For a level-0 `SettledAbsorption` on `root` whose sender `W.target root` is
still coreless at `m ≥ abs.connectSend`, ANY physical `Initiate` sent on
`W.reverse root` must occur strictly AFTER `abs.connectSend`. -/
private theorem zero_incoming_connect_send_lt_initiate_send
    (run : r.IsExecution (network W.toLinks))
    {root stage l f m a0 l' f' mode' v0}
    (abs : SettledAbsorption W.toLinks r root stage l f)
    (hZero : abs.incomingLevel = 0)
    (hConnLeM : abs.connectSend ≤ m)
    (hCoreNoneM : (r.stateAt m (.inl (W.target root))).core = none)
    (hSent0 : r.events.get? a0 = some (.send (W.reverse root) (.initiate l' f' mode'), v0)) :
    abs.connectSend < a0 := by
  by_contra hNotLt
  have hLe : a0 ≤ abs.connectSend := Nat.le_of_not_gt hNotLt
  have hLt : a0 < abs.connectSend := by
    rcases Nat.lt_or_eq_of_le hLe with h | rfl
    · exact h
    · rw [abs.connect] at hSent0
      cases hSent0
  have hCoreNoneAt : ∀ k ≤ abs.connectSend, (r.stateAt k (.inl (W.target root))).core = none :=
    fun k hk => coreless_before_le run (hk.trans hConnLeM) hCoreNoneM
  obtain ⟨j, hja0, uJ, evJ, _, hCases⟩ := sent_initiate_handler_cases run hSent0
  rw [W.source_reverse] at evJ hCases
  have hCoreJ : (r.stateAt j (.inl (W.target root))).core = none :=
    hCoreNoneAt j (hja0.trans hLt).le
  have hLevJ : (r.stateAt j (.inl (W.target root))).level = 0 :=
    coreless_level_invariant.stateAt run j (W.target root) hCoreJ
  rcases hCases with ⟨_, p, tail, _, hHeadJ⟩ | ⟨tag, tail, hHeadJ, hComp, hAbsOrAnn⟩
  · have hEff := service_head_effect run.2 evJ hHeadJ
    have hPost : r.stateAt (j + 1) = uJ := by simp only [Path.stateAt, evJ]
    have hCoreNext : (r.stateAt (j + 1) (.inl (W.target root))).core = some f' := by
      rw [hPost, hEff]
      simp only [dispatch, receiveInitiate]
      split
      · unfold probe
        cases least W.weight (List.filter (fun e => (r.stateAt j (.inl (W.target root))).status e == Status.basic)
          (W.incident (W.target root))) with
        | none => simp only [relayReport, emit]; split <;> rfl
        | some _ => rfl
      · rfl
    have hNoneNext := hCoreNoneAt (j + 1) (Nat.succ_le_of_lt (hja0.trans hLt))
    rw [hNoneNext] at hCoreNext
    cases hCoreNext
  · have hWakeLev : (wake (W.incident (W.target root)) W.weight
        {r.stateAt j (.inl (W.target root)) with inbox := tail}).level = 0 := by
      have h0 := wake_keeps_level_of_sleep_zero (ports := W.incident (W.target root))
        (w := W.weight) (s := {r.stateAt j (.inl (W.target root)) with inbox := tail})
        (fun _ => hLevJ)
      exact h0.trans hLevJ
    rcases hAbsOrAnn with ⟨hTagLt, _⟩ | ⟨_, hLevSucc, _, _⟩
    · rw [hWakeLev] at hTagLt
      exact Nat.not_lt_zero _ hTagLt
    · have hNotBasic : (wake (W.incident (W.target root)) W.weight
          {r.stateAt j (.inl (W.target root)) with inbox := tail}).status (W.reverse root) ≠ .basic := by
        rcases hComp with hLt' | hNB
        · rw [hWakeLev] at hLt'; exact (Nat.not_lt_zero _ hLt').elim
        · exact hNB
      have hAnn : CoreAnnouncementAt W.toLinks r (W.reverse root) j 1 := by
        refine ⟨tag, tail, uJ, ?_, ?_, ?_, ?_, ?_⟩
        · rwa [W.source_reverse]
        · rwa [W.source_reverse]
        · rwa [W.source_reverse]
        · rw [W.source_reverse, hWakeLev]; exact Nat.zero_le _
        · rw [W.source_reverse, hWakeLev]
      have hConn0 : r.events.get? abs.connectSend =
          some (.send (W.reverse root) (.connect 0), abs.afterConnectSend) := by
        simpa only [hZero] using abs.connect
      obtain ⟨qAbs, hqAbsLt, actAbs, uAbs, evAbs, hAbsAbsent, hAbsWin⟩ :=
        sent_connect_has_staging_snapshot run hConn0
      have hPostAbs : r.stateAt (qAbs + 1) = uAbs := by simp only [Path.stateAt, evAbs]
      have hAbsQueued : (W.reverse root, Packet.connect 0) ∈ (uAbs (.inl (W.target root))).outbox := by
        have h1 := (hAbsWin (qAbs + 1) (Nat.lt_succ_self qAbs) hqAbsLt).1
        rwa [hPostAbs, W.source_reverse] at h1
      have hUnmarkedQ : ¬ HasBranch (r.stateAt qAbs) (W.target root) (W.reverse root) := by
        have h1 := connect_generation_requires_unselected run evAbs hAbsAbsent (by rwa [W.source_reverse])
        rwa [W.source_reverse] at h1
      rcases Nat.lt_trichotomy j qAbs with hJq | rfl | hQj
      · have hPostJ : r.stateAt (j + 1) = uJ := by simp only [Path.stateAt, evJ]
        have hEff := service_head_effect run.2 evJ hHeadJ
        have hNotRej : (r.stateAt (j + 1) (.inl (W.target root))).status (W.reverse root) ≠ .rejected :=
          coreless_port_not_rejected run (j + 1) (W.target root)
            (hCoreNoneAt (j + 1) (Nat.succ_le_of_lt (hja0.trans hLt))) (W.reverse root)
        have hBrJ1 : HasBranch (r.stateAt (j + 1)) (W.target root) (W.reverse root) := by
          have hStEq : (r.stateAt (j + 1) (.inl (W.target root))).status (W.reverse root) = .branch := by
            have hSub := hEff
            rw [← hPostJ] at hSub
            have hS : (r.stateAt (j + 1) (.inl (W.target root))).status (W.reverse root) ≠ .basic := by
              rw [hSub]
              change (dispatch (W.incident (W.target root)) W.weight
                {r.stateAt j (.inl (W.target root)) with inbox := tail} (W.reverse root) (.connect tag)).status
                  (W.reverse root) ≠ .basic
              unfold dispatch receiveConnect
              dsimp only []
              rw [ite_eq_right (by rw [hWakeLev]; exact Nat.not_lt_zero tag)]
              split
              · exact (hNotBasic ‹_›).elim
              · simpa [emit] using hNotBasic
            cases hSt : (r.stateAt (j + 1) (.inl (W.target root))).status (W.reverse root) with
            | basic => exact (hS hSt).elim
            | branch => rfl
            | rejected => exact (hNotRej hSt).elim
          exact hStEq
        exact hUnmarkedQ (branch_persists run.2 (Nat.succ_le_of_lt hJq) hBrJ1)
      · have hAsleep : (r.stateAt j (.inl (W.target root))).phase = .asleep := by
          by_contra hAwake
          have hWakeId : wake (W.incident (W.target root)) W.weight
              {r.stateAt j (.inl (W.target root)) with inbox := tail} =
              {r.stateAt j (.inl (W.target root)) with inbox := tail} := by
            simp [wake, hAwake]
          rw [hWakeId] at hNotBasic
          have hNotRej := coreless_port_not_rejected run j (W.target root) hCoreJ (W.reverse root)
          cases hSt : (r.stateAt j (.inl (W.target root))).status (W.reverse root) with
          | basic => exact hNotBasic hSt
          | branch => exact hUnmarkedQ hSt
          | rejected => exact hNotRej hSt
        have hLevA0 : (r.stateAt a0 (.inl (W.target root))).level = 0 :=
          coreless_level_invariant.stateAt run a0 (W.target root) (hCoreNoneAt a0 hLt.le)
        have hl'1 : l' = 1 := by
          rw [hLevSucc, hLevA0]
        obtain ⟨c, _, hcLtA0, uC, hSentC⟩ :=
          hAnn.sleeping_connect_sent_before_request run (by rwa [W.source_reverse]) hja0 (hl'1 ▸ hSent0)
        have hcEq : c = abs.connectSend := connect_send_index_unique run hSentC hConn0
        omega
      · have hInOut : (W.reverse root, Packet.connect 0) ∈ (r.stateAt j (.inl (W.target root))).outbox := by
          have h1 := (hAbsWin j hQj (hja0.trans hLt).le).1
          rwa [W.source_reverse] at h1
        have hPart : Participates (process W.toLinks (W.target root))
            (r.stateAt j (.inl (W.target root))) (.internal (W.target root) ()) (uJ (.inl (W.target root))) :=
          (run.2 j _ uJ evJ).2 (.inl (W.target root))
        have hStep : localStep W.toLinks (W.target root)
            (r.stateAt j (.inl (W.target root))) (.internal (W.target root) ()) (uJ (.inl (W.target root))) := by
          simpa [Participates, process, PointToPoint.role, PointToPoint.control] using hPart
        obtain ⟨_, _, _, _, hEmptyOut, _⟩ := hStep
        rw [hEmptyOut] at hInOut
        exact List.not_mem_nil hInOut

/-- Once a node is awake, its least-weight incident port is already `Branch`. -/
private theorem awake_has_least_branch
    (run : r.IsExecution (network W.toLinks)) {k i p}
    (hAwake : (r.stateAt k (.inl i)).phase ≠ .asleep)
    (hCoreNone : (r.stateAt k (.inl i)).core = none)
    (hLeast : least W.weight (W.incident i) = some p) :
    HasBranch (r.stateAt k) i p := by
  classical
  have hEx : ∃ h, (r.stateAt h (.inl i)).phase ≠ .asleep := ⟨k, hAwake⟩
  have hLe : Nat.find hEx ≤ k := Nat.find_min' hEx hAwake
  have hSpec : (r.stateAt (Nat.find hEx) (.inl i)).phase ≠ .asleep := Nat.find_spec hEx
  cases hF : Nat.find hEx with
  | zero =>
    rw [hF] at hSpec
    have hInit : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt, hInit, initial] at hSpec
  | succ w =>
    rw [hF] at hSpec hLe
    have hAsl : (r.stateAt w (.inl i)).phase = .asleep := by
      by_contra hNe
      exact Nat.find_min hEx (by rw [hF]; exact Nat.lt_succ_self w) hNe
    cases hEv : r.events.get? w with
    | none =>
      exact (hSpec (by simpa only [Path.stateAt, hEv] using hAsl)).elim
    | some next =>
      obtain ⟨act, t⟩ := next
      have hPost : r.stateAt (w + 1) = t := by simp only [Path.stateAt, hEv]
      have hPart : Participates (process W.toLinks i) (r.stateAt w (.inl i)) act (t (.inl i)) :=
        (run.2 w act t hEv).2 (.inl i)
      unfold Participates at hPart
      split at hPart
      · exact (hSpec (by
          have hEqSt : r.stateAt (w + 1) (.inl i) = r.stateAt w (.inl i) := by
            rw [hPost]; exact hPart
          rw [hEqSt]; exact hAsl)).elim
      · have hBrNext : HasBranch (r.stateAt (w + 1)) i p := by
          rw [HasBranch, hPost]
          have hMove : localStep W.toLinks i (r.stateAt w (.inl i)) act (t (.inl i)) := hPart
          cases act with
          | invoke j _ =>
            rcases hMove with ⟨rfl, hEq⟩
            let s : State Port := r.stateAt w (.inl j)
            change (t (.inl j)).status p = .branch
            by_cases hStop : s.stopped = true
            · exact (hSpec (by
                have hT : (t (.inl j)).phase = .asleep := by
                  have h1 : t (.inl j) = wakeInput W.toLinks j s := hEq
                  rw [h1]; simp [wakeInput, hStop, s, hAsl]
                rwa [hPost])).elim
            · have h1 : t (.inl j) = wakeInput W.toLinks j s := hEq
              rw [h1]; simp [wakeInput, hStop, wake, s, hAsl, hLeast, select, emit]
          | respond j y =>
            exact nomatch y
          | internal j _ =>
            rcases hMove with ⟨rfl, _, _, hNonEmpty, _, hEq⟩
            rcases List.exists_cons_of_ne_nil hNonEmpty with ⟨⟨q, pkt⟩, tail, hHead⟩
            let s : State Port := r.stateAt w (.inl j)
            change (t (.inl j)).status p = .branch
            rw [hEq]; change (handle (W.incident j) W.weight s).status p = .branch
            unfold handle; rw [show s.inbox = (q, pkt) :: tail from hHead]; dsimp only []
            cases pkt with
            | connect lv =>
              unfold dispatch receiveConnect
              have hW : wake (W.incident j) W.weight {s with inbox := tail} =
                  emit (select {s with inbox := tail, phase := .settled, level := 0, reportsDue := 0} p)
                    p (.connect 0) := by
                simp [wake, s, hAsl, hLeast]
              rw [hW]
              dsimp only []
              rw [ite_eq_right (by simp [emit, select])]
              split <;> simp [select, emit, defer]
            | initiate lv c md =>
              have hCoreNext : (r.stateAt (w + 1) (.inl j)).core = some c := by
                rw [hPost, hEq]; unfold handle; rw [hHead]
                simp only [dispatch, receiveInitiate]
                split
                · unfold probe
                  cases least W.weight (List.filter (fun e => (r.stateAt w (.inl j)).status e == Status.basic)
                    (W.incident j)) with
                  | none => simp only [relayReport, emit]; split <;> rfl
                  | some _ => rfl
                · rfl
              exact (core_present_persists run hLe (by rw [hCoreNext]; simp) hCoreNone).elim
            | test lv c =>
              have hCoreW : s.core = none := sleeping_core_invariant.stateAt run w j hAsl
              unfold dispatch receiveTest
              have hW : wake (W.incident j) W.weight {s with inbox := tail} =
                  emit (select {s with inbox := tail, phase := .settled, level := 0, reportsDue := 0} p)
                    p (.connect 0) := by
                simp [wake, s, hAsl, hLeast]
              rw [hW]
              dsimp only []
              split
              · simp [select, emit, defer]
              · simp only [select, emit, hCoreW]
                split
                · simp
                · have hRejBr : ∀ (st : State Port), st.status p = .branch → (rejectBasic st q).status p = .branch := by
                    intro st hSt
                    unfold rejectBasic
                    split
                    · rename_i hEqB
                      by_cases hqp : p = q
                      · subst hqp; rw [hSt] at hEqB; cases hEqB
                      · simp [hqp, hSt]
                    · exact hSt
                  let st0 : State Port :=
                    { s with
                      phase := .settled
                      level := 0
                      core := none
                      status := Function.update s.status p .branch
                      reportsDue := 0
                      inbox := tail
                      outbox := s.outbox ++ [(p, .connect 0)] }
                  have hPBr : (rejectBasic st0 q).status p = .branch := hRejBr st0 (by simp [st0])
                  split
                  · unfold probe
                    cases least W.weight _ with
                    | none =>
                      unfold relayReport
                      split
                      · cases (rejectBasic st0 q).parent <;> (try split) <;> simpa [emit] using hPBr
                      · exact hPBr
                    | some _ => simpa [emit] using hPBr
                  · exact hPBr
            | accept =>
              have hNoCore := sleeping_core_invariant.stateAt run w j hAsl
              exact (inbox_reply_receiver_has_core run (hHead ▸ List.mem_cons_self ..)
                (Or.inl rfl) hNoCore).elim
            | reject =>
              have hNoCore := sleeping_core_invariant.stateAt run w j hAsl
              exact (inbox_reply_receiver_has_core run (hHead ▸ List.mem_cons_self ..)
                (Or.inr rfl) hNoCore).elim
            | report _ =>
              have hNo := (sleeping_quiet_at run w j hAsl).2.2 q
              have hNB := inbox_report_uses_nonbasic_port run (hHead ▸ List.mem_cons_self ..)
              exact (hNB hNo).elim
            | changeRoot =>
              have hT := hPost ▸ hSpec
              rw [hEq] at hT; unfold handle at hT; rw [hHead] at hT
              simp only [dispatch, followBest] at hT
              cases hBH : (r.stateAt w (.inl j)).bestHop with
              | none => simp [hBH, hAsl] at hT
              | some b =>
                rw [hBH] at hT
                simp only [] at hT
                split at hT <;> simp [emit, select, hAsl] at hT
          | send e pkt =>
            rcases hMove with ⟨_, _, _, _, hEq⟩
            exact (hSpec (by rw [hPost, hEq]; exact hAsl)).elim
          | receive e pkt =>
            rcases hMove with ⟨_, hEq⟩
            exact (hSpec (by rw [hPost, hEq]; exact hAsl)).elim
          | stop j =>
            rcases hMove with ⟨_, hEq⟩
            exact (hSpec (by rw [hPost, hEq]; exact hAsl)).elim
        exact branch_persists run.2 hLe hBrNext

/-- Core refutation shared by the `.absorb` and `.relay` branches:
under `∀ b < a, ExtendedBoundaryCertificate W r b` and acyclicity of
`BranchGraph W (r.stateAt a)`, a level-0 `SettledAbsorption` on `root` at
`stage < a` cannot coexist with an earlier physical `Initiate` send `k0` on
`root` (`k0 < stage`, `k0 < m < a`) while `W.target root` is still coreless at
`m ≥ abs.connectSend`. -/
private theorem refute_zero_incoming_with_earlier_root_send
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a root stage l f m k0 l' f' mode' v0}
    (hEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (abs : SettledAbsorption W.toLinks r root stage l f)
    (hStageLtA : stage < a)
    (hZero : abs.incomingLevel = 0)
    (hConnLeM : abs.connectSend ≤ m)
    (hmLtA : m < a)
    (hCoreNoneM : (r.stateAt m (.inl (W.target root))).core = none)
    (hk0LtStage : k0 < stage)
    (hk0LtM : k0 < m)
    (hSent0 : r.events.get? k0 = some (.send root (.initiate l' f' mode'), v0)) :
    False := by
  have hAdjK0 : (CompletedJoinGraph W r k0).Adj (W.source root) (W.target root) :=
    (hEarlier k0 (hk0LtM.trans hmLtA)).boundary.completedInitiate _ _ _ _ _ hSent0
  obtain ⟨first, hFirstLtK0, hFreshFirst, hFirstFwd | hFirstRev⟩ :=
    completed_edge_has_first_service onePort hAdjK0
  · have hFirstLtM : first < m := hFirstLtK0.trans hk0LtM
    have hFirstLtA : first < a := hFirstLtM.trans hmLtA
    obtain ⟨tag, aC, dC, tC, uC, tailC, _, haCdC, hdCFirst, hSentC, _, _, _, _, _⟩ :=
      hFirstFwd.wire_origin run
    obtain ⟨qC, hqCLtAC, actC, sC, evQC, hAbsC, hWinC⟩ := sent_connect_has_staging_snapshot run hSentC
    have hPostQC : r.stateAt (qC + 1) = sC := by simp only [Path.stateAt, evQC]
    have hQueuedC : (root, Packet.connect tag) ∈ (sC (.inl (W.source root))).outbox :=
      hPostQC ▸ (hWinC (qC + 1) (Nat.lt_succ_self qC) hqCLtAC).1
    have hUnmarkedQC : ¬ HasBranch (r.stateAt qC) (W.source root) root :=
      connect_generation_requires_unselected run evQC hAbsC hQueuedC
    have hqCLtFirst : qC < first := hqCLtAC.trans (haCdC.trans hdCFirst)
    have hNotRejQC : (r.stateAt qC (.inl (W.source root))).status root ≠ .rejected :=
      (first_completed_edge_cannot_have_prior_rejection W run distinct hqCLtFirst.le hFirstFwd hFreshFirst
        (forestA.anti (branch_graph_mono W run.2 hFirstLtA.le))
        (fun k hk => (hEarlier k (hk.trans hFirstLtA)).boundary.completedInitiate)).1
    have hBasicQC : (r.stateAt qC (.inl (W.source root))).status root = .basic := by
      cases hSt : (r.stateAt qC (.inl (W.source root))).status root with
      | basic => rfl
      | branch => exact (hUnmarkedQC hSt).elim
      | rejected => exact (hNotRejQC hSt).elim
    have hTgtLevZero : ∀ k ≤ m, (r.stateAt k (.inl (W.target root))).level = 0 :=
      fun k hk => coreless_level_invariant.stateAt run k (W.target root)
        (coreless_before_le run hk hCoreNoneM)
    have hTagZero : tag = 0 := by
      rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run
          (hqCLtFirst.trans hFirstLtM).le evQC hAbsC hQueuedC hBasicQC
          (fun k hk => (hEarlier k (hk.trans_lt (hqCLtFirst.trans hFirstLtA))).boundary.counts)
          (fun k hk => (hEarlier k (hk.trans (hqCLtFirst.trans hFirstLtA))).quietWave) with
        hLe0 | ⟨_, _, _, ⟨z, _, hzLtM, hDrop⟩⟩
      · rw [hTgtLevZero m le_rfl] at hLe0; omega
      · rw [hTgtLevZero (z + 1) hzLtM, hTgtLevZero z (Nat.le_of_lt hzLtM)] at hDrop
        exact (Nat.lt_irrefl 0 hDrop).elim
    have hSrcLevAC : (r.stateAt aC (.inl (W.source root))).level = 0 := by
      have := sent_connect_advertises_level run hSentC
      omega
    have hSrcCoreNoneAC : (r.stateAt aC (.inl (W.source root))).core = none :=
      level_zero_is_coreless run aC (W.source root) hSrcLevAC
    have hSrcBrAC : HasBranch (r.stateAt aC) (W.source root) root :=
      sent_connect_has_branch run hSentC
    have hLeastRoot : least W.weight (W.incident (W.source root)) = some root :=
      coreless_branch_is_wake_choice run hSrcCoreNoneAC hSrcBrAC
    have hSrcCoreStage : (r.stateAt stage (.inl (W.source root))).core ≠ none := by
      intro hNone
      have h0 := coreless_level_invariant.stateAt run stage (W.source root) hNone
      have hl := abs.root_level run
      have hPos := abs.lower
      omega
    have haCLtStage : aC < stage := (haCdC.trans hdCFirst).trans (hFirstLtK0.trans hk0LtStage)
    obtain ⟨mB, _, _, lB, fB, modeB, uB, _, tailB, _, hmBLtStage, _, _, hCoreNoneMB, _, evMB, headMB⟩ :=
      coreless_nonzero_core_has_first_wake_port_initiate run onePort haCLtStage.le hSrcCoreNoneAC hSrcBrAC
        rfl hSrcCoreStage
        (fun k hk => (hEarlier k (hk.trans hStageLtA)).boundary.completedInitiate)
    obtain ⟨_, dB, hdBLtMB, vB, hRecvB⟩ :=
      inbox_packet_has_receive run mB (headMB ▸ List.mem_cons_self ..)
    have hExRecv : ∃ d, ∃ v, r.events.get? d =
        some (.receive (W.reverse root) (.initiate lB fB modeB), v) := ⟨dB, vB, hRecvB⟩
    classical
    let d0 := Nat.find hExRecv
    have hd0LeDB : d0 ≤ dB := Nat.find_min' hExRecv ⟨vB, hRecvB⟩
    obtain ⟨vD0, hRecvD0⟩ := Nat.find_spec hExRecv
    have hd0LtMB : d0 < mB := Nat.lt_of_le_of_lt hd0LeDB hdBLtMB
    obtain ⟨a0, _, w0, hSentA0, hPrefixD0⟩ := receive_has_ordered_send_prefix run hRecvD0
    have hConnLtA0 : abs.connectSend < a0 :=
      zero_incoming_connect_send_lt_initiate_send run abs hZero hConnLeM hCoreNoneM hSentA0
    obtain ⟨dAbs, hdAbsLtD0, wAbs, hRecvAbs⟩ :=
      hPrefixD0 abs.connectSend hConnLtA0 (.connect 0) abs.afterConnectSend
        (by simpa only [hZero] using abs.connect)
    have hsDefEx : ∃ sDef < mB, ∃ vDef restDef,
        r.events.get? sDef = some (.internal (W.source root) (), vDef) ∧
        (r.stateAt sDef (.inl (W.source root))).inbox = (root, .connect 0) :: restDef := by
      have hTgtRev : W.target (W.reverse root) = W.source root := W.target_reverse root
      rcases received_connect_pending_or_completed run hRecvAbs hdAbsLtD0 with
        hPendD0 | ⟨sDef, _, hsDefLtD0, vDef, restDef, evDef, headDef, _⟩
      · have hAbsentD0 : (root, Packet.initiate lB fB modeB) ∉
            (r.stateAt d0 (.inl (W.source root))).inbox := by
          intro hMem
          obtain ⟨_, d', hd'Lt, v', hRecv'⟩ := inbox_packet_has_receive run d0 hMem
          exact Nat.find_min hExRecv hd'Lt ⟨v', hRecv'⟩
        obtain ⟨sDef, _, hsDefLtMB, vDef, restDef, evDef, headDef⟩ :=
          earlier_inbox_entry_serviced_before_new_delivery run hRecvD0 hd0LtMB
            (old := (root, Packet.connect 0))
            (by simpa only [hTgtRev, W.reverse_reverse] using hPendD0)
            (by rw [hTgtRev, W.reverse_reverse]; exact hAbsentD0)
            (by rw [W.reverse_reverse]; simp)
            (by rwa [hTgtRev])
            (by rwa [hTgtRev, W.reverse_reverse])
        exact ⟨sDef, hsDefLtMB, vDef, restDef, by rwa [hTgtRev] at evDef,
          by rwa [hTgtRev] at headDef⟩
      · exact ⟨sDef, hsDefLtD0.trans hd0LtMB, vDef, restDef, by rwa [hTgtRev] at evDef,
          by rwa [hTgtRev, W.reverse_reverse] at headDef⟩
    obtain ⟨sDef, hsDefLtMB, vDef, restDef, evDef, headDef⟩ := hsDefEx
    have hNotCompDef : ¬ CompletedConnect (W.incident (W.source root)) W.weight
        {r.stateAt sDef (.inl (W.source root)) with inbox := restDef} root 0 := by
      intro hComp
      have hCompAbs : CompletedConnect (W.incident (W.source root)) W.weight
          {r.stateAt stage (.inl (W.source root)) with inbox := abs.tail} root 0 :=
        Or.inl (by rw [abs.wokenLevel, ← hZero]; exact abs.lower)
      have hEq := completed_connect_index_unique run evDef headDef hComp
        abs.service (by simpa only [hZero] using abs.head) hCompAbs
      omega
    have hWokenBasic : (wake (W.incident (W.source root)) W.weight
        {r.stateAt sDef (.inl (W.source root)) with inbox := restDef}).status root = .basic := by
      by_contra hNB
      exact hNotCompDef (Or.inr hNB)
    by_cases hAsl : (r.stateAt sDef (.inl (W.source root))).phase = .asleep
    · simp [wake, hAsl, hLeastRoot, select, emit] at hWokenBasic
    · have hBrDef := awake_has_least_branch run hAsl
        (coreless_before_le run hsDefLtMB.le hCoreNoneMB) hLeastRoot
      have hWakeId : wake (W.incident (W.source root)) W.weight
          {r.stateAt sDef (.inl (W.source root)) with inbox := restDef} =
          {r.stateAt sDef (.inl (W.source root)) with inbox := restDef} := by
        simp [wake, hAsl]
      rw [hWakeId] at hWokenBasic
      unfold HasBranch at hBrDef
      rw [hBrDef] at hWokenBasic
      cases hWokenBasic
  · obtain ⟨tag', u', tail', ev', head', comp'⟩ := hFirstRev
    rw [W.target_reverse] at ev' head' comp'
    rw [W.reverse_reverse] at head' comp'
    have hCompAbs : CompletedConnect (W.incident (W.source root)) W.weight
        {r.stateAt stage (.inl (W.source root)) with inbox := abs.tail} root 0 :=
      Or.inl (by rw [abs.wokenLevel, ← hZero]; exact abs.lower)
    have hEq := completed_connect_index_unique run ev' head' comp'
      abs.service (by simpa only [hZero] using abs.head) hCompAbs
    omega

/-- Completely refutes the `abs.incomingLevel = 0` arm of Component 6
(`QuietSettledWaveAt r a`) under `∀ b < a, ExtendedBoundaryCertificate W r b`
and acyclicity of `BranchGraph W (r.stateAt a)`: every non-quiet `.settled`
installation at `a` MUST descend from a positive-level `SettledAbsorption`
(`0 < abs.incomingLevel`) with a `WinningParentReportAt` witness. -/
theorem nonquiet_settled_installation_has_positive_incoming_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a i p l f u tail}
    (hEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evA : r.events.get? a = some (.internal i (), u))
    (headA : (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail)
    (hNonQuiet : (r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) :
    ∃ root stage, stage < a ∧
      ∃ abs : SettledAbsorption W.toLinks r root stage l f,
        0 < abs.incomingLevel ∧
        ∃ j_c < abs.connectSend,
          (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
          ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
          ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
            (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root) := by
  have hLinkedA : InitiatesUseCompletedLinks W r a :=
    fun m hm p' l' f' mode' t' sent' => (hEarlier m hm).boundary.completedInitiate p' l' f' mode' t' sent'
  obtain ⟨origA, hOrigAWire⟩ := installation_has_origin_on_input_wire run evA headA
  obtain ⟨hlA, hfA, hmA⟩ := installation_origin_payload_eq run origA hOrigAWire headA
  have hpSrc : W.source p = i :=
    (inbox_packet_has_receive run a (headA ▸ List.mem_cons_self ..)).1
  have hOrigASent : r.events.get? origA.sentAt =
      some (.send (W.reverse p) (.initiate l f .settled), origA.sentState) := by
    have h1 := origA.sent
    rwa [hOrigAWire, hlA, hfA, hmA] at h1
  have hOrigALtA : origA.sentAt < a := installation_origin_sent_lt run origA
  have hBase : ∃ root stage, stage < a ∧
      ∃ abs : SettledAbsorption W.toLinks r root stage l f,
        abs.incomingLevel = 0 → False := by
    rcases settled_send_window_base_hop run origA.sentAt hOrigASent with
      ⟨stage, hStageLt, ⟨abs⟩, hWin0⟩ |
      ⟨root, sendAt0, stage, b1, e1, u1, tail1, v0, hStageLt, hSend0LtB1, hB1Lt, hNe, hBr1, evB1, headB1, _, ⟨origB1, hOrigB1Wire, hOrigB1Sent⟩, ⟨abs⟩, hWin0⟩
    · refine ⟨W.reverse p, stage, hStageLt.trans hOrigALtA, abs, fun hZero => ?_⟩
      have hTargetI : W.target (W.reverse p) = i := (W.target_reverse p).trans hpSrc
      have hCoreNe : (r.stateAt a (.inl (W.target (W.reverse p)))).core ≠ none := by
        rw [hTargetI]
        intro hNone
        have hQ := coreless_quiet_at run a i hNone
        rcases hNonQuiet with hT | hR
        · exact hT hQ.1
        · omega
      obtain ⟨m, _, _, _, _, _, uM, _, tailM, hConnLeM, hmLtA, _, _, hCoreNoneM, _, evM, headM⟩ :=
        zero_incoming_settled_absorption_target_needs_earlier_root_initiate run onePort abs hZero
          (abs.earlier.trans (hStageLt.trans hOrigALtA)).le hLinkedA (Or.inl hCoreNe)
      obtain ⟨origM, hOrigMWire⟩ := installation_has_origin_on_input_wire run evM headM
      have hSameWire : origM.wire = origA.wire := by
        rw [hOrigMWire, W.reverse_reverse, hOrigAWire]
      have hk0LtK1 : origM.sentAt < origA.sentAt :=
        origM.send_lt_of_same_wire run origA hmLtA hSameWire
      have hk0LtM : origM.sentAt < m := installation_origin_sent_lt run origM
      have hSentM : r.events.get? origM.sentAt =
          some (.send (W.reverse p) (.initiate origM.level origM.core origM.mode), origM.sentState) := by
        have h1 := origM.sent; rwa [hOrigMWire, W.reverse_reverse] at h1
      have hk0LtStage : origM.sentAt < stage := by
        by_contra hGe
        have hStageLe : stage ≤ origM.sentAt := Nat.le_of_not_gt hGe
        have hInOut : (W.reverse p, Packet.initiate l f .settled) ∈
            (r.stateAt (origM.sentAt + 1) (.inl (W.source (W.reverse p)))).outbox :=
          hWin0 (origM.sentAt + 1) (Nat.lt_succ_of_le hStageLe) (Nat.succ_le_of_lt hk0LtK1)
        have hPostM : r.stateAt (origM.sentAt + 1) = origM.sentState := by
          simp only [Path.stateAt, origM.sent]
        rw [hPostM] at hInOut
        exact initiate_send_drains_its_port run hSentM l f .settled hInOut
      exact refute_zero_incoming_with_earlier_root_send run distinct onePort hEarlier forestA
        abs (hStageLt.trans hOrigALtA) hZero hConnLeM hmLtA hCoreNoneM hk0LtStage hk0LtM hSentM
    · have hb1LtA : b1 < a := hB1Lt.trans hOrigALtA
      refine ⟨root, stage, hStageLt.trans (hSend0LtB1.trans hb1LtA), abs, fun hZero => ?_⟩
      obtain ⟨m, _, _, _, _, _, uM, _, tailM, hConnLeM, hmLtB1, _, _, hCoreNoneM, _, evM, headM⟩ :=
        zero_incoming_settled_absorption_target_needs_earlier_root_initiate run onePort abs hZero
          (abs.earlier.trans (hStageLt.trans hSend0LtB1)).le
          (fun k hk => hLinkedA k (hk.trans hb1LtA)) (Or.inr ⟨e1, hNe, hBr1⟩)
      obtain ⟨origM, hOrigMWire⟩ := installation_has_origin_on_input_wire run evM headM
      have hSameWire : origM.wire = origB1.wire := by
        rw [hOrigMWire, W.reverse_reverse, hOrigB1Wire]
      have hk0LtK1 : origM.sentAt < sendAt0 := by
        rw [← hOrigB1Sent]
        exact origM.send_lt_of_same_wire run origB1 hmLtB1 hSameWire
      have hk0LtM : origM.sentAt < m := installation_origin_sent_lt run origM
      have hSentM : r.events.get? origM.sentAt =
          some (.send root (.initiate origM.level origM.core origM.mode), origM.sentState) := by
        have h1 := origM.sent; rwa [hOrigMWire, W.reverse_reverse] at h1
      have hk0LtStage : origM.sentAt < stage := by
        by_contra hGe
        have hStageLe : stage ≤ origM.sentAt := Nat.le_of_not_gt hGe
        have hInOut : (root, Packet.initiate l f .settled) ∈
            (r.stateAt (origM.sentAt + 1) (.inl (W.source root))).outbox :=
          hWin0 (origM.sentAt + 1) (Nat.lt_succ_of_le hStageLe) (Nat.succ_le_of_lt hk0LtK1)
        have hPostM : r.stateAt (origM.sentAt + 1) = origM.sentState := by
          simp only [Path.stateAt, origM.sent]
        rw [hPostM] at hInOut
        exact initiate_send_drains_its_port run hSentM l f .settled hInOut
      exact refute_zero_incoming_with_earlier_root_send run distinct onePort hEarlier forestA
        abs (hStageLt.trans (hSend0LtB1.trans hb1LtA)) hZero hConnLeM (hmLtB1.trans hb1LtA)
        hCoreNoneM hk0LtStage hk0LtM hSentM
  obtain ⟨root, stage, hStageLt, abs, hNotZero⟩ := hBase
  rcases settled_absorption_zero_or_winning_component run abs with ⟨hZero, _⟩ | hPos
  · exact (hNotZero hZero).elim
  · exact ⟨root, stage, hStageLt, abs, hPos⟩


end DistributedAlgorithms.GHS.Protocol


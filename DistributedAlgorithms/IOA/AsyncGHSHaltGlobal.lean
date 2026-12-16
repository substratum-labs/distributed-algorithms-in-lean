import DistributedAlgorithms.IOA.AsyncGHSGlobalCorollaries
import DistributedAlgorithms.IOA.AsyncGHSHaltReportCut
import DistributedAlgorithms.IOA.AsyncGHSHaltSearchFrontier
import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierRank
import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierComponent
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStagingChain
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryGlobal
import DistributedAlgorithms.IOA.AsyncGHSReportEpochUniqueness

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Package a `HaltReportTrace W r i h` as a `WinningComparisonReportTrace W r i h`
with `value := none`. -/
private noncomputable def HaltReportTrace.toComparisonTrace
    (run : r.IsExecution (network W.toLinks)) {i : Node} {h : Nat}
    (trace : HaltReportTrace W r i h) :
    WinningComparisonReportTrace W r i h := by
  have hHead : ∃ tail, (r.stateAt h (.inl (W.source trace.parent))).inbox =
      (trace.parent, .report none) :: tail := by
    obtain ⟨labels, hLab⟩ := trace.labeledHead
    have hErase := (inbox_occurrences_erase W.toLinks run i h).symm
    rw [hLab, List.map_cons] at hErase
    exact ⟨labels.map Prod.snd, by rw [trace.owner]; exact hErase⟩
  exact
    { parent := trace.parent
      owner := trace.owner
      observedParent := by rw [trace.owner]; exact trace.parentAtHalt
      rootState := trace.state
      tail := Classical.choose hHead
      comparison := by rw [trace.owner]; exact trace.handler
      value := none
      head := Classical.choose_spec hHead
      localInstall := trace.localInstall
      peerSend := trace.sendAt
      peerDelivery := trace.delivery
      peerSendState := trace.sendState
      peerDeliveryState := trace.receiveState
      peerSent := trace.sent
      peerDelivered := trace.received
      sendBeforeDelivery := trace.sendBeforeDelivery
      deliveryBeforeComparison := trace.beforeHalt
      labeled := by rw [trace.owner]; exact trace.labeledHead
      ordinal := trace.ordinal
      peerInstall := trace.peerInstall }

private theorem halt_trace_peer_searching [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {i : Node} {h : Nat} (trace : HaltReportTrace W r i h) :
    trace.peerInstall.mode = .searching := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  cases hMode : trace.peerInstall.mode with
  | searching => rfl
  | settled =>
    exfalso
    have hInh := trace.peerInstall.settled_report_inherits_work run hMode trace.sent
      (fun k _ => (hCert k).ext.boundary.counts)
      (fun actor k _ deb => (hCert k).ext.boundary.origins actor deb)
    obtain ⟨u_p, l_p, f_p, m_p, tl_p, hInstEv, _⟩ := trace.peerInstall.actual
    have hHead := (inbox_occurrences_erase W.toLinks run
      (W.source (W.reverse trace.parent)) trace.peerInstall.installation).symm
    rw [trace.peerInstall.installedHead, hMode, List.map_cons] at hHead
    have hQuiet := (hCert trace.peerInstall.installation).ext.quietWave
      (W.source (W.reverse trace.parent)) (W.reverse trace.parent)
      _ _ u_p _ hInstEv hHead
    rcases hInh with hTest | hDue
    · exact hTest hQuiet.1
    · omega

omit [DecidableEq Port] in
private lemma relayReport_bestWeight (s : State Port) :
    (relayReport s).bestWeight = s.bestWeight := by
  unfold relayReport; split_ifs
  · cases s.parent <;> rfl
  · rfl

omit [DecidableEq Port] in
private lemma relayReport_phase_or_outbox {p : Port} (s : State Port)
    (hS : s.phase = .searching) (hP : s.parent = some p) :
    (relayReport s).phase = .searching ∨ (p, .report s.bestWeight) ∈ (relayReport s).outbox := by
  unfold relayReport
  split_ifs with h
  · right; rw [hP]; simp [emit]
  · left; exact hS

omit [DecidableEq Port] in
private lemma probe_bestWeight (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).bestWeight = s.bestWeight := by
  unfold probe; cases least w (ports.filter fun e => s.status e == Status.basic) with
  | none => exact relayReport_bestWeight _
  | some _ => rfl

omit [DecidableEq Port] in
private lemma probe_phase_or_outbox (ports : List Port) (w : Port → Nat) {p : Port} (s : State Port)
    (hS : s.phase = .searching) (hP : s.parent = some p) :
    (probe ports w s).phase = .searching ∨ (p, .report s.bestWeight) ∈ (probe ports w s).outbox := by
  unfold probe; cases least w (ports.filter fun e => s.status e == Status.basic) with
  | none => exact relayReport_phase_or_outbox _ hS hP
  | some _ => left; exact hS

omit [DecidableEq Port] in
private lemma relayReport_outbox_no_initiate (s : State Port)
    {e : Port} {l f : Nat} {m : Mode}
    (hMem : (e, Packet.initiate l f m) ∈ (relayReport s).outbox) :
    (e, Packet.initiate l f m) ∈ s.outbox := by
  unfold relayReport at hMem
  split_ifs at hMem
  · cases hP : s.parent with
    | none => rw [hP] at hMem; exact hMem
    | some _ =>
      rw [hP] at hMem; simp only [emit, List.mem_append, List.mem_singleton] at hMem
      rcases hMem with hOld | hEq
      · exact hOld
      · cases (Prod.mk.inj hEq).2
  · exact hMem

omit [DecidableEq Port] in
private lemma probe_outbox_no_initiate (ports : List Port) (w : Port → Nat) (s : State Port)
    {e : Port} {l f : Nat} {m : Mode}
    (hMem : (e, Packet.initiate l f m) ∈ (probe ports w s).outbox) :
    (e, Packet.initiate l f m) ∈ s.outbox := by
  unfold probe at hMem
  cases hLst : least w (ports.filter fun q => s.status q == Status.basic) with
  | none =>
    rw [hLst] at hMem; exact relayReport_outbox_no_initiate {s with testing := none} hMem
  | some _ =>
    rw [hLst] at hMem; simp only [emit, List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hOld | hEq
    · exact hOld
    · cases (Prod.mk.inj hEq).2

private lemma wake_outbox_no_initiate (ports : List Port) (w : Port → Nat) (s : State Port)
    {e : Port} {l f : Nat} {m : Mode}
    (hMem : (e, Packet.initiate l f m) ∈ (wake ports w s).outbox) :
    (e, Packet.initiate l f m) ∈ s.outbox := by
  unfold wake at hMem
  split_ifs at hMem
  · cases hLst : least w ports with
    | none => rw [hLst] at hMem; exact hMem
    | some _ =>
      rw [hLst] at hMem; simp only [emit, select, List.mem_append, List.mem_singleton] at hMem
      rcases hMem with hOld | hEq
      · exact hOld
      · cases (Prod.mk.inj hEq).2
  · exact hMem

private lemma rejectBasic_phase_eq (s : State Port) (q : Port) :
    (rejectBasic s q).phase = s.phase := by
  unfold rejectBasic; split_ifs <;> rfl

private lemma rejectBasic_parent_eq (s : State Port) (q : Port) :
    (rejectBasic s q).parent = s.parent := by
  unfold rejectBasic; split_ifs <;> rfl

private lemma rejectBasic_bestWeight_eq (s : State Port) (q : Port) :
    (rejectBasic s q).bestWeight = s.bestWeight := by
  unfold rejectBasic; split_ifs <;> rfl

private lemma rejectBasic_outbox_eq (s : State Port) (q : Port) :
    (rejectBasic s q).outbox = s.outbox := by
  unfold rejectBasic; split_ifs <;> rfl

omit [DecidableEq Port] in
private lemma updateBest_bestWeight_none (s : State Port) (p : Port) (w : Option Nat)
    (h : (updateBest s p w).bestWeight = none) : s.bestWeight = none := by
  unfold updateBest at h
  split_ifs at h with hImp
  · cases w with
    | none => cases hB : s.bestWeight <;> simp [improves] at hImp
    | some _ => cases h
  · exact h

private lemma followBest_bestWeight (s : State Port) :
    (followBest s).bestWeight = s.bestWeight := by
  unfold followBest; cases s.bestHop with
  | none => rfl
  | some q => cases hS : s.status q <;> simp [hS, emit, select]

private lemma followBest_phase (s : State Port) :
    (followBest s).phase = s.phase := by
  unfold followBest; cases s.bestHop with
  | none => rfl
  | some q => cases hS : s.status q <;> simp [hS, emit, select]

private lemma followBest_testing (s : State Port) :
    (followBest s).testing = s.testing := by
  unfold followBest; cases s.bestHop with
  | none => rfl
  | some q => cases hS : s.status q <;> simp [hS, emit, select]

private lemma followBest_reportsDue (s : State Port) :
    (followBest s).reportsDue = s.reportsDue := by
  unfold followBest; cases s.bestHop with
  | none => rfl
  | some q => cases hS : s.status q <;> simp [hS, emit, select]

private lemma followBest_outbox_no_initiate (s : State Port) {e : Port} {l f : Nat} {m : Mode}
    (hMem : (e, Packet.initiate l f m) ∈ (followBest s).outbox) :
    (e, Packet.initiate l f m) ∈ s.outbox := by
  unfold followBest at hMem; cases hB : s.bestHop with
  | none => rw [hB] at hMem; exact hMem
  | some q =>
    rw [hB] at hMem
    cases hS : s.status q <;>
      (simp only [hS, reduceCtorEq, ↓reduceIte, emit, select, List.mem_append, List.mem_singleton] at hMem;
       rcases hMem with hOld | hEq; exact hOld; cases (Prod.mk.inj hEq).2)

omit [DecidableEq Port] in
private lemma updateBest_phase_eq (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).phase = s.phase := by
  unfold updateBest; split_ifs <;> rfl

omit [DecidableEq Port] in
private lemma updateBest_parent_eq (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).parent = s.parent := by
  unfold updateBest; split_ifs <;> rfl

/-- During a `.searching` `ParentInstallation` epoch, if a node's phase is no longer
`.searching` at step `m` (`inst + 1 ≤ m ≤ obs`), then a `(p, .report w)` packet was
either already sent in `(inst, m)` or is currently in `outbox(m)`. -/
theorem searching_epoch_nonsearching_has_report_staged_or_sent
    (run : r.IsExecution (network W.toLinks)) {n inst m : Nat} {p : Port}
    (hInst : ParentInstallation W.toLinks r n p)
    (hSearch : hInst.mode = .searching)
    (hInstEq : hInst.installation = inst)
    (hGe : inst + 1 ≤ m) (hLe : m ≤ n)
    (hNotSearch : (r.stateAt m (.inl (W.source p))).phase ≠ .searching) :
    (∃ w, (p, .report w) ∈ (r.stateAt m (.inl (W.source p))).outbox) ∨
      (∃ s_r, inst < s_r ∧ s_r < m ∧ ∃ w t_r, r.events.get? s_r = some (.send p (.report w), t_r)) := by
  set y := W.source p
  have hInd : ∀ d, inst + 1 + d ≤ n →
      (r.stateAt (inst + 1 + d) (.inl y)).phase = .searching ∨
      (∃ w, (p, .report w) ∈ (r.stateAt (inst + 1 + d) (.inl y)).outbox) ∨
      (∃ s_r, inst < s_r ∧ s_r < inst + 1 + d ∧ ∃ w t_r,
        r.events.get? s_r = some (.send p (.report w), t_r)) := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨u_i, l_i, f_i, m_i, tl_i, hEvI, _⟩ := hInst.actual
      have hHead := (inbox_occurrences_erase W.toLinks run y hInst.installation).symm
      rw [hInst.installedHead, hSearch, List.map_cons] at hHead
      have hDisp := service_head_effect run.2 (hInstEq ▸ hEvI) (hInstEq ▸ hHead)
      have hPost : r.stateAt (inst + 1) = u_i := by simp [Path.stateAt, hInstEq ▸ hEvI]
      rw [Nat.add_zero, hPost]
      have hDisp' : (u_i (.inl y) : State Port) =
          dispatch (W.incident y) W.weight {r.stateAt inst (.inl y) with inbox := _} p
            (.initiate (r.stateAt n (.inl y)).level hInst.core .searching) := hDisp
      rw [hDisp']
      simp only [dispatch, receiveInitiate, ↓reduceIte]
      have hProbe := probe_phase_or_outbox (W.incident y) W.weight (p := p)
        { phase := Phase.searching
          level := (r.stateAt n (.inl y)).level
          core := some hInst.core
          status := (r.stateAt inst (.inl y)).status
          parent := some p
          testing := none
          bestHop := none
          bestWeight := none
          reportsDue := (r.stateAt inst (.inl y)).reportsDue +
            (List.filter (fun e => e != p && (r.stateAt inst (.inl y)).status e == Status.branch) (W.incident y)).length
          inbox := List.map Prod.snd hInst.deliveryLabels
          outbox := (r.stateAt inst (.inl y)).outbox ++
            List.map (fun e => (e, Packet.initiate (r.stateAt n (.inl y)).level hInst.core Mode.searching))
              (List.filter (fun e => e != p && (r.stateAt inst (.inl y)).status e == Status.branch) (W.incident y))
          stopped := (r.stateAt inst (.inl y)).stopped } rfl rfl
      rcases hProbe with hS | hOut
      · exact Or.inl hS
      · exact Or.inr (Or.inl ⟨none, hOut⟩)
    | succ d ih =>
      intro hd
      set k := inst + 1 + d
      have hkLtN : k < n := by omega
      have hParK : (r.stateAt k (.inl y)).parent = some p := by
        have h1 := (metadata_preserved_without_installation run (by omega : k ≤ n)
          (fun z hz1 hz2 => hInst.epoch z (by omega) hz2)).2.2
        have hParN : (r.stateAt n (.inl y)).parent = some p := by
          obtain ⟨u_i, l_i, f_i, m_i, tl_i, hEvI, hHdI⟩ := hInst.actual
          have hMeta := (metadata_preserved_without_installation run
            (Nat.succ_le_of_lt hInst.installedBeforeObservation) hInst.epoch).2.2
          have hPost : r.stateAt (hInst.installation + 1) = u_i := by simp [Path.stateAt, hEvI]
          have hDispI := service_head_effect run.2 hEvI hHdI
          have hStart : (r.stateAt (hInst.installation + 1) (.inl y)).parent = some p := by
            rw [hPost, hDispI]
            cases m_i
            · simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
              cases least W.weight (List.filter (fun e => (r.stateAt hInst.installation (.inl y)).status e == Status.basic) (W.incident y)) with
              | none => split_ifs <;> rfl
              | some _ => rfl
            · simp [dispatch, receiveInitiate]
          exact hMeta.trans hStart
        exact h1.symm.trans hParN
      rw [show inst + 1 + (d + 1) = k + 1 by omega]
      rcases ih (by omega) with hSearchK | ⟨w, hOutK⟩ | ⟨s_r, h1, h2, w, t_r, hEvR⟩
      · cases hEv : r.events.get? k with
        | none => left; simpa [Path.stateAt, hEv] using hSearchK
        | some next =>
          obtain ⟨act, st⟩ := next
          have hPost : r.stateAt (k + 1) = st := by simp [Path.stateAt, hEv]
          rw [hPost]
          have hPart := (run.2 k act st hEv).2 (.inl y)
          unfold Participates at hPart
          split at hPart
          · left; exact hPart.symm ▸ hSearchK
          · have hLocal : localStep W.toLinks y (r.stateAt k (.inl y)) act (st (.inl y)) := hPart
            cases act with
            | send _ _ => rcases hLocal with ⟨_, _, _, _, hEq⟩; left; exact hEq ▸ hSearchK
            | receive _ _ => rcases hLocal with ⟨_, hEq⟩; left; exact hEq ▸ hSearchK
            | invoke j _ =>
              rcases hLocal with ⟨rfl, hEq⟩
              left; rw [show (st (.inl y) : State Port) = wakeInput W.toLinks y (r.stateAt k (.inl y)) from hEq]
              unfold wakeInput
              by_cases hSt : (r.stateAt k (.inl y)).stopped = true
              · simp [hSt, hSearchK]
              · simp [hSt, wake, hSearchK]
            | respond _ x => exact nomatch x
            | stop _ => rcases hLocal with ⟨_, hEq⟩; left; exact hEq ▸ hSearchK
            | internal j x =>
              cases x
              obtain ⟨rfl, _, _, hNonEmpty, _, _⟩ := hLocal
              cases hInb : (r.stateAt k (.inl y)).inbox with
              | nil => exact (hNonEmpty hInb).elim
              | cons hdIn tl =>
                obtain ⟨q, pkt⟩ := hdIn
                have hDisp := service_head_effect run.2 hEv hInb
                rw [hDisp]
                have hWakeEq : wake (W.incident y) W.weight {r.stateAt k (.inl y) with inbox := tl} =
                    {r.stateAt k (.inl y) with inbox := tl} := by
                  unfold wake; simp [hSearchK]
                cases pkt with
                | initiate l_i f_i m_i =>
                  exact (hInst.epoch k (by omega) hkLtN st q l_i f_i m_i tl hEv hInb).elim
                | connect l_c =>
                  left; simp only [dispatch, receiveConnect, hWakeEq]
                  split
                  · cases (r.stateAt k (.inl y)).core with
                    | none => exact hSearchK
                    | some _ => simp [hSearchK, emit, select]
                  · split <;> simp [emit, defer, hSearchK]
                | test l_t f_t =>
                  simp only [dispatch, receiveTest, hWakeEq]
                  split
                  · left; simp [defer, hSearchK]
                  · split
                    · left; simp [emit, hSearchK]
                    · split
                      · rcases probe_phase_or_outbox (W.incident y) W.weight (p := p)
                            (rejectBasic {r.stateAt k (.inl y) with inbox := tl} q)
                            ((rejectBasic_phase_eq _ q).trans hSearchK)
                            ((rejectBasic_parent_eq _ q).trans hParK) with hS | hOut
                        · exact Or.inl hS
                        · exact Or.inr (Or.inl ⟨_, hOut⟩)
                      · left; simp only [emit]
                        exact (rejectBasic_phase_eq _ q).trans hSearchK
                | accept =>
                  simp only [dispatch]
                  rcases relayReport_phase_or_outbox (p := p)
                      (updateBest {r.stateAt k (.inl y) with inbox := tl, testing := none} q (some (W.weight q)))
                      ((updateBest_phase_eq _ _ _).trans hSearchK)
                      ((updateBest_parent_eq _ _ _).trans hParK) with hS | hOut
                  · exact Or.inl hS
                  · exact Or.inr (Or.inl ⟨_, hOut⟩)
                | reject =>
                  simp only [dispatch]
                  rcases probe_phase_or_outbox (W.incident y) W.weight (p := p)
                      (rejectBasic {r.stateAt k (.inl y) with inbox := tl} q)
                      ((rejectBasic_phase_eq _ q).trans hSearchK)
                      ((rejectBasic_parent_eq _ q).trans hParK) with hS | hOut
                  · exact Or.inl hS
                  · exact Or.inr (Or.inl ⟨_, hOut⟩)
                | report w_r =>
                  simp only [dispatch, receiveReport]
                  by_cases hParQ : (r.stateAt k (.inl y)).parent ≠ some q
                  · rw [ite_eq_left hParQ]
                    rcases relayReport_phase_or_outbox (p := p)
                        (updateBest {r.stateAt k (.inl y) with inbox := tl, reportsDue := (r.stateAt k (.inl y)).reportsDue - 1} q w_r)
                        ((updateBest_phase_eq _ _ _).trans hSearchK)
                        ((updateBest_parent_eq _ _ _).trans hParK) with hS | hOut
                    · exact Or.inl hS
                    · exact Or.inr (Or.inl ⟨_, hOut⟩)
                  · rw [ite_eq_right hParQ]
                    left; simp only [hSearchK, ↓reduceIte, defer]
                | changeRoot =>
                  left; simp only [dispatch, followBest_phase]; exact hSearchK
      · by_cases hInNext : (p, .report w) ∈ (r.stateAt (k + 1) (.inl y)).outbox
        · right; left; exact ⟨w, hInNext⟩
        · right; right
          have hEvS : ∃ t_r, r.events.get? k = some (.send p (.report w), t_r) := by
            cases hEv : r.events.get? k with
            | none => exfalso; apply hInNext; simpa [Path.stateAt, hEv] using hOutK
            | some next =>
              obtain ⟨act, st⟩ := next
              have hPost : r.stateAt (k + 1) = st := by simp [Path.stateAt, hEv]
              rw [hPost] at hInNext
              have hPart := (run.2 k act st hEv).2 (.inl y)
              unfold Participates at hPart
              split at hPart
              · exact (hInNext (hPart.symm ▸ hOutK)).elim
              · have hLocal : localStep W.toLinks y (r.stateAt k (.inl y)) act (st (.inl y)) := hPart
                cases act with
                | send e pkt =>
                  rcases hLocal with ⟨hSrcE, _, _, hOutHd, hEqSt⟩
                  rw [hOutHd] at hOutK
                  rcases List.mem_cons.mp hOutK with hEqP | hTail
                  · have hE : e = p := (Prod.mk.inj hEqP).1.symm
                    have hP : pkt = .report w := (Prod.mk.inj hEqP).2.symm
                    rcases hE with rfl; rcases hP with rfl; exact ⟨st, rfl⟩
                  · exact (hInNext (hEqSt.symm ▸ hTail)).elim
                | receive _ _ =>
                  rcases hLocal with ⟨_, hEqSt⟩
                  exact (hInNext (hEqSt.symm ▸ hOutK)).elim
                | invoke j _ =>
                  rcases hLocal with ⟨rfl, hEqSt⟩
                  exfalso; apply hInNext
                  rw [show (st (.inl y) : State Port) = wakeInput W.toLinks y (r.stateAt k (.inl y)) from hEqSt]
                  unfold wakeInput
                  by_cases hSt : (r.stateAt k (.inl y)).stopped = true
                  · simp [hSt, hOutK]
                  · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake]
                    by_cases hAsl : (r.stateAt k (.inl y)).phase = .asleep
                    · simp only [hAsl, ↓reduceIte]
                      cases least W.weight (W.incident y) with
                      | none => exact hOutK
                      | some _ => simp [emit, select, hOutK]
                    · simp [hAsl, hOutK]
                | respond _ x => exact nomatch x
                | stop _ =>
                  rcases hLocal with ⟨_, hEqSt⟩
                  exact (hInNext (hEqSt.symm ▸ hOutK)).elim
                | internal j x =>
                  cases x
                  obtain ⟨rfl, _, _, _, hEmptyOut, _⟩ := hLocal
                  rw [hEmptyOut] at hOutK; cases hOutK
          obtain ⟨t_r, hEvS'⟩ := hEvS
          exact ⟨k, by omega, by omega, w, t_r, hEvS'⟩
      · right; right; exact ⟨s_r, h1, by omega, w, t_r, hEvR⟩
  have hRes := hInd (m - (inst + 1)) (by omega)
  have hSub : inst + 1 + (m - (inst + 1)) = m := by omega
  rw [hSub] at hRes
  rcases hRes with hS | hOut | hSent
  · exact (hNotSearch hS).elim
  · exact Or.inl hOut
  · exact Or.inr hSent

/-- During `NoInstallation r u m1 m2`, `candidateWeight bestWeight` is non-increasing
(so `bestWeight = none` at `m2` implies `bestWeight = none` at `m1`). -/
private theorem no_installation_bestWeight_none_backward
    (run : r.IsExecution (network W.toLinks)) {u : Node} {m1 m2 : Nat}
    (hLe : m1 ≤ m2) (hNoInst : NoInstallation r u m1 m2)
    (hNone : (r.stateAt m2 (.inl u)).bestWeight = none) :
    (r.stateAt m1 (.inl u)).bestWeight = none := by
  have hStep : ∀ k, m1 ≤ k → k < m2 →
      (r.stateAt (k + 1) (.inl u)).bestWeight = none →
      (r.stateAt k (.inl u)).bestWeight = none := by
    intro k hk1 hk2 hNextNone
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using hNextNone
    | some next =>
      obtain ⟨act, st⟩ := next
      have hPost : r.stateAt (k + 1) = st := by simp [Path.stateAt, hEv]
      rw [hPost] at hNextNone
      have hPart := (run.2 k act st hEv).2 (.inl u)
      unfold Participates at hPart
      split at hPart
      · exact hPart ▸ hNextNone
      · have hLocal : localStep W.toLinks u (r.stateAt k (.inl u)) act (st (.inl u)) := hPart
        cases act with
        | send _ _ =>
          rcases hLocal with ⟨_, _, _, _, hEq⟩
          exact (congrArg State.bestWeight hEq).symm.trans hNextNone
        | receive _ _ =>
          rcases hLocal with ⟨_, hEq⟩
          exact (congrArg State.bestWeight hEq).symm.trans hNextNone
        | invoke j _ =>
          rcases hLocal with ⟨hEqJ, hEq⟩
          subst hEqJ
          have hBW : (wakeInput W.toLinks j (r.stateAt k (.inl j))).bestWeight = none :=
            (congrArg State.bestWeight hEq).symm.trans hNextNone
          unfold wakeInput at hBW
          by_cases hSt : (r.stateAt k (.inl j)).stopped = true
          · simpa [hSt] using hBW
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake] at hBW
            by_cases hAsl : (r.stateAt k (.inl j)).phase = .asleep
            · simp only [hAsl, ↓reduceIte] at hBW
              cases hLst : least W.weight (W.incident j) with
              | none => rw [hLst] at hBW; exact hBW
              | some _ => rw [hLst] at hBW; exact hBW
            · simpa [hAsl] using hBW
        | respond _ x => exact nomatch x
        | stop _ =>
          rcases hLocal with ⟨_, hEq⟩
          exact (congrArg State.bestWeight hEq).symm.trans hNextNone
        | internal j x =>
          cases x
          obtain ⟨hEqJ, _, _, hNonEmpty, _, _⟩ := hLocal
          subst hEqJ
          cases hInb : (r.stateAt k (.inl j)).inbox with
          | nil => exact (hNonEmpty hInb).elim
          | cons hdIn tl =>
            obtain ⟨q, pkt⟩ := hdIn
            have hDisp := service_head_effect run.2 hEv hInb
            rw [hDisp] at hNextNone
            have hWakeBW : (wake (W.incident j) W.weight {r.stateAt k (.inl j) with inbox := tl}).bestWeight =
                (r.stateAt k (.inl j)).bestWeight := by
              unfold wake; split_ifs
              · cases least W.weight (W.incident j) <;> rfl
              · rfl
            cases pkt with
            | initiate l_i f_i m_i =>
              exact (hNoInst k hk1 hk2 st q l_i f_i m_i tl hEv hInb).elim
            | connect l_c =>
              simp only [dispatch, receiveConnect] at hNextNone
              split at hNextNone
              · cases hC : (wake (W.incident j) W.weight {r.stateAt k (.inl j) with inbox := tl}).core with
                | none => rw [hC] at hNextNone; exact hWakeBW.symm.trans hNextNone
                | some _ =>
                  rw [hC] at hNextNone
                  split_ifs at hNextNone <;> exact hWakeBW.symm.trans hNextNone
              · split at hNextNone <;> exact hWakeBW.symm.trans hNextNone
            | test l_t f_t =>
              simp only [dispatch, receiveTest] at hNextNone
              split at hNextNone
              · exact hWakeBW.symm.trans hNextNone
              · split at hNextNone
                · exact hWakeBW.symm.trans hNextNone
                · split at hNextNone
                  · rw [probe_bestWeight] at hNextNone
                    exact hWakeBW.symm.trans ((rejectBasic_bestWeight_eq _ q).symm.trans hNextNone)
                  · simp only [emit] at hNextNone
                    exact hWakeBW.symm.trans ((rejectBasic_bestWeight_eq _ q).symm.trans hNextNone)
            | accept =>
              simp only [dispatch, relayReport_bestWeight] at hNextNone
              exact updateBest_bestWeight_none
                {r.stateAt k (.inl j) with inbox := tl, testing := none} q (some (W.weight q)) hNextNone
            | reject =>
              simp only [dispatch, probe_bestWeight] at hNextNone
              exact (rejectBasic_bestWeight_eq {r.stateAt k (.inl j) with inbox := tl} q).symm.trans hNextNone
            | report w_r =>
              simp only [dispatch, receiveReport] at hNextNone
              by_cases hParQ : (r.stateAt k (.inl j)).parent ≠ some q
              · rw [ite_eq_left hParQ] at hNextNone
                rw [relayReport_bestWeight] at hNextNone
                exact updateBest_bestWeight_none
                  {r.stateAt k (.inl j) with inbox := tl, reportsDue := (r.stateAt k (.inl j)).reportsDue - 1} q w_r hNextNone
              · rw [ite_eq_right hParQ] at hNextNone
                split_ifs at hNextNone
                · exact hNextNone
                · simpa only [followBest_bestWeight] using hNextNone
                · exact hNextNone
                · exact hNextNone
            | changeRoot =>
              simp only [dispatch, followBest_bestWeight] at hNextNone
              exact hNextNone
  have hInd : ∀ d, m1 + d ≤ m2 →
      (r.stateAt (m2 - d) (.inl u)).bestWeight = none := by
    intro d
    induction d with
    | zero => intro _; simpa using hNone
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      have hEq : m2 - (d + 1) + 1 = m2 - d := by omega
      exact hStep (m2 - (d + 1)) (by omega) (by omega) (hEq ▸ hPrev)
  have hRes := hInd (m2 - m1) (by omega)
  have hSub : m2 - (m2 - m1) = m1 := by omega
  rwa [hSub] at hRes

private theorem halt_trace_both_searching_and_core [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {i : Node} {h : Nat} (trace : HaltReportTrace W r i h) :
    trace.localInstall.mode = .searching ∧
    trace.peerInstall.mode = .searching ∧
    (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level =
      (r.stateAt h (.inl i)).level ∧
    (r.stateAt h (.inl i)).core = some (W.weight trace.parent) ∧
    (r.stateAt trace.sendAt (.inl (W.target trace.parent))).core =
      some (W.weight trace.parent) ∧
    0 < (r.stateAt h (.inl i)).level := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForestH : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort h)
  have hFreshH : FreshWinningPeerReportAt W r h :=
    (wave_boundary_trigger_global run minimum distinct onePort h).2.2
  let ctrace := trace.toComparisonTrace run
  have hPeerSearch : trace.peerInstall.mode = .searching :=
    halt_trace_peer_searching run minimum distinct onePort trace
  have hWgtCore : W.weight trace.parent = trace.localInstall.core :=
    wave_boundary_winning_report_is_core_edge_le run distinct onePort (le_refl h)
      (fun b _ => hCert b) hForestH hFreshH ctrace
  have hPeerLC := wave_boundary_winning_report_peer_level_core_le run distinct onePort (le_refl h)
    (fun b _ => hCert b) hForestH hFreshH ctrace
  dsimp only [ctrace, HaltReportTrace.toComparisonTrace] at hWgtCore hPeerLC
  have hLevEq : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level =
      (r.stateAt h (.inl i)).level := by
    have h1 := hPeerLC.1; rw [trace.owner] at h1; exact h1
  have hCoreI : (r.stateAt h (.inl i)).core = some (W.weight trace.parent) := by
    have h1 := trace.localInstall.coreAtObservation; rw [trace.owner, ← hWgtCore] at h1; exact h1
  have hCoreY : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).core =
      some (W.weight trace.parent) := by
    have h1 := hPeerLC.2; rw [← hWgtCore] at h1; exact h1
  have hPosI : 0 < (r.stateAt h (.inl i)).level := by
    have hHead := (inbox_occurrences_erase W.toLinks run (W.source trace.parent)
      trace.localInstall.installation).symm
    rw [trace.localInstall.installedHead, List.map_cons, trace.owner] at hHead
    have hLt := strict_initiate_wave_strict_install run
      (hCert trace.localInstall.installation).wave hHead
    omega
  have hLocSearch : trace.localInstall.mode = .searching := by
    cases hMode : trace.localInstall.mode with
    | searching => rfl
    | settled =>
      exfalso
      have hFreshSent : trace.localInstall.sentAt < trace.sendAt := hFreshH i ctrace
      set p := trace.parent
      set y := W.target p
      set l := (r.stateAt h (.inl i)).level
      have hSendYX : r.events.get? trace.localInstall.sentAt =
          some (.send (W.reverse p) (.initiate l trace.localInstall.core .settled),
            trace.localInstall.sentState) := by
        have h1 := trace.localInstall.sent; rw [trace.owner, hMode] at h1; exact h1
      have hMono := wave_boundary_no_level_drop_global run minimum distinct onePort
      have hMonoLe : ∀ {m1 m2} (v : Node), m1 ≤ m2 →
          (r.stateAt m1 (.inl v)).level ≤ (r.stateAt m2 (.inl v)).level := by
        intro m1 m2 v h12
        have hInd : ∀ d, (r.stateAt m1 (.inl v)).level ≤ (r.stateAt (m1 + d) (.inl v)).level := by
          intro d; induction d with
          | zero => exact le_refl _
          | succ d ih => exact ih.trans (hMono (m1 + d) v)
        have hSub : m1 + (m2 - m1) = m2 := by omega
        simpa [hSub] using hInd (m2 - m1)
      have hPeerHead := (inbox_occurrences_erase W.toLinks run (W.source (W.reverse p))
        trace.peerInstall.installation).symm
      rw [trace.peerInstall.installedHead, List.map_cons, W.source_reverse] at hPeerHead
      have hPeerLtL : (r.stateAt trace.peerInstall.installation (.inl y)).level < l := by
        have hLt := strict_initiate_wave_strict_install run
          (hCert trace.peerInstall.installation).wave hPeerHead
        change (r.stateAt trace.peerInstall.installation (.inl y)).level <
          (r.stateAt trace.sendAt (.inl y)).level at hLt
        change (r.stateAt trace.sendAt (.inl y)).level = l at hLevEq
        omega
      obtain ⟨c_y, hcyLt, act_cy, u_cy, hEvCy, hAbsCy, hWinCy⟩ :=
        staged_packet_has_stable_window run trace.localInstall.sentAt
          (sent_packet_in_outbox run hSendYX)
      have hAbsCy' : (W.reverse p, Packet.initiate l trace.localInstall.core .settled) ∉
          (r.stateAt c_y (.inl y)).outbox := by rwa [W.source_reverse] at hAbsCy
      have hQueCy' : (W.reverse p, Packet.initiate l trace.localInstall.core .settled) ∈
          (r.stateAt (c_y + 1) (.inl y)).outbox := by
        have h1 := (hWinCy (c_y + 1) (Nat.lt_succ_self c_y) (Nat.succ_le_of_lt hcyLt)).1
        rwa [W.source_reverse] at h1
      have hPostCy : r.stateAt (c_y + 1) = u_cy := by simp [Path.stateAt, hEvCy]
      have hPart := (run.2 c_y act_cy u_cy hEvCy).2 (.inl y)
      unfold Participates at hPart
      split at hPart
      · rw [hPostCy] at hQueCy'
        rw [hPart] at hQueCy'
        exact hAbsCy' hQueCy'
      · have hLocal : localStep W.toLinks y (r.stateAt c_y (.inl y)) act_cy (u_cy (.inl y)) := hPart
        cases act_cy with
        | send e pkt =>
          rcases hLocal with ⟨hSrcE, _, _, hOutHd, hEqSt⟩
          rw [hPostCy] at hQueCy'
          have hMem := (congrArg State.outbox hEqSt).symm ▸ hQueCy'
          exact hAbsCy' (by rw [hOutHd]; exact List.mem_cons_of_mem _ hMem)
        | receive _ _ =>
          rcases hLocal with ⟨_, hEqSt⟩
          rw [hPostCy] at hQueCy'
          exact hAbsCy' ((congrArg State.outbox hEqSt).symm ▸ hQueCy')
        | invoke j _ =>
          rcases hLocal with ⟨rfl, hEqSt⟩
          rw [hPostCy] at hQueCy'
          have hMem := (congrArg State.outbox hEqSt).symm ▸ hQueCy'
          unfold wakeInput at hMem
          by_cases hSt : (r.stateAt c_y (.inl y)).stopped = true
          · simp [hSt] at hMem; exact hAbsCy' hMem
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake] at hMem
            by_cases hAsl : (r.stateAt c_y (.inl y)).phase = .asleep
            · simp only [hAsl, ↓reduceIte] at hMem
              cases hLst : least W.weight (W.incident y) with
              | none => rw [hLst] at hMem; exact hAbsCy' hMem
              | some _ =>
                rw [hLst] at hMem
                simp only [emit, select, List.mem_append] at hMem
                rcases hMem with hOld | hEq
                · exact hAbsCy' hOld
                · cases (Prod.mk.inj (List.mem_singleton.mp hEq)).2
            · simp [hAsl] at hMem; exact hAbsCy' hMem
        | respond _ x => exact nomatch x
        | stop _ =>
          rcases hLocal with ⟨_, hEqSt⟩
          rw [hPostCy] at hQueCy'
          exact hAbsCy' ((congrArg State.outbox hEqSt).symm ▸ hQueCy')
        | internal j x =>
          cases x
          obtain ⟨rfl, _, _, hNonEmpty, hEmptyOutCy, _⟩ := hLocal
          cases hInb : (r.stateAt c_y (.inl y)).inbox with
          | nil => exact (hNonEmpty hInb).elim
          | cons hdIn tl =>
            obtain ⟨q_in, pkt_in⟩ := hdIn
            have hDisp := service_head_effect run.2 hEvCy hInb
            rw [hPostCy, hDisp] at hQueCy'
            have hWakeLev : (wake (W.incident y) W.weight {r.stateAt c_y (.inl y) with inbox := tl}).level =
                (r.stateAt c_y (.inl y)).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run c_y y (sleeping_core_invariant.stateAt run c_y y hAsl))
            cases pkt_in with
            | initiate l_i f_i m_i =>
              -- Must have `l_i = l`, `m_i = .settled`!
              have hEqLm : l_i = l ∧ m_i = .settled := by
                cases m_i
                · exfalso
                  simp only [dispatch, receiveInitiate, ↓reduceIte] at hQueCy'
                  have hIn := probe_outbox_no_initiate (W.incident y) W.weight _ hQueCy'
                  simp only [List.mem_append, List.mem_map] at hIn
                  rcases hIn with hOld | ⟨_, _, hEq⟩
                  · exact hAbsCy' hOld
                  · have hP := Packet.initiate.inj (Prod.mk.inj hEq).2
                    cases hP.2.2
                · simp only [dispatch, receiveInitiate, reduceCtorEq, ↓reduceIte,
                    List.mem_append, List.mem_map] at hQueCy'
                  rcases hQueCy' with hOld | ⟨_, _, hEq⟩
                  · exact (hAbsCy' hOld).elim
                  · have hP := Packet.initiate.inj (Prod.mk.inj hEq).2
                    exact ⟨hP.1, rfl⟩
              by_cases hLtInst : c_y < trace.peerInstall.installation
              · have hLevPost : (r.stateAt (c_y + 1) (.inl y)).level = l := by
                  rw [hPostCy, hDisp, hEqLm.1, hEqLm.2]; simp [dispatch, receiveInitiate]
                have hM := hMonoLe y (by omega : c_y + 1 ≤ trace.peerInstall.installation)
                omega
              · by_cases hEqInst : c_y = trace.peerInstall.installation
                · subst hEqInst
                  rw [hInb] at hPeerHead
                  have hP := Packet.initiate.inj (Prod.mk.inj (List.cons.inj hPeerHead).1).2
                  rw [hPeerSearch, hEqLm.2] at hP
                  cases hP.2.2
                · have hEp := trace.peerInstall.epoch
                  rw [W.source_reverse] at hEp
                  exact hEp c_y (by omega) (hcyLt.trans hFreshSent)
                    u_cy q_in l_i f_i m_i tl hEvCy hInb
            | connect l_c =>
              have hAbsorb : (r.stateAt c_y (.inl y)).level = l ∧
                  (r.stateAt c_y (.inl y)).phase ≠ .searching := by
                let s0 : State Port := {r.stateAt c_y (.inl y) with inbox := tl}
                change (W.reverse p, Packet.initiate l trace.localInstall.core .settled) ∈
                  (dispatch (W.incident y) W.weight s0 q_in (.connect l_c)).outbox at hQueCy'
                simp only [dispatch, receiveConnect] at hQueCy'
                split at hQueCy'
                · cases hCoreW : (wake (W.incident y) W.weight s0).core with
                  | none =>
                    rw [hCoreW] at hQueCy'
                    exact (hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hQueCy')).elim
                  | some fw =>
                    rw [hCoreW] at hQueCy'
                    dsimp only at hQueCy'
                    split at hQueCy'
                    · simp only [emit, select, List.mem_append, List.mem_singleton] at hQueCy'
                      rcases hQueCy' with hOld | hEq
                      · exact (hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hOld)).elim
                      · have hP := Packet.initiate.inj (Prod.mk.inj hEq).2
                        cases hP.2.2
                    · next hNotPh =>
                      simp only [emit, select, List.mem_append, List.mem_singleton] at hQueCy'
                      rcases hQueCy' with hOld | hEq
                      · exact (hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hOld)).elim
                      · have hLevW : (wake (W.incident y) W.weight s0).level = l :=
                          (Packet.initiate.inj (Prod.mk.inj hEq).2).1.symm
                        have hNotS : (r.stateAt c_y (.inl y)).phase ≠ .searching := by
                          intro hS
                          apply hNotPh
                          have hW : (wake (W.incident y) W.weight s0).phase = .searching := by
                            unfold wake; simp [s0, hS]
                          simp [hW]
                        exact ⟨hWakeLev ▸ hLevW, hNotS⟩
                · split at hQueCy'
                  · exact (hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hQueCy')).elim
                  · simp only [emit, List.mem_append, List.mem_singleton] at hQueCy'
                    rcases hQueCy' with hOld | hEq
                    · exact (hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hOld)).elim
                    · have hP := Packet.initiate.inj (Prod.mk.inj hEq).2
                      cases hP.2.2
              have hPeerInstLtCy : trace.peerInstall.installation < c_y := by
                by_contra hGe
                have hM := hMonoLe y (Nat.le_of_not_lt hGe)
                omega
              have hRepEx := searching_epoch_nonsearching_has_report_staged_or_sent run
                trace.peerInstall hPeerSearch rfl (Nat.succ_le_of_lt hPeerInstLtCy)
                (hcyLt.le.trans hFreshSent.le) (by rw [W.source_reverse]; exact hAbsorb.2)
              rcases hRepEx with ⟨w_r, hOutR⟩ | ⟨s_r, hSrGt, hSrLt, w_r, t_r, hEvR⟩
              · rw [W.source_reverse, hEmptyOutCy] at hOutR; cases hOutR
              · exact no_second_report_without_installation run hEvR trace.sent rfl (by omega)
                  (fun z hz1 hz2 => trace.peerInstall.epoch z (by omega) hz2)
                  (fun z _ => (hCert z).ext.boundary.counts)
                  (fun actor z _ hD => (hCert z).ext.boundary.origins actor hD)
            | test _ _ =>
              let s0 : State Port := {r.stateAt c_y (.inl y) with inbox := tl}
              change (W.reverse p, Packet.initiate l trace.localInstall.core .settled) ∈
                (dispatch (W.incident y) W.weight s0 q_in _).outbox at hQueCy'
              simp only [dispatch, receiveTest] at hQueCy'
              split at hQueCy'
              · exact hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hQueCy')
              · split at hQueCy'
                · simp only [emit, List.mem_append, List.mem_singleton] at hQueCy'
                  rcases hQueCy' with hOld | hEq
                  · exact hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hOld)
                  · cases (Prod.mk.inj hEq).2
                · split at hQueCy'
                  · have hIn := probe_outbox_no_initiate (W.incident y) W.weight _ hQueCy'
                    rw [rejectBasic_outbox_eq] at hIn
                    exact hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hIn)
                  · simp only [emit, List.mem_append, List.mem_singleton] at hQueCy'
                    rcases hQueCy' with hOld | hEq
                    · rw [rejectBasic_outbox_eq] at hOld
                      exact hAbsCy' (wake_outbox_no_initiate (W.incident y) W.weight s0 hOld)
                    · cases (Prod.mk.inj hEq).2
            | accept =>
              simp only [dispatch] at hQueCy'
              have hIn := relayReport_outbox_no_initiate _ hQueCy'
              unfold updateBest at hIn
              split_ifs at hIn <;> exact hAbsCy' hIn
            | reject =>
              simp only [dispatch] at hQueCy'
              have hIn := probe_outbox_no_initiate (W.incident y) W.weight _ hQueCy'
              rw [rejectBasic_outbox_eq] at hIn
              exact hAbsCy' hIn
            | report _ =>
              simp only [dispatch, receiveReport] at hQueCy'
              split_ifs at hQueCy'
              · have hIn := relayReport_outbox_no_initiate _ hQueCy'
                unfold updateBest at hIn
                split_ifs at hIn <;> exact hAbsCy' hIn
              · exact hAbsCy' hQueCy'
              · exact hAbsCy' (followBest_outbox_no_initiate {r.stateAt c_y (.inl y) with inbox := tl} hQueCy')
              · exact hAbsCy' hQueCy'
              · exact hAbsCy' hQueCy'
            | changeRoot =>
              simp only [dispatch] at hQueCy'
              exact hAbsCy' (followBest_outbox_no_initiate {r.stateAt c_y (.inl y) with inbox := tl} hQueCy')
  exact ⟨hLocSearch, hPeerSearch, hLevEq, hCoreI, hCoreY, hPosI⟩

/-- No `WinningParentReportAt` can occur in `(level(h, i), some (W.weight trace.parent))`
at any step `k_w < h` before a physical halt `HaltReportTrace W r i h`. -/
private theorem halt_trace_no_winning_report_before [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {i : Node} {h : Nat} (trace : HaltReportTrace W r i h)
    {k_w : Nat} {x_w : Node} (hkLt : k_w < h)
    (hWin : WinningParentReportAt r x_w k_w)
    (hLev : (r.stateAt k_w (.inl x_w)).level = (r.stateAt h (.inl i)).level)
    (hCore : (r.stateAt k_w (.inl x_w)).core = some (W.weight trace.parent)) : False := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForestH : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort h)
  have hFreshK : FreshWinningPeerReportAt W r k_w :=
    (wave_boundary_trigger_global run minimum distinct onePort k_w).2.2
  obtain ⟨hLocS, hPeerS, hLevEq, hCoreI, hCoreY, hPosI⟩ :=
    halt_trace_both_searching_and_core run minimum distinct onePort trace
  obtain ⟨trace_w, _, _⟩ :=
    wave_boundary_winning_report_both_searching_le run hkLt.le (fun b _ => hCert b) hWin
  have hWgtW : W.weight trace_w.parent = trace_w.localInstall.core :=
    wave_boundary_winning_report_is_core_edge_le run distinct onePort hkLt.le
      (fun b _ => hCert b) hForestH hFreshK trace_w
  have hCoreW : (r.stateAt k_w (.inl x_w)).core = some trace_w.localInstall.core := by
    have h1 := trace_w.localInstall.coreAtObservation; rwa [trace_w.owner] at h1
  have hSameWgt : W.weight trace_w.parent = W.weight trace.parent := by
    rw [hCore] at hCoreW
    exact hWgtW.trans (Option.some.inj hCoreW).symm
  have hInG : ∀ e : Port, s(W.source e, W.target e) ∈ W.graph.edgeSet :=
    fun e => (W.adjacent_iff _ _).mpr ⟨e, rfl, rfl⟩
  have hSameEdge : s(W.source trace_w.parent, W.target trace_w.parent) =
      s(W.source trace.parent, W.target trace.parent) :=
    distinct (hInG _) (hInG _) (by simpa only [← W.correct_weight] using hSameWgt)
  have hMono := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hMonoLe : ∀ {m1 m2} (v : Node), m1 ≤ m2 →
      (r.stateAt m1 (.inl v)).level ≤ (r.stateAt m2 (.inl v)).level := by
    intro m1 m2 v h12
    have hInd : ∀ d, (r.stateAt m1 (.inl v)).level ≤ (r.stateAt (m1 + d) (.inl v)).level := by
      intro d; induction d with
      | zero => exact le_refl _
      | succ d ih => exact ih.trans (hMono (m1 + d) v)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    simpa [hSub] using hInd (m2 - m1)
  obtain ⟨pw, valw, uw, tlw, evw, hdw, _, _, hImpW⟩ := hWin
  have hBWNeNone : (r.stateAt k_w (.inl x_w)).bestWeight ≠ none := by
    intro hN; rw [hN] at hImpW; cases valw <;> simp [improves] at hImpW
  -- Either `x_w = i` or `x_w = W.target trace.parent`:
  have hCases : x_w = i ∨ x_w = W.target trace.parent := by
    rcases Sym2.eq_iff.mp hSameEdge with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; rw [← trace_w.owner, h1, trace.owner]
    · right; rw [← trace_w.owner, h1]
  rcases hCases with rfl | rfl
  · -- `x_w = i`: `trace.localInstall.installation < k_w < h`, so `bestWeight(k_w, x_w) = none`!
    have hInstLt : trace.localInstall.installation < k_w := by
      by_contra hGe
      have hHead := (inbox_occurrences_erase W.toLinks run (W.source trace.parent)
        trace.localInstall.installation).symm
      rw [trace.localInstall.installedHead, List.map_cons, trace.owner] at hHead
      have hLt := strict_initiate_wave_strict_install run
        (hCert trace.localInstall.installation).wave hHead
      have hM := hMonoLe x_w (Nat.le_of_not_lt hGe)
      omega
    have hNoInst : NoInstallation r x_w k_w h := by
      have hEp := trace.localInstall.epoch
      rw [trace.owner] at hEp
      exact fun z hz1 hz2 => hEp z (by omega) hz2
    exact hBWNeNone (no_installation_bestWeight_none_backward run hkLt.le hNoInst trace.noCandidate)
  · -- `x_w = y = W.target trace.parent`:
    set y := W.target trace.parent
    have hInstLt : trace.peerInstall.installation < k_w := by
      by_contra hGe
      have hHead := (inbox_occurrences_erase W.toLinks run (W.source (W.reverse trace.parent))
        trace.peerInstall.installation).symm
      rw [trace.peerInstall.installedHead, List.map_cons, W.source_reverse] at hHead
      have hLt := strict_initiate_wave_strict_install run
        (hCert trace.peerInstall.installation).wave hHead
      have hM := hMonoLe y (Nat.le_of_not_lt hGe)
      change (r.stateAt trace.peerInstall.installation (.inl y)).level <
        (r.stateAt trace.sendAt (.inl y)).level at hLt
      change (r.stateAt trace.sendAt (.inl y)).level = (r.stateAt h (.inl i)).level at hLevEq
      omega
    have hPeerBWNone : (r.stateAt trace.sendAt (.inl y)).bestWeight = none := by
      have h1 := (sent_report_has_ready_minimum run trace.sent).1
      rwa [W.source_reverse] at h1
    by_cases hKwLeSend : k_w ≤ trace.sendAt
    · have hNoInst : NoInstallation r y k_w trace.sendAt := by
        have hEp := trace.peerInstall.epoch
        rw [W.source_reverse] at hEp
        exact fun z hz1 hz2 => hEp z (by omega) hz2
      exact hBWNeNone (no_installation_bestWeight_none_backward run hKwLeSend hNoInst hPeerBWNone)
    · have hNoInstAfter : NoInstallation r y trace.sendAt k_w := by
        intro z hz1 hz2 uz pz lz fz mz tlz evz hdz
        have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
          z y pz lz fz mz tlz uz evz hdz
        have hM1 := hMonoLe y hz1
        have hM2 := hMonoLe y (by omega : z + 1 ≤ k_w)
        change (r.stateAt trace.sendAt (.inl y)).level = (r.stateAt h (.inl i)).level at hLevEq
        omega
      have hReady := sent_report_has_ready_minimum run trace.sent
      rw [W.source_reverse] at hReady
      have hInv : ∀ m, trace.sendAt ≤ m → m ≤ k_w →
          (r.stateAt m (.inl y)).phase ≠ .asleep ∧
          (r.stateAt m (.inl y)).phase ≠ .searching ∧
          (r.stateAt m (.inl y)).testing = none ∧
          (r.stateAt m (.inl y)).reportsDue = 0 ∧
          (r.stateAt m (.inl y)).bestWeight = none := by
        intro m hm1 hm2
        have hInd : ∀ d, trace.sendAt + d ≤ k_w →
            (r.stateAt (trace.sendAt + d) (.inl y)).phase ≠ .asleep ∧
            (r.stateAt (trace.sendAt + d) (.inl y)).phase ≠ .searching ∧
            (r.stateAt (trace.sendAt + d) (.inl y)).testing = none ∧
            (r.stateAt (trace.sendAt + d) (.inl y)).reportsDue = 0 ∧
            (r.stateAt (trace.sendAt + d) (.inl y)).bestWeight = none := by
          intro d
          induction d with
          | zero =>
            intro _
            rw [Nat.add_zero]
            have hNotAsl : (r.stateAt trace.sendAt (.inl y)).phase ≠ .asleep := by
              intro hAsl
              have hZ := coreless_level_invariant.stateAt run trace.sendAt y
                (sleeping_core_invariant.stateAt run trace.sendAt y hAsl)
              omega
            exact ⟨hNotAsl, by rw [hReady.2.2.2.1]; decide, hReady.2.2.1, hReady.2.1, hReady.1⟩
          | succ d ih =>
            intro hd
            obtain ⟨hNA, hNS, hT, hR, hBW⟩ := ih (by omega)
            set m' := trace.sendAt + d
            rw [show trace.sendAt + (d + 1) = m' + 1 by omega]
            cases hEv : r.events.get? m' with
            | none => simpa [Path.stateAt, hEv] using ⟨hNA, hNS, hT, hR, hBW⟩
            | some next =>
              obtain ⟨act, st⟩ := next
              have hPost : r.stateAt (m' + 1) = st := by simp [Path.stateAt, hEv]
              rw [hPost]
              have hPart := (run.2 m' act st hEv).2 (.inl y)
              unfold Participates at hPart
              split at hPart
              · exact hPart.symm ▸ ⟨hNA, hNS, hT, hR, hBW⟩
              · have hLocal : localStep W.toLinks y (r.stateAt m' (.inl y)) act (st (.inl y)) := hPart
                cases act with
                | send _ _ => rcases hLocal with ⟨_, _, _, _, hEq⟩; exact hEq ▸ ⟨hNA, hNS, hT, hR, hBW⟩
                | receive _ _ => rcases hLocal with ⟨_, hEq⟩; exact hEq ▸ ⟨hNA, hNS, hT, hR, hBW⟩
                | invoke j _ =>
                  rcases hLocal with ⟨rfl, hEq⟩
                  rw [show (st (.inl y) : State Port) = wakeInput W.toLinks y (r.stateAt m' (.inl y)) from hEq]
                  unfold wakeInput
                  by_cases hSt : (r.stateAt m' (.inl y)).stopped = true
                  · simp [hSt, hNA, hNS, hT, hR, hBW]
                  · simp [hSt, wake, hNA, hNS, hT, hR, hBW]
                | respond _ x => exact nomatch x
                | stop _ => rcases hLocal with ⟨_, hEq⟩; exact hEq ▸ ⟨hNA, hNS, hT, hR, hBW⟩
                | internal j x =>
                  cases x
                  obtain ⟨rfl, _, _, hNonEmpty, _, _⟩ := hLocal
                  cases hInb : (r.stateAt m' (.inl y)).inbox with
                  | nil => exact (hNonEmpty hInb).elim
                  | cons hdIn tl =>
                    obtain ⟨q, pkt⟩ := hdIn
                    have hDisp := service_head_effect run.2 hEv hInb
                    rw [hDisp]
                    have hWakeEq : wake (W.incident y) W.weight {r.stateAt m' (.inl y) with inbox := tl} =
                        {r.stateAt m' (.inl y) with inbox := tl} := by
                      unfold wake; simp [hNA]
                    cases pkt with
                    | initiate l_i f_i m_i =>
                      exact (hNoInstAfter m' (by omega) (by omega) st q l_i f_i m_i tl hEv hInb).elim
                    | connect l_c =>
                      simp only [dispatch, receiveConnect, hWakeEq]
                      split
                      · cases (r.stateAt m' (.inl y)).core with
                        | none => exact ⟨hNA, hNS, hT, hR, hBW⟩
                        | some _ => simp [hNS, hNA, hT, hR, hBW, emit, select]
                      · split <;> exact ⟨hNA, hNS, hT, hR, hBW⟩
                    | test l_t f_t =>
                      simp only [dispatch, receiveTest, hWakeEq]
                      split
                      · exact ⟨hNA, hNS, hT, hR, hBW⟩
                      · split
                        · exact ⟨hNA, hNS, hT, hR, hBW⟩
                        · simp only [hT, reduceCtorEq, ↓reduceIte, emit, rejectBasic]
                          split <;> exact ⟨hNA, hNS, rfl, hR, hBW⟩
                    | accept =>
                      have hSlot := (buffered_test_reply_matches W.toLinks run m'
                        (hInb ▸ List.mem_cons_self ..) rfl (hCert m').ext.boundary.counts).2
                      rw [hT] at hSlot; cases hSlot
                    | reject =>
                      have hSlot := (buffered_test_reply_matches W.toLinks run m'
                        (hInb ▸ List.mem_cons_self ..) rfl (hCert m').ext.boundary.counts).2
                      rw [hT] at hSlot; cases hSlot
                    | report w_r =>
                      simp only [dispatch, receiveReport]
                      by_cases hPar : (r.stateAt m' (.inl y)).parent ≠ some q
                      · exfalso
                        have hPos := wave_boundary_positive_reportsDue_global run minimum distinct onePort
                          m' y ⟨q, w_r, st, tl, hEv, hInb, hPar⟩
                        omega
                      · simp only [hPar, ↓reduceIte, hNS, hBW, improves, Bool.false_eq_true]
                        split
                        · exact ⟨by simp, by simp, hT, hR, rfl⟩
                        · exact ⟨hNA, hNS, hT, hR, rfl⟩
                    | changeRoot =>
                      simp only [dispatch]
                      exact ⟨by rw [followBest_phase]; exact hNA,
                        by rw [followBest_phase]; exact hNS,
                        by rw [followBest_testing]; exact hT,
                        by rw [followBest_reportsDue]; exact hR,
                        by rw [followBest_bestWeight]; exact hBW⟩
        have hSub : trace.sendAt + (m - trace.sendAt) = m := by omega
        simpa [hSub] using hInd (m - trace.sendAt) (by omega)
      exact hBWNeNone (hInv k_w (by omega) (le_refl k_w)).2.2.2.2

/-- Servicing the final empty report certifies a spanning completed graph and
the weight of its logical core at the reporting endpoint. -/
theorem HaltReportTrace.spanning_and_core_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (networkConnected : W.graph.Connected)
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {i h} (trace : HaltReportTrace W r i h) :
    (∃ core birth, LogicalParticipationCore W r h i core birth ∧
      W.weight core = W.weight trace.parent) ∧
    (CompletedJoinGraph W r h).Preconnected := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForestH : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    minimum.1.2.2.anti (branch_graph_le_mst_global run minimum distinct onePort h)
  obtain ⟨hLocS, hPeerS, hLevEq, hCoreI, hCoreY, hPosI⟩ :=
    halt_trace_both_searching_and_core run minimum distinct onePort trace
  set l := (r.stateAt h (.inl i)).level
  set f := W.weight trace.parent
  -- Zero `Connect l` staging in `(l, some f)` before `h`!
  have hNoConnectStg : ∀ st < h, ∀ e act u,
      r.events.get? st = some (act, u) →
      (e, Packet.connect l) ∉ (r.stateAt st (.inl (W.source e))).outbox →
      (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox →
      (r.stateAt st (.inl (W.source e))).core ≠ some f := by
    intro st hstLt e act u evSt hAbsSt hQueSt hCoreSt
    have hForestSt : (BranchGraph W (r.stateAt st)).IsAcyclic :=
      hForestH.anti (branch_graph_mono W run.2 hstLt.le)
    obtain ⟨root_w, k_w, hkLeSt, hWinW, hLevW, hCoreW⟩ :=
      wave_boundary_positive_connect_staging_has_winning_report run distinct onePort
        hPosI (fun b _ => hCert b) hForestSt evSt hAbsSt hQueSt hCoreSt
    exact halt_trace_no_winning_report_before run minimum distinct onePort trace
      (lt_of_le_of_lt hkLeSt hstLt) hWinW hLevW hCoreW
  -- No rank lag at `h`: `completedLevels W r h i = l`!
  have hRankEq : completedLevels W r h i = l := by
    have hLe : l ≤ completedLevels W r h i := (hCert h).ext.boundary.upper i
    by_contra hNe
    have hLag : l < completedLevels W r h i := by omega
    obtain ⟨p_f, stage_f, hWf, hStageLtH, hOrigF, hReachF⟩ :=
      wave_boundary_stored_core_has_completed_rank_origin run distinct onePort
        (le_refl h) (le_refl h) hCoreI (fun b _ => hCert b) hForestH
    have hRankPf1 : completedLevels W r (stage_f + 1) (W.source p_f) = l := hOrigF.rank_at_source
    have hRankPfH : completedLevels W r h (W.source p_f) = completedLevels W r h i :=
      (completedLevels_eq_of_reachable W hReachF).symm
    have hExJ : ∃ j, stage_f + 1 ≤ j ∧ j < h ∧ l < completedLevels W r (j + 1) (W.source p_f) := by
      by_contra hAll; push Not at hAll
      have hInd : ∀ d, stage_f + 1 + d ≤ h → completedLevels W r (stage_f + 1 + d) (W.source p_f) ≤ l := by
        intro d; induction d with
        | zero => intro _; rw [Nat.add_zero]; omega
        | succ d ih => intro hd; exact hAll (stage_f + 1 + d) (by omega) (by omega)
      have hRes := hInd (h - (stage_f + 1)) (by omega)
      have hSub : stage_f + 1 + (h - (stage_f + 1)) = h := by omega
      rw [hSub] at hRes; omega
    let j0 := Nat.find hExJ
    have hj0Spec := Nat.find_spec hExJ
    have hj0Ge : stage_f + 1 ≤ j0 := hj0Spec.1
    have hj0LtH : j0 < h := hj0Spec.2.1
    have hj0Gt : l < completedLevels W r (j0 + 1) (W.source p_f) := hj0Spec.2.2
    have hj0Eq : completedLevels W r j0 (W.source p_f) = l := by
      have h1 : l ≤ completedLevels W r j0 (W.source p_f) :=
        hRankPf1 ▸ completedLevels_mono W hj0Ge _
      have h2 : completedLevels W r j0 (W.source p_f) ≤ l := by
        rcases hj0Ge.eq_or_lt with hEq | hLt
        · rw [← hEq]; exact hRankPf1.le
        · have hPrev := Nat.find_min hExJ (by omega : j0 - 1 < j0)
          by_contra hG; exact hPrev ⟨by omega, by omega, by rw [show j0 - 1 + 1 = j0 by omega]; omega⟩
      omega
    rcases completed_join_graph_step W (r := r) (n := j0) with hSame | ⟨e_0, hDone0, hFresh0, _⟩
    · rw [completedLevels_at_unchanged_graph W hSame, hj0Eq] at hj0Gt; omega
    · have hReach0 : (CompletedJoinGraph W r j0).Reachable (W.source e_0) (W.source p_f) ∨
          (CompletedJoinGraph W r j0).Reachable (W.target e_0) (W.source p_f) := by
        by_contra hNotR
        have hEqJ1 : completedLevels W r (j0 + 1) (W.source p_f) = completedLevels W r j0 (W.source p_f) := by
          rw [completedLevels_at_fresh_join W hDone0 hFresh0]; unfold joinedLevels; simp [hNotR]
        rw [hEqJ1, hj0Eq] at hj0Gt; omega
      have hJL : joinedLevel (completedLevels W r j0 (W.source e_0))
          (completedLevels W r j0 (W.target e_0)) = completedLevels W r (j0 + 1) (W.source p_f) := by
        rw [completedLevels_at_fresh_join W hDone0 hFresh0]; unfold joinedLevels; simp [hReach0]
      obtain ⟨k_0, u_j, tl_j, evJ, hdJ, hCompJ⟩ := hDone0
      obtain ⟨_, s_0, hs0LtJ, u_s0, hSend0, _, _⟩ :=
        inbox_connect_has_level_witness run (hdJ ▸ List.mem_cons_self ..)
      rw [W.reverse_reverse] at hSend0
      obtain ⟨st_0, hst0LtS0, act_0, u_0, ev0, hAbs0, hWin0⟩ := sent_connect_has_staging_snapshot run hSend0
      have hPost0 : r.stateAt (st_0 + 1) = u_0 := by simp only [Path.stateAt, ev0]
      have hQue0 : (e_0, Packet.connect k_0) ∈ (u_0 (.inl (W.source e_0))).outbox :=
        hPost0 ▸ (hWin0 (st_0 + 1) (Nat.lt_succ_self st_0) (Nat.succ_le_of_lt hst0LtS0)).1
      have hRankSrc0 : completedLevels W r j0 (W.source e_0) = k_0 :=
        wave_boundary_connect_pending_no_rank_increase run distinct onePort (fun b _ => hCert b) hForestH
          j0 hj0LtH.le st_0 e_0 k_0 act_0 u_0 (hst0LtS0.trans hs0LtJ) ev0 hAbs0 hQue0 hFresh0
      have hRefuteStg : ∀ st_x q_x act_x u_x, st_x < j0 →
          r.events.get? st_x = some (act_x, u_x) →
          (q_x, Packet.connect l) ∉ (r.stateAt st_x (.inl (W.source q_x))).outbox →
          (q_x, Packet.connect l) ∈ (u_x (.inl (W.source q_x))).outbox →
          (CompletedJoinGraph W r j0).Reachable (W.source q_x) (W.source p_f) → False := by
        intro st_x q_x act_x u_x hstxLt evX hAbsX hQueX hRX
        have hLevX : (r.stateAt st_x (.inl (W.source q_x))).level = l := by
          rcases actual_connect_generation run evX hAbsX hQueX with
            ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
          · exfalso; have := hWake.2.2; omega
          · cases hCause with
            | wakingConnect hWake => exfalso; have := hWake.2.2; omega
            | wakingTest hWake => exfalso; have := hWake.2.2; omega
            | changeRoot hF => exact hF.2.2.symm
            | parentReport hF _ _ _ => exact hF.2.2.symm
        have hCoreXNe : (r.stateAt st_x (.inl (W.source q_x))).core ≠ none := by
          intro hN; have := coreless_level_invariant.stateAt run st_x (W.source q_x) hN; omega
        cases hCX : (r.stateAt st_x (.inl (W.source q_x))).core with
        | none => exact (hCoreXNe hCX).elim
        | some fx =>
          obtain ⟨p_x, h_x, hWx, hhxLt, hOrigX, hReachPX⟩ :=
            wave_boundary_stored_core_has_completed_rank_origin run distinct onePort
              hstxLt.le hj0LtH.le hCX (fun b _ => hCert b) hForestH
          rw [hLevX] at hOrigX
          have hfxEq : fx = f := by
            have hForestJ : (BranchGraph W (r.stateAt j0)).IsAcyclic :=
              hForestH.anti (branch_graph_mono W run.2 hj0LtH.le)
            have hOrigEq := completed_rank_origin_unique run hForestJ hj0Eq
              hOrigX hhxLt hOrigF (by omega : stage_f < j0) (hRX.symm.trans hReachPX) (Reachable.refl _)
            rw [← hWx, hOrigEq.2, hWf]
          exact hNoConnectStg st_x (hstxLt.trans hj0LtH) q_x act_x u_x evX hAbsX hQueX (hfxEq ▸ hCX)
      rcases hReach0 with hRSrc | hRTgt
      · have hk0Eq : k_0 = l := by rw [← hRankSrc0, completedLevels_eq_of_reachable W hRSrc, hj0Eq]
        rw [hk0Eq] at hAbs0 hQue0
        exact hRefuteStg st_0 e_0 act_0 u_0 (hst0LtS0.trans hs0LtJ) ev0 hAbs0 hQue0 hRSrc
      · have hRankTgt0 : completedLevels W r j0 (W.target e_0) = l :=
          (completedLevels_eq_of_reachable W hRTgt).trans hj0Eq
        have hk0Ge : l ≤ k_0 := by
          rw [hRankSrc0, hRankTgt0] at hJL; unfold joinedLevel at hJL
          change l < completedLevels W r (j0 + 1) (W.source p_f) at hj0Gt
          by_cases hEq : k_0 = l
          · omega
          · simp only [hEq, ↓reduceIte] at hJL
            rcases le_total k_0 l with hLe | hGe
            · have hM : max k_0 l = l := Nat.max_eq_right hLe
              rw [hM] at hJL; omega
            · exact hGe
        have hLevTgtLe : (r.stateAt j0 (.inl (W.target e_0))).level ≤ l := by
          rw [← hRankTgt0]; exact (hCert j0).ext.boundary.upper (W.target e_0)
        have hReadyJ : (r.stateAt j0 (.inl (W.target e_0))).level ≤ k_0 := hLevTgtLe.trans hk0Ge
        have hk0EqLev : k_0 = (r.stateAt j0 (.inl (W.target e_0))).level := by
          have hA := wave_boundary_announce_tag_eq run distinct onePort hj0LtH (fun b _ => hCert b) hForestH
            (by rw [W.source_reverse]; exact evJ) (by rw [W.source_reverse]; exact hdJ)
            (by rw [W.source_reverse]; exact hCompJ) (by rw [W.source_reverse]; exact hReadyJ)
          rwa [W.source_reverse] at hA
        have hk0Eq : k_0 = l := by omega
        have hLevTgtEq : (r.stateAt j0 (.inl (W.target e_0))).level = l := by omega
        have hNotAsl : (r.stateAt j0 (.inl (W.target e_0))).phase ≠ .asleep := by
          intro hAsl
          have hC := sleeping_core_invariant.stateAt run j0 (W.target e_0) hAsl
          have hZ := coreless_level_invariant.stateAt run j0 (W.target e_0) hC
          omega
        have hNotBasicW : (wake (W.incident (W.target e_0)) W.weight
            {r.stateAt j0 (.inl (W.target e_0)) with inbox := tl_j}).status (W.reverse e_0) ≠ .basic := by
          rcases hCompJ with hLt | hNB
          · exfalso
            have hWL : (wake (W.incident (W.target e_0)) W.weight
                {r.stateAt j0 (.inl (W.target e_0)) with inbox := tl_j}).level =
                (r.stateAt j0 (.inl (W.target e_0))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl => (hNotAsl hAsl).elim)
            omega
          · exact hNB
        have hWakeId : wake (W.incident (W.target e_0)) W.weight
            {r.stateAt j0 (.inl (W.target e_0)) with inbox := tl_j} =
            {r.stateAt j0 (.inl (W.target e_0)) with inbox := tl_j} := by
          dsimp [wake]; exact ite_eq_right_iff.mpr (fun hA => (hNotAsl hA).elim)
        rw [hWakeId] at hNotBasicW
        have hForestJ : (BranchGraph W (r.stateAt j0)).IsAcyclic :=
          hForestH.anti (branch_graph_mono W run.2 hj0LtH.le)
        have hLinkedJ : InitiatesUseCompletedLinks W r j0 :=
          fun z _ => (hCert z).ext.boundary.completedInitiate
        have hNotRejJ : (r.stateAt j0 (.inl (W.target e_0))).status (W.reverse e_0) ≠ .rejected :=
          (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j0)
            ⟨k_0, u_j, tl_j, evJ, hdJ, hCompJ⟩ hFresh0 hForestJ hLinkedJ).2
        have hBrJ : HasBranch (r.stateAt j0) (W.source (W.reverse e_0)) (W.reverse e_0) := by
          rw [W.source_reverse]
          cases hSt : (r.stateAt j0 (.inl (W.target e_0))).status (W.reverse e_0) with
          | basic => exact (hNotBasicW hSt).elim
          | rejected => exact (hNotRejJ hSt).elim
          | branch => exact hSt
        have hFreshRev : ¬ (CompletedJoinGraph W r j0).Adj (W.source (W.reverse e_0)) (W.target (W.reverse e_0)) := by
          rw [W.source_reverse, W.target_reverse]; exact fun hA => hFresh0 hA.symm
        have hPendRev : PendingJoin W.toLinks (r.stateAt j0) (W.reverse e_0) := by
          rcases branch_has_pending_or_completed_join run hBrJ with hP | hC1 | hC2
          · exact hP
          · exfalso; obtain ⟨k', hk', hD'⟩ := hC1
            exact hFreshRev (Or.inl ⟨W.reverse e_0, rfl, rfl, k', hk', hD'⟩)
          · exfalso; obtain ⟨k', hk', hD'⟩ := hC2
            rw [W.reverse_reverse] at hD'
            exact hFresh0 (Or.inl ⟨e_0, rfl, rfl, k', hk', hD'⟩)
        obtain ⟨st_1, hst1LtJ, L_1, act_1, u_1, ev1, hAbs1, hQue1⟩ :=
          PendingJoin.has_earlier_staging run hPendRev
        have hRank1 : completedLevels W r j0 (W.source (W.reverse e_0)) = L_1 :=
          wave_boundary_connect_pending_no_rank_increase run distinct onePort (fun b _ => hCert b) hForestH
            j0 hj0LtH.le st_1 (W.reverse e_0) L_1 act_1 u_1 hst1LtJ ev1 hAbs1 hQue1 hFreshRev
        have hL1Eq : L_1 = l := by rw [← hRank1, W.source_reverse, hRankTgt0]
        rcases hL1Eq.symm with rfl
        exact hRefuteStg st_1 (W.reverse e_0) act_1 u_1 hst1LtJ ev1 hAbs1 hQue1
          (by rw [W.source_reverse]; exact hRTgt)
  have logicalCore : ∃ core birth, LogicalParticipationCore W r h i core birth ∧
      W.weight core = W.weight trace.parent := by
    obtain ⟨core, birth, name, prior, origin, attached⟩ :=
      wave_boundary_stored_core_has_completed_rank_origin run distinct onePort
        (le_refl h) (le_refl h) hCoreI (fun b _ => hCert b) hForestH
    exact ⟨core, birth, ⟨prior, hRankEq.symm ▸ origin, attached⟩, name⟩
  refine ⟨logicalCore, ?_⟩
  -- Now prove `(CompletedJoinGraph W r h).Preconnected`!
  by_contra hNotPre
  have hExCross : ∃ q : Port, (CompletedJoinGraph W r h).Reachable i (W.source q) ∧
      ¬ (CompletedJoinGraph W r h).Reachable i (W.target q) := by
    have hExOut : ∃ v, ¬ (CompletedJoinGraph W r h).Reachable i v := by
      by_contra hAll; push Not at hAll
      apply hNotPre; intro u v
      exact (hAll u).symm.trans (hAll v)
    obtain ⟨v, hvOut⟩ := hExOut
    obtain ⟨w⟩ := networkConnected i v
    have hWalkCross : ∀ {x y : Node}, W.graph.Walk x y →
        (CompletedJoinGraph W r h).Reachable i x →
        ¬ (CompletedJoinGraph W r h).Reachable i y →
        ∃ q : Port, (CompletedJoinGraph W r h).Reachable i (W.source q) ∧
          ¬ (CompletedJoinGraph W r h).Reachable i (W.target q) := by
      intro x y wx
      induction wx with
      | nil => intro hR hNot; exact (hNot hR).elim
      | @cons u1 u2 u3 hAdj rest ih =>
        intro hRu1 hNotU3
        by_cases hU2 : (CompletedJoinGraph W r h).Reachable i u2
        · exact ih hU2 hNotU3
        · obtain ⟨q, hs, ht⟩ := (W.adjacent_iff _ _).mp hAdj
          exact ⟨q, by rw [hs]; exact hRu1, by rw [ht]; exact hU2⟩
    exact hWalkCross w (Reachable.refl _) hvOut
  obtain ⟨q, hReachQ, hOutQ⟩ := hExCross
  have hCrossQ : ¬ (CompletedJoinGraph W r h).Reachable (W.source q) (W.target q) :=
    fun hR => hOutQ (hReachQ.trans hR)
  have hLinkedH : InitiatesUseCompletedLinks W r h :=
    fun z _ => (hCert z).ext.boundary.completedInitiate
  -- Helper: no `PendingJoin` at `m ≤ h` in `i`'s component of rank `l`!
  have hNoPendSameCore : ∀ {m : Nat} {p_m : Port}, m ≤ h →
      PendingJoin W.toLinks (r.stateAt m) p_m →
      ¬ (CompletedJoinGraph W r m).Adj (W.source p_m) (W.target p_m) →
      (CompletedJoinGraph W r h).Reachable i (W.source p_m) →
      completedLevels W r m (W.source p_m) = l → False := by
    intro m p_m hmLe hPend hFrM hReachM hRankM
    obtain ⟨st, hstLt, L_m, act_m, u_m, evSt, hAbsSt, hQueSt⟩ := PendingJoin.has_earlier_staging run hPend
    have hEqL := wave_boundary_connect_pending_no_rank_increase run distinct onePort
      (fun b _ => hCert b) hForestH m hmLe st p_m L_m act_m u_m hstLt evSt hAbsSt hQueSt hFrM
    have hLmEq : L_m = l := hEqL.symm.trans hRankM
    rcases hLmEq.symm with rfl
    have hLevSt : (r.stateAt st (.inl (W.source p_m))).level = l := by
      rcases actual_connect_generation run evSt hAbsSt hQueSt with
        ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
      · exfalso; have := hWake.2.2; omega
      · cases hCause with
        | wakingConnect hWake => exfalso; have := hWake.2.2; omega
        | wakingTest hWake => exfalso; have := hWake.2.2; omega
        | changeRoot hFol => exact hFol.2.2.symm
        | parentReport hFol _ _ _ => exact hFol.2.2.symm
    have hCoreNe : (r.stateAt st (.inl (W.source p_m))).core ≠ none := by
      intro hN; have := coreless_level_invariant.stateAt run st (W.source p_m) hN; omega
    cases hCSt : (r.stateAt st (.inl (W.source p_m))).core with
    | none => exact (hCoreNe hCSt).elim
    | some f_m =>
      have hfEq : f_m = f :=
        wave_boundary_same_completed_rank_same_core run distinct onePort
          (hstLt.le.trans hmLe) (le_refl h) (le_refl h) hCSt hCoreI hLevSt rfl
          hReachM.symm ((completedLevels_eq_of_reachable W hReachM).symm.trans hRankEq)
          (fun b _ => hCert b) hForestH
      subst hfEq
      exact hNoConnectStg st (lt_of_lt_of_le hstLt hmLe) p_m act_m u_m evSt hAbsSt hQueSt hCSt
  -- Call `trace.later_exit_is_pending_or_search_frontier` at `n := h`!
  rcases trace.later_exit_is_pending_or_search_frontier run distinct onePort hLocS hPeerS
      (le_refl h) hForestH hLinkedH (fun z _ => (hCert z).ext.boundary) hReachQ hCrossQ with
    hPendQ | ⟨front, hRepLt, _, hAncFront, hSnapLev⟩ | ⟨front, hRepLe, _, hAncFront, hSnapLev⟩
  · exact hNoPendSameCore (le_refl h) hPendQ (fun hA => hCrossQ hA.reachable) hReachQ
      ((completedLevels_eq_of_reachable W hReachQ).symm.trans hRankEq)
  · -- Local `SearchReportFrontier` to `(W.source trace.parent, h)` where `bestWeight(h, i) = none`!
    have hCompAcyc : (CompletedJoinGraph W r h).IsAcyclic :=
      hForestH.anti (completed_join_graph_le_branch W run h)
    have hReachFrontSrc : (CompletedJoinGraph W r h).Reachable i (W.source front.nextPort) := by
      have h1 : (CompletedJoinGraph W r h).Reachable (W.source trace.parent) (W.source front.parent) :=
        hAncFront.mono (completed_join_graph_mono W (front.notInInitialCut.trans front.beforeAnchor.le))
      have h2 : (CompletedJoinGraph W r h).Reachable i (W.source front.parent) := by
        simpa only [trace.owner] using h1
      rwa [front.owner]
    have hRankFrontEnd : completedLevels W r h (W.source front.nextPort) = l :=
      (completedLevels_eq_of_reachable W hReachFrontSrc).symm.trans hRankEq
    have hInstLtRep : front.snapshot.installed.installation < front.reportAt :=
      front.snapshot.installed.installedBeforeObservation
    have hLevInstSucc : (r.stateAt (front.snapshot.installed.installation + 1)
        (.inl (W.source front.parent))).level = l := by
      have hMeta := (metadata_preserved_without_installation run
        (Nat.succ_le_of_lt hInstLtRep) front.snapshot.installed.epoch).2.1
      exact hMeta.symm.trans hSnapLev
    have hNoJoinAtInst : ∀ p_j, ¬ JoinCompletedAt W.toLinks r p_j front.snapshot.installed.installation := by
      intro p_j ⟨_, _, _, ev_p, hd_p, _⟩
      obtain ⟨_, _, _, _, _, ev_i, hd_i⟩ := front.snapshot.installed.actual
      have hAct := congrArg (Option.map Prod.fst) (ev_p.symm.trans ev_i)
      simp only [Option.map_some] at hAct
      have hNodeEq : W.target p_j = W.source front.parent :=
        (PointToPoint.Action.internal.inj (Option.some.inj hAct)).1
      rw [hNodeEq] at hd_p
      cases congrArg Prod.snd (List.cons.inj (hd_p.symm.trans hd_i)).1
    have hGraphUnch : CompletedJoinGraph W r (front.snapshot.installed.installation + 1) =
        CompletedJoinGraph W r front.snapshot.installed.installation := by
      ext u v; constructor
      · intro hA
        rcases hA with ⟨e0, hs0, ht0, k0, hk0, hD0⟩ | ⟨e0, hs0, ht0, k0, hk0, hD0⟩
        · by_cases hLt : k0 < front.snapshot.installed.installation
          · exact Or.inl ⟨e0, hs0, ht0, k0, hLt, hD0⟩
          · exact (hNoJoinAtInst e0 (by rcases (show k0 = front.snapshot.installed.installation by omega) with rfl; exact hD0)).elim
        · by_cases hLt : k0 < front.snapshot.installed.installation
          · exact Or.inr ⟨e0, hs0, ht0, k0, hLt, hD0⟩
          · exact (hNoJoinAtInst e0 (by rcases (show k0 = front.snapshot.installed.installation by omega) with rfl; exact hD0)).elim
      · exact fun hA => completed_join_graph_mono W (Nat.le_succ _) hA
    have hRankFrontStart : completedLevels W r front.completedAt (W.source front.nextPort) = l := by
      have h1 : l ≤ completedLevels W r (front.snapshot.installed.installation + 1) (W.source front.nextPort) := by
        rw [front.owner, ← hLevInstSucc]
        exact (hCert (front.snapshot.installed.installation + 1)).ext.boundary.upper _
      have hEqInst := congrFun (completedLevels_at_unchanged_graph W hGraphUnch) (W.source front.nextPort)
      have hGe : l ≤ completedLevels W r front.completedAt (W.source front.nextPort) := by
        rw [hEqInst] at h1; exact h1.trans (completedLevels_mono W front.notInInitialCut _)
      have hLe : completedLevels W r front.completedAt (W.source front.nextPort) ≤ l :=
        hRankFrontEnd ▸ completedLevels_mono W front.beforeAnchor.le _
      omega
    have hLowTgt : completedLevels W r front.completedAt (W.target front.nextPort) <
        completedLevels W r front.completedAt (W.source front.nextPort) := by
      have hNoInc : completedLevels W r (front.completedAt + 1) (W.source front.nextPort) =
          completedLevels W r front.completedAt (W.source front.nextPort) := by
        have h1 : l ≤ completedLevels W r (front.completedAt + 1) (W.source front.nextPort) :=
          hRankFrontStart ▸ completedLevels_mono W (Nat.le_succ _) _
        have h2 : completedLevels W r (front.completedAt + 1) (W.source front.nextPort) ≤ l :=
          hRankFrontEnd ▸ completedLevels_mono W front.beforeAnchor _
        omega
      exact front.retained_component_has_higher_rank
        (start := W.source front.parent) (Reachable.refl _)
        (by rw [← front.owner]; exact hNoInc)
    have hPrevCert : ∀ j < front.completedAt, ∀ p_c, JoinCompletedAt W.toLinks r p_c j →
        ¬ (CompletedJoinGraph W r j).Adj (W.source p_c) (W.target p_c) →
        CompletedJoinCertificate W r j p_c :=
      fun j hj p_c hD hFr =>
        (certified_first_physical_connect run distinct onePort (hj.trans front.beforeAnchor)
          hD hFr hForestH (fun z _ => (hCert z).ext.boundary)).some.completedCut
    have hSuppRev : ∀ j < front.completedAt, ∀ tag t,
        r.events.get? j = some (.send (W.reverse front.nextPort) (.connect tag), t) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j)
          (W.target front.nextPort) (W.source front.nextPort) ∧
          tag = completedLevels W r j (W.target front.nextPort) := by
      intro j hj tag t evS
      obtain ⟨st, hstLtJ, act, u, evSt, hAbsSt, hWindow⟩ := sent_connect_has_staging_snapshot run evS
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
      have hStCert := (hCert st).ext.boundary.staging (W.reverse front.nextPort) tag
        ⟨act, u, evSt, hAbsSt, hQueSt, hFreshRevSt⟩
      have hRet := pending_minimum_and_level_survive_certified_interval W distinct hstLtJ.le
        hStCert.1 hFreshRevJ (fun k' _ hkJ => hPrevCert k' (hkJ.trans hj))
      simpa only [W.source_reverse, W.target_reverse] using
        And.intro hRet.1 (hStCert.2.trans hRet.2.symm)
    have hRepLtComp : front.reportAt < front.completedAt := by
      rcases front.late_remote_or_rank_lag run
          (fun z _ => (hCert z).ext.boundary.counts)
          (fun actor z _ hD => (hCert z).ext.boundary.origins actor hD)
          distinct hLowTgt hSuppRev hPrevCert with hLate | hRemote | hLag
      · exact hLate
      · exfalso
        obtain ⟨tag_r, u_r, tl_r, ev_r, hd_r, _⟩ := hRemote
        exact hNoPendSameCore front.beforeAnchor.le
          ⟨tag_r, Or.inr (Or.inr (by rw [hd_r]; exact List.mem_cons_self))⟩
          front.fresh hReachFrontSrc hRankFrontStart
      · exfalso
        have hInstLtComp : front.snapshot.installed.installation < front.completedAt := by
          rcases front.notInInitialCut.eq_or_lt with hEq | hLt
          · exfalso
            rcases front.complete with hFwd | hRev
            · exact hNoJoinAtInst front.nextPort (hEq ▸ hFwd)
            · exact hNoJoinAtInst (W.reverse front.nextPort) (hEq ▸ hRev)
          · exact hLt
        have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
        have hMono : ∀ d, (r.stateAt (front.snapshot.installed.installation + 1)
            (.inl (W.source front.nextPort))).level ≤
            (r.stateAt (front.snapshot.installed.installation + 1 + d)
            (.inl (W.source front.nextPort))).level := by
          intro d; induction d with
          | zero => exact le_refl _
          | succ d ih => exact ih.trans (hNoDrop _ _)
        have hM := hMono (front.completedAt - (front.snapshot.installed.installation + 1))
        have hSub : front.snapshot.installed.installation + 1 +
            (front.completedAt - (front.snapshot.installed.installation + 1)) = front.completedAt := by omega
        rw [hSub, front.owner] at hM
        rw [front.owner] at hLag hRankFrontStart
        omega
    rcases front.late_link_was_pending_or_reported run distinct hRepLtComp hForestH
        (fun z _ => (hCert z).ext.boundary.completedInitiate) with
      hPend | ⟨_, _, g, _, _, hContrib⟩
    · have hRankRep : completedLevels W r front.reportAt (W.source front.nextPort) = l := by
        have h1 : l ≤ completedLevels W r front.reportAt (W.source front.nextPort) := by
          rw [front.owner]
          change (r.stateAt h (.inl i)).level ≤ _
          rw [← hSnapLev]; exact (hCert front.reportAt).ext.boundary.upper _
        have h2 : completedLevels W r front.reportAt (W.source front.nextPort) ≤ l :=
          hRankFrontStart ▸ completedLevels_mono W hRepLtComp.le _
        omega
      exact hNoPendSameCore hRepLt.le hPend
        (fun hA => front.fresh (completed_join_graph_mono W hRepLtComp.le hA))
        hReachFrontSrc hRankRep
    · have hMin := hContrib.minimum_le run
      rw [trace.owner, trace.noCandidate] at hMin
      exact not_lt_of_ge hMin (WithTop.coe_lt_top (W.weight g))
  · -- Peer `SearchReportFrontier` to `(W.source (W.reverse trace.parent), trace.sendAt)` where `bestWeight = none`!
    have hSendLtH : trace.sendAt < h := trace.sendBeforeDelivery.trans trace.beforeHalt
    have hSnapLev' : (r.stateAt front.reportAt (.inl (W.source front.parent))).level = l :=
      hSnapLev.trans hLevEq
    have hEdgeH : (CompletedJoinGraph W r h).Adj i (W.target trace.parent) := by
      have h1 := trace.localInstall.completed_parent_link (fun z _ => (hCert z).ext.boundary.completedInitiate)
      rw [trace.owner] at h1
      exact completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le h1
    have hReachFrontSrc : (CompletedJoinGraph W r h).Reachable i (W.source front.nextPort) := by
      rw [front.owner]
      have h2 := hAncFront.mono (completed_join_graph_mono W (front.notInInitialCut.trans front.beforeAnchor.le))
      have hRev : W.source (W.reverse trace.parent) = W.target trace.parent := W.source_reverse _
      exact hEdgeH.reachable.trans (hRev ▸ h2)
    have hRankFrontEnd : completedLevels W r h (W.source front.nextPort) = l :=
      (completedLevels_eq_of_reachable W hReachFrontSrc).symm.trans hRankEq
    have hInstLtRep : front.snapshot.installed.installation < front.reportAt :=
      front.snapshot.installed.installedBeforeObservation
    have hLevInstSucc : (r.stateAt (front.snapshot.installed.installation + 1)
        (.inl (W.source front.parent))).level = l := by
      have hMeta := (metadata_preserved_without_installation run
        (Nat.succ_le_of_lt hInstLtRep) front.snapshot.installed.epoch).2.1
      exact hMeta.symm.trans hSnapLev'
    have hNoJoinAtInst : ∀ p_j, ¬ JoinCompletedAt W.toLinks r p_j front.snapshot.installed.installation := by
      intro p_j ⟨_, _, _, ev_p, hd_p, _⟩
      obtain ⟨_, _, _, _, _, ev_i, hd_i⟩ := front.snapshot.installed.actual
      have hAct := congrArg (Option.map Prod.fst) (ev_p.symm.trans ev_i)
      simp only [Option.map_some] at hAct
      have hNodeEq : W.target p_j = W.source front.parent :=
        (PointToPoint.Action.internal.inj (Option.some.inj hAct)).1
      rw [hNodeEq] at hd_p
      cases congrArg Prod.snd (List.cons.inj (hd_p.symm.trans hd_i)).1
    have hGraphUnch : CompletedJoinGraph W r (front.snapshot.installed.installation + 1) =
        CompletedJoinGraph W r front.snapshot.installed.installation := by
      ext u v; constructor
      · intro hA
        rcases hA with ⟨e0, hs0, ht0, k0, hk0, hD0⟩ | ⟨e0, hs0, ht0, k0, hk0, hD0⟩
        · by_cases hLt : k0 < front.snapshot.installed.installation
          · exact Or.inl ⟨e0, hs0, ht0, k0, hLt, hD0⟩
          · exact (hNoJoinAtInst e0 (by rcases (show k0 = front.snapshot.installed.installation by omega) with rfl; exact hD0)).elim
        · by_cases hLt : k0 < front.snapshot.installed.installation
          · exact Or.inr ⟨e0, hs0, ht0, k0, hLt, hD0⟩
          · exact (hNoJoinAtInst e0 (by rcases (show k0 = front.snapshot.installed.installation by omega) with rfl; exact hD0)).elim
      · exact fun hA => completed_join_graph_mono W (Nat.le_succ _) hA
    have hRankFrontStart : completedLevels W r front.completedAt (W.source front.nextPort) = l := by
      have h1 : l ≤ completedLevels W r (front.snapshot.installed.installation + 1) (W.source front.nextPort) := by
        rw [front.owner, ← hLevInstSucc]
        exact (hCert (front.snapshot.installed.installation + 1)).ext.boundary.upper _
      have hEqInst := congrFun (completedLevels_at_unchanged_graph W hGraphUnch) (W.source front.nextPort)
      have hGe : l ≤ completedLevels W r front.completedAt (W.source front.nextPort) := by
        rw [hEqInst] at h1; exact h1.trans (completedLevels_mono W front.notInInitialCut _)
      have hLe : completedLevels W r front.completedAt (W.source front.nextPort) ≤ l :=
        hRankFrontEnd ▸ completedLevels_mono W front.beforeAnchor.le _
      omega
    have hLowTgt : completedLevels W r front.completedAt (W.target front.nextPort) <
        completedLevels W r front.completedAt (W.source front.nextPort) := by
      have hNoInc : completedLevels W r (front.completedAt + 1) (W.source front.nextPort) =
          completedLevels W r front.completedAt (W.source front.nextPort) := by
        have h1 : l ≤ completedLevels W r (front.completedAt + 1) (W.source front.nextPort) :=
          hRankFrontStart ▸ completedLevels_mono W (Nat.le_succ _) _
        have h2 : completedLevels W r (front.completedAt + 1) (W.source front.nextPort) ≤ l :=
          hRankFrontEnd ▸ completedLevels_mono W front.beforeAnchor _
        omega
      exact front.retained_component_has_higher_rank
        (start := W.source front.parent) (Reachable.refl _)
        (by rw [← front.owner]; exact hNoInc)
    have hPrevCert : ∀ j < front.completedAt, ∀ p_c, JoinCompletedAt W.toLinks r p_c j →
        ¬ (CompletedJoinGraph W r j).Adj (W.source p_c) (W.target p_c) →
        CompletedJoinCertificate W r j p_c :=
      fun j hj p_c hD hFr =>
        (certified_first_physical_connect run distinct onePort (hj.trans front.beforeAnchor)
          hD hFr hForestH (fun z _ => (hCert z).ext.boundary)).some.completedCut
    have hSuppRev : ∀ j < front.completedAt, ∀ tag t,
        r.events.get? j = some (.send (W.reverse front.nextPort) (.connect tag), t) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r j)
          (W.target front.nextPort) (W.source front.nextPort) ∧
          tag = completedLevels W r j (W.target front.nextPort) := by
      intro j hj tag t evS
      obtain ⟨st, hstLtJ, act, u, evSt, hAbsSt, hWindow⟩ := sent_connect_has_staging_snapshot run evS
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
      have hStCert := (hCert st).ext.boundary.staging (W.reverse front.nextPort) tag
        ⟨act, u, evSt, hAbsSt, hQueSt, hFreshRevSt⟩
      have hRet := pending_minimum_and_level_survive_certified_interval W distinct hstLtJ.le
        hStCert.1 hFreshRevJ (fun k' _ hkJ => hPrevCert k' (hkJ.trans hj))
      simpa only [W.source_reverse, W.target_reverse] using
        And.intro hRet.1 (hStCert.2.trans hRet.2.symm)
    have hRepLtComp : front.reportAt < front.completedAt := by
      rcases front.late_remote_or_rank_lag run
          (fun z _ => (hCert z).ext.boundary.counts)
          (fun actor z _ hD => (hCert z).ext.boundary.origins actor hD)
          distinct hLowTgt hSuppRev hPrevCert with hLate | hRemote | hLag
      · exact hLate
      · exfalso
        obtain ⟨tag_r, u_r, tl_r, ev_r, hd_r, _⟩ := hRemote
        exact hNoPendSameCore front.beforeAnchor.le
          ⟨tag_r, Or.inr (Or.inr (by rw [hd_r]; exact List.mem_cons_self))⟩
          front.fresh hReachFrontSrc hRankFrontStart
      · exfalso
        have hInstLtComp : front.snapshot.installed.installation < front.completedAt := by
          rcases front.notInInitialCut.eq_or_lt with hEq | hLt
          · exfalso
            rcases front.complete with hFwd | hRev
            · exact hNoJoinAtInst front.nextPort (hEq ▸ hFwd)
            · exact hNoJoinAtInst (W.reverse front.nextPort) (hEq ▸ hRev)
          · exact hLt
        have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
        have hMono : ∀ d, (r.stateAt (front.snapshot.installed.installation + 1)
            (.inl (W.source front.nextPort))).level ≤
            (r.stateAt (front.snapshot.installed.installation + 1 + d)
            (.inl (W.source front.nextPort))).level := by
          intro d; induction d with
          | zero => exact le_refl _
          | succ d ih => exact ih.trans (hNoDrop _ _)
        have hM := hMono (front.completedAt - (front.snapshot.installed.installation + 1))
        have hSub : front.snapshot.installed.installation + 1 +
            (front.completedAt - (front.snapshot.installed.installation + 1)) = front.completedAt := by omega
        rw [hSub, front.owner] at hM
        rw [front.owner] at hLag hRankFrontStart
        omega
    rcases front.late_link_was_pending_or_reported run distinct hRepLtComp hForestH
        (fun z _ => (hCert z).ext.boundary.completedInitiate) with
      hPend | ⟨_, _, g, _, _, hContrib⟩
    · have hRankRep : completedLevels W r front.reportAt (W.source front.nextPort) = l := by
        have h1 : l ≤ completedLevels W r front.reportAt (W.source front.nextPort) := by
          rw [front.owner, ← hSnapLev']; exact (hCert front.reportAt).ext.boundary.upper _
        have h2 : completedLevels W r front.reportAt (W.source front.nextPort) ≤ l :=
          hRankFrontStart ▸ completedLevels_mono W hRepLtComp.le _
        omega
      exact hNoPendSameCore (hRepLe.trans hSendLtH.le) hPend
        (fun hA => front.fresh (completed_join_graph_mono W hRepLtComp.le hA))
        hReachFrontSrc hRankRep
    · have hMin := hContrib.minimum_le run
      have hPeerBW := (sent_report_has_ready_minimum run trace.sent).1
      rw [hPeerBW] at hMin
      exact not_lt_of_ge hMin (WithTop.coe_lt_top (W.weight g))


/-- **Global unconditional `haltImpliesConnected`**: if any node `i` is in `.halted`
at step `k`, then `CompletedJoinGraph W r k` is preconnected (spans the entire network). -/
theorem haltImpliesConnected_global [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {T : SimpleGraph Node}
    (networkConnected : W.graph.Connected)
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    ∀ k i, (r.stateAt k (.inl i)).phase = .halted → (CompletedJoinGraph W r k).Preconnected := by
  intro k i hHaltedK
  -- Trivial case: `i` has no incident ports → graph has only 1 node `i`!
  by_cases hInc : W.incident i = []
  · intro u v
    have hEqI : ∀ x, x = i := by
      intro x
      by_contra hNe
      obtain ⟨w⟩ := networkConnected i x
      cases w with
      | nil => exact hNe rfl
      | @cons _ y _ hAdj _ =>
        obtain ⟨e, hs, _⟩ := (W.adjacent_iff _ _).mp hAdj
        have hMem : e ∈ W.incident i := (W.incident_exact i e).mpr hs
        rw [hInc] at hMem
        cases hMem
    rw [hEqI u, hEqI v]
  -- Find the earliest step `h < k` where `i` transitions into `.halted`.
  have hExHalt : ∃ m, (r.stateAt m (.inl i)).phase = .halted := ⟨k, hHaltedK⟩
  classical
  let m0 := Nat.find hExHalt
  have hm0Halt : (r.stateAt m0 (.inl i)).phase = .halted := Nat.find_spec hExHalt
  have hm0LeK : m0 ≤ k := Nat.find_min' hExHalt hHaltedK
  have hm0Pos : 0 < m0 := by
    by_contra h0
    have hEq : m0 = 0 := by omega
    rw [hEq] at hm0Halt
    have hInit := run.1 (.inl i)
    have hAsl : (r.stateAt 0 (.inl i)).phase = .asleep := by
      change (r.start (.inl i)).phase = .asleep
      rw [hInit]; rfl
    rw [hAsl] at hm0Halt
    cases hm0Halt
  set h := m0 - 1
  have hh1 : h + 1 = m0 := by omega
  have hhLtK : h < k := by omega
  have hActH : (r.stateAt h (.inl i)).phase ≠ .halted :=
    Nat.find_min hExHalt (by omega)
  have hHaltsH : (r.stateAt (h + 1) (.inl i)).phase = .halted := hh1 ▸ hm0Halt
  obtain ⟨trace⟩ := physical_halt_has_report_parent_epochs run hInc hActH hHaltsH
  have atHalt := (trace.spanning_and_core_global run networkConnected minimum distinct onePort).2
  intro u v
  exact (atHalt u v).mono (completed_join_graph_mono W hhLtK.le)

end DistributedAlgorithms.GHS.Protocol


import DistributedAlgorithms.MutualExclusion.ExecutiveME
import DistributedAlgorithms.IOA.Simulation

/-! An initialized five-user execution through an executive sweep of a newly free cell. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME
open IOA SharedMemory.LocalReplay

private def cyclicUsers : Collection (signature 5) where
  User _ := Region
  region r := r
  start r := r = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal a _ _ := nomatch a
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent a := nomatch a

private def asConfig (s : LocalConfig 5) : Config cyclicUsers :=
  (⟨s.proc, fun _ => s.cell⟩, fun i => (s.proc i).pc.region)

private abbrev system := closed (machine 5) cyclicUsers

private theorem initial : system.initial (asConfig (initLocalConfig 5)) := by
  exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

private theorem witnessAccess (i : Fin 5) (s : LocalConfig 5) (q : ProcState)
    (w : CellVal 5) (h : accessOutcome .step (s.proc i) s.cell q w)
    (hr : q.pc.region = (s.proc i).pc.region) :
    system.step (asConfig s) ⟨i, .access .cell .step⟩ (asConfig ⟨updateProc s.proc i q, w⟩) := by
  refine ⟨⟨⟨h.1, ?_, fun x hx => by cases x; exact (hx rfl).elim⟩, ?_⟩, ?_, ?_⟩
  · change accessOutcome .step (s.proc i) s.cell (updateProc s.proc i q i) w
    simpa [updateProc] using h
  · intro j hj
    change updateProc s.proc i q j = s.proc j
    exact ite_eq_right hj
  · change (updateProc s.proc i q i).pc.region = (s.proc i).pc.region
    simpa [updateProc] using hr
  · intro j hj
    change (updateProc s.proc i q j).pc.region = (s.proc j).pc.region
    simp [updateProc, hj]

private theorem witnessInput (i : Fin 5) (s : LocalConfig 5) (b : Request) (q : ProcState)
    (h : portStep (d := .input) b (s.proc i) q)
    (src : (s.proc i).pc.region = b.source) (dst : q.pc.region = b.target) :
    system.step (asConfig s) ⟨i, .port .input b⟩
      (asConfig ⟨updateProc s.proc i q, s.cell⟩) := by
  refine ⟨⟨⟨?_, rfl⟩, ?_⟩, ⟨src, ?_⟩, ?_⟩
  · change portStep (d := .input) b (s.proc i) (updateProc s.proc i q i)
    simpa [updateProc] using h
  · intro j hj
    change updateProc s.proc i q j = s.proc j
    exact ite_eq_right hj
  · change (updateProc s.proc i q i).pc.region = b.target
    simpa [updateProc] using dst
  · intro j hj
    change (updateProc s.proc i q j).pc.region = (s.proc j).pc.region
    simp [updateProc, hj]

private theorem witnessOutput (i : Fin 5) (s : LocalConfig 5) (b : Reply) (q : ProcState)
    (h : portStep (d := .output) b (s.proc i) q) (dst : q.pc.region = b.target) :
    system.step (asConfig s) ⟨i, .port .output b⟩
      (asConfig ⟨updateProc s.proc i q, s.cell⟩) := by
  refine ⟨⟨⟨?_, rfl⟩, ?_⟩, ?_, ?_⟩
  · change portStep (d := .output) b (s.proc i) (updateProc s.proc i q i)
    simpa [updateProc] using h
  · intro j hj
    change updateProc s.proc i q j = s.proc j
    exact ite_eq_right hj
  · change (updateProc s.proc i q i).pc.region = b.target
    simpa [updateProc] using dst
  · intro j hj
    change (updateProc s.proc i q j).pc.region = (s.proc j).pc.region
    simp [updateProc, hj]

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private def p0 : Fin 5 := 0
private def p1 : Fin 5 := 1
private def p2 : Fin 5 := 2
private def p3 : Fin 5 := 3
private def p4 : Fin 5 := 4

private def waitingStart : LocalConfig 5 :=
  ⟨fun i => match i.val with
    | 0 => ⟨.inCrit, 1, 0, 0, 0, none⟩
    | 1 => ⟨.buf, 0, 0, 0, 0, none⟩
    | _ => initProc, .count (finZero 5)⟩

private theorem fixtureStatesEq {s t : LocalConfig 5}
    (h0 : s.proc p0 = t.proc p0) (h1 : s.proc p1 = t.proc p1)
    (h2 : s.proc p2 = t.proc p2) (h3 : s.proc p3 = t.proc p3)
    (h4 : s.proc p4 = t.proc p4) (hw : s.cell = t.cell) : s = t := by
  have hp : s.proc = t.proc := by
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
  cases s
  cases t
  congr


private def fixtureSnapshot (a b c d e : ProcState) (cell : CellVal 5) : LocalConfig 5 :=
  ⟨fun i => match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e, cell⟩

theorem initialized_waiting_start :
    ∃ actions, Execution system (asConfig (initLocalConfig 5)) actions (asConfig waitingStart) := by
  let s0 : LocalConfig 5 := fixtureSnapshot initProc initProc initProc initProc initProc .idle
  let h0 : Execution system (asConfig s0) [] (asConfig s0) := .nil _
  let s1 : LocalConfig 5 := fixtureSnapshot initProc initProc ⟨.enter, 0, 0, 0, 0, none⟩ initProc initProc .idle
  have step1 : system.step (asConfig s0) ⟨p2, .port .input .tryEntry⟩ (asConfig s1) := by
    have e : (⟨updateProc s0.proc p2 (s1.proc p2), s0.cell⟩ : LocalConfig 5) = s1 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p2 s0 .tryEntry (s1.proc p2) rfl rfl rfl
  have h1 := h0.snoc step1
  let s2 : LocalConfig 5 := fixtureSnapshot initProc initProc ⟨.emitCrit, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step2 : system.step (asConfig s1) ⟨p2, .access .cell .step⟩ (asConfig s2) := by
    have e : (⟨updateProc s1.proc p2 (s2.proc p2), s2.cell⟩ : LocalConfig 5) = s2 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s1 (s2.proc p2) s2.cell ⟨rfl, rfl⟩ rfl
  have h2 := h1.snoc step2
  let s3 : LocalConfig 5 := fixtureSnapshot initProc initProc ⟨.inCrit, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step3 : system.step (asConfig s2) ⟨p2, .port .output .grant⟩ (asConfig s3) := by
    have e : (⟨updateProc s2.proc p2 (s3.proc p2), s2.cell⟩ : LocalConfig 5) = s3 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p2 s2 .grant (s3.proc p2) ⟨rfl, rfl⟩ rfl
  have h3 := h2.snoc step3
  let s4 : LocalConfig 5 := fixtureSnapshot ⟨.enter, 0, 0, 0, 0, none⟩ initProc ⟨.inCrit, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step4 : system.step (asConfig s3) ⟨p0, .port .input .tryEntry⟩ (asConfig s4) := by
    have e : (⟨updateProc s3.proc p0 (s4.proc p0), s3.cell⟩ : LocalConfig 5) = s4 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p0 s3 .tryEntry (s4.proc p0) rfl rfl rfl
  have h4 := h3.snoc step4
  let s5 : LocalConfig 5 := fixtureSnapshot ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.inCrit, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨1, by decide⟩)
  have step5 : system.step (asConfig s4) ⟨p0, .access .cell .step⟩ (asConfig s5) := by
    have e : (⟨updateProc s4.proc p0 (s5.proc p0), s5.cell⟩ : LocalConfig 5) = s5 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s4 (s5.proc p0) s5.cell ⟨rfl, rfl⟩ rfl
  have h5 := h4.snoc step5
  let s6 : LocalConfig 5 := fixtureSnapshot ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.supCheck, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨1, by decide⟩)
  have step6 : system.step (asConfig s5) ⟨p2, .port .input .release⟩ (asConfig s6) := by
    have e : (⟨updateProc s5.proc p2 (s6.proc p2), s5.cell⟩ : LocalConfig 5) = s6 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p2 s5 .release (s6.proc p2) rfl rfl rfl
  have h6 := h5.snoc step6
  let s7 : LocalConfig 5 := fixtureSnapshot ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.supCheck, 1, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step7 : system.step (asConfig s6) ⟨p2, .access .cell .step⟩ (asConfig s7) := by
    have e : (⟨updateProc s6.proc p2 (s7.proc p2), s7.cell⟩ : LocalConfig 5) = s7 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s6 (s7.proc p2) s7.cell ⟨rfl, rfl⟩ rfl
  have h7 := h6.snoc step7
  let s8 : LocalConfig 5 := fixtureSnapshot ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.supWaitAckMain, 0, 0, 0, 0, none⟩ initProc initProc (.msg .enterMain)
  have step8 : system.step (asConfig s7) ⟨p2, .access .cell .step⟩ (asConfig s8) := by
    have e : (⟨updateProc s7.proc p2 (s8.proc p2), s8.cell⟩ : LocalConfig 5) = s8 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s7 (s8.proc p2) s8.cell ⟨rfl, rfl⟩ rfl
  have h8 := h7.snoc step8
  let s9 : LocalConfig 5 := fixtureSnapshot ⟨.main, 0, 0, 0, 0, none⟩ initProc ⟨.supWaitAckMain, 0, 0, 0, 0, none⟩ initProc initProc (.msg .ackMain)
  have step9 : system.step (asConfig s8) ⟨p0, .access .cell .step⟩ (asConfig s9) := by
    have e : (⟨updateProc s8.proc p0 (s9.proc p0), s9.cell⟩ : LocalConfig 5) = s9 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s8 (s9.proc p0) s9.cell ⟨rfl, rfl⟩ rfl
  have h9 := h8.snoc step9
  let s10 : LocalConfig 5 := fixtureSnapshot ⟨.main, 0, 0, 0, 0, none⟩ initProc ⟨.supDrain, 0, 1, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step10 : system.step (asConfig s9) ⟨p2, .access .cell .step⟩ (asConfig s10) := by
    have e : (⟨updateProc s9.proc p2 (s10.proc p2), s10.cell⟩ : LocalConfig 5) = s10 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s9 (s10.proc p2) s10.cell ⟨rfl, rfl⟩ rfl
  have h10 := h9.snoc step10
  let s11 : LocalConfig 5 := fixtureSnapshot ⟨.main, 0, 0, 0, 0, none⟩ initProc ⟨.supWaitAckCrit, 0, 0, 0, 0, none⟩ initProc initProc (.msg .enterCrit)
  have step11 : system.step (asConfig s10) ⟨p2, .access .cell .step⟩ (asConfig s11) := by
    have e : (⟨updateProc s10.proc p2 (s11.proc p2), s11.cell⟩ : LocalConfig 5) = s11 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s10 (s11.proc p2) s11.cell ⟨rfl, rfl⟩ rfl
  have h11 := h10.snoc step11
  let s12 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 0, 0, 0, 0, none⟩ initProc ⟨.supWaitAckCrit, 0, 0, 0, 0, none⟩ initProc initProc (.msg .ackCrit)
  have step12 : system.step (asConfig s11) ⟨p0, .access .cell .step⟩ (asConfig s12) := by
    have e : (⟨updateProc s11.proc p0 (s12.proc p0), s12.cell⟩ : LocalConfig 5) = s12 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s11 (s12.proc p0) s12.cell ⟨rfl, rfl⟩ rfl
  have h12 := h11.snoc step12
  let s13 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 0, 0, 0, 0, none⟩ initProc ⟨.supSend, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step13 : system.step (asConfig s12) ⟨p2, .access .cell .step⟩ (asConfig s13) := by
    have e : (⟨updateProc s12.proc p2 (s13.proc p2), s13.cell⟩ : LocalConfig 5) = s13 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s12 (s13.proc p2) s13.cell ⟨rfl, rfl⟩ rfl
  have h13 := h12.snoc step13
  let s14 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.enter, 0, 0, 0, 0, none⟩ ⟨.supSend, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step14 : system.step (asConfig s13) ⟨p1, .port .input .tryEntry⟩ (asConfig s14) := by
    have e : (⟨updateProc s13.proc p1 (s14.proc p1), s13.cell⟩ : LocalConfig 5) = s14 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p1 s13 .tryEntry (s14.proc p1) rfl rfl rfl
  have h14 := h13.snoc step14
  let s15 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supSend, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨1, by decide⟩)
  have step15 : system.step (asConfig s14) ⟨p1, .access .cell .step⟩ (asConfig s15) := by
    have e : (⟨updateProc s14.proc p1 (s15.proc p1), s15.cell⟩ : LocalConfig 5) = s15 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p1 s14 (s15.proc p1) s15.cell ⟨rfl, rfl⟩ rfl
  have h15 := h14.snoc step15
  let s16 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supSend, 1, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step16 : system.step (asConfig s15) ⟨p2, .access .cell .step⟩ (asConfig s16) := by
    have e : (⟨updateProc s15.proc p2 (s16.proc p2), s16.cell⟩ : LocalConfig 5) = s16 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s15 (s16.proc p2) s16.cell ⟨rfl, rfl⟩ rfl
  have h16 := h15.snoc step16
  let s17 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supWaitAckXfer, 0, 0, 0, 0, none⟩ initProc initProc (.msg .incBuf)
  have step17 : system.step (asConfig s16) ⟨p2, .access .cell .step⟩ (asConfig s17) := by
    have e : (⟨updateProc s16.proc p2 (s17.proc p2), s17.cell⟩ : LocalConfig 5) = s17 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s16 (s17.proc p2) s17.cell ⟨rfl, rfl⟩ rfl
  have h17 := h16.snoc step17
  let s18 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supWaitAckXfer, 0, 0, 0, 0, none⟩ initProc initProc (.msg .ackXfer)
  have step18 : system.step (asConfig s17) ⟨p0, .access .cell .step⟩ (asConfig s18) := by
    have e : (⟨updateProc s17.proc p0 (s18.proc p0), s18.cell⟩ : LocalConfig 5) = s18 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s17 (s18.proc p0) s18.cell ⟨rfl, rfl⟩ rfl
  have h18 := h17.snoc step18
  let s19 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supSend, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step19 : system.step (asConfig s18) ⟨p2, .access .cell .step⟩ (asConfig s19) := by
    have e : (⟨updateProc s18.proc p2 (s19.proc p2), s19.cell⟩ : LocalConfig 5) = s19 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s18 (s19.proc p2) s19.cell ⟨rfl, rfl⟩ rfl
  have h19 := h18.snoc step19
  let s20 : LocalConfig 5 := fixtureSnapshot ⟨.recvState, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.emitRem, 0, 0, 0, 0, none⟩ initProc initProc (.msg .handoffDone)
  have step20 : system.step (asConfig s19) ⟨p2, .access .cell .step⟩ (asConfig s20) := by
    have e : (⟨updateProc s19.proc p2 (s20.proc p2), s20.cell⟩ : LocalConfig 5) = s20 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s19 (s20.proc p2) s20.cell ⟨rfl, rfl⟩ rfl
  have h20 := h19.snoc step20
  let s21 : LocalConfig 5 := fixtureSnapshot ⟨.emitCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.emitRem, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step21 : system.step (asConfig s20) ⟨p0, .access .cell .step⟩ (asConfig s21) := by
    have e : (⟨updateProc s20.proc p0 (s21.proc p0), s21.cell⟩ : LocalConfig 5) = s21 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s20 (s21.proc p0) s21.cell ⟨rfl, rfl⟩ rfl
  have h21 := h20.snoc step21
  let s22 : LocalConfig 5 := fixtureSnapshot ⟨.emitCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc initProc initProc (.count ⟨0, by decide⟩)
  have step22 : system.step (asConfig s21) ⟨p2, .port .output .done⟩ (asConfig s22) := by
    have e : (⟨updateProc s21.proc p2 (s22.proc p2), s21.cell⟩ : LocalConfig 5) = s22 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p2 s21 .done (s22.proc p2) ⟨rfl, rfl⟩ rfl
  have h22 := h21.snoc step22
  let s23 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc initProc initProc (.count ⟨0, by decide⟩)
  have step23 : system.step (asConfig s22) ⟨p0, .port .output .grant⟩ (asConfig s23) := by
    have e : (⟨updateProc s22.proc p0 (s23.proc p0), s22.cell⟩ : LocalConfig 5) = s23 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p0 s22 .grant (s23.proc p0) ⟨rfl, rfl⟩ rfl
  have h23 := h22.snoc step23
  have start : s0 = initLocalConfig 5 := fixtureStatesEq rfl rfl rfl rfl rfl rfl
  have finish : s23 = waitingStart := fixtureStatesEq rfl rfl rfl rfl rfl rfl
  have path := start ▸ finish ▸ h23
  exact ⟨_, path⟩


theorem reserved_sweep_before_grant :
    ∃ stop granted : Config cyclicUsers,
      Reachable (machine 5) cyclicUsers stop ∧ Reachable (machine 5) cyclicUsers granted ∧
      (stop.1.proc p4).pc = .execOwnFree ∧ stop.1.heap .cell = .msg .sleep ∧
      (∀ t, ¬ system.step stop ⟨p4, .port .output .grant⟩ t) ∧
      (granted.1.proc p4).pc = .inCrit ∧ (granted.1.proc p1).pc = .asleep ∧
      (granted.1.proc p4).sleepers = 2 := by
  let s0 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc initProc initProc (.count ⟨0, by decide⟩)
  let h0 : Execution system (asConfig s0) [] (asConfig s0) := .nil _
  let s1 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc initProc initProc (.count ⟨0, by decide⟩)
  have step1 : system.step (asConfig s0) ⟨p1, .access .cell .step⟩ (asConfig s1) := by
    have e : (⟨updateProc s0.proc p1 (s1.proc p1), s1.cell⟩ : LocalConfig 5) = s1 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p1 s0 (s1.proc p1) s1.cell ⟨rfl, rfl⟩ rfl
  have h1 := h0.snoc step1
  let s2 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.enter, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨0, by decide⟩)
  have step2 : system.step (asConfig s1) ⟨p2, .port .input .tryEntry⟩ (asConfig s2) := by
    have e : (⟨updateProc s1.proc p2 (s2.proc p2), s1.cell⟩ : LocalConfig 5) = s2 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p2 s1 .tryEntry (s2.proc p2) rfl rfl rfl
  have h2 := h1.snoc step2
  let s3 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc initProc (.count ⟨1, by decide⟩)
  have step3 : system.step (asConfig s2) ⟨p2, .access .cell .step⟩ (asConfig s3) := by
    have e : (⟨updateProc s2.proc p2 (s3.proc p2), s3.cell⟩ : LocalConfig 5) = s3 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s2 (s3.proc p2) s3.cell ⟨rfl, rfl⟩ rfl
  have h3 := h2.snoc step3
  let s4 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.enter, 0, 0, 0, 0, none⟩ initProc (.count ⟨1, by decide⟩)
  have step4 : system.step (asConfig s3) ⟨p3, .port .input .tryEntry⟩ (asConfig s4) := by
    have e : (⟨updateProc s3.proc p3 (s4.proc p3), s3.cell⟩ : LocalConfig 5) = s4 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p3 s3 .tryEntry (s4.proc p3) rfl rfl rfl
  have h4 := h3.snoc step4
  let s5 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc (.count ⟨2, by decide⟩)
  have step5 : system.step (asConfig s4) ⟨p3, .access .cell .step⟩ (asConfig s5) := by
    have e : (⟨updateProc s4.proc p3 (s5.proc p3), s5.cell⟩ : LocalConfig 5) = s5 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p3 s4 (s5.proc p3) s5.cell ⟨rfl, rfl⟩ rfl
  have h5 := h4.snoc step5
  let s6 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.enter, 0, 0, 0, 0, none⟩ (.count ⟨2, by decide⟩)
  have step6 : system.step (asConfig s5) ⟨p4, .port .input .tryEntry⟩ (asConfig s6) := by
    have e : (⟨updateProc s5.proc p4 (s6.proc p4), s5.cell⟩ : LocalConfig 5) = s6 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p4 s5 .tryEntry (s6.proc p4) rfl rfl rfl
  have h6 := h5.snoc step6
  let s7 : LocalConfig 5 := fixtureSnapshot ⟨.inCrit, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.count ⟨0, by decide⟩)
  have step7 : system.step (asConfig s6) ⟨p4, .access .cell .step⟩ (asConfig s7) := by
    have e : (⟨updateProc s6.proc p4 (s7.proc p4), s7.cell⟩ : LocalConfig 5) = s7 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p4 s6 (s7.proc p4) s7.cell ⟨rfl, rfl⟩ rfl
  have h7 := h6.snoc step7
  let s8 : LocalConfig 5 := fixtureSnapshot ⟨.supCheck, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.count ⟨0, by decide⟩)
  have step8 : system.step (asConfig s7) ⟨p0, .port .input .release⟩ (asConfig s8) := by
    have e : (⟨updateProc s7.proc p0 (s8.proc p0), s7.cell⟩ : LocalConfig 5) = s8 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p0 s7 .release (s8.proc p0) rfl rfl rfl
  have h8 := h7.snoc step8
  let s9 : LocalConfig 5 := fixtureSnapshot ⟨.supWaitAckMain, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.msg .enterMain)
  have step9 : system.step (asConfig s8) ⟨p0, .access .cell .step⟩ (asConfig s9) := by
    have e : (⟨updateProc s8.proc p0 (s9.proc p0), s9.cell⟩ : LocalConfig 5) = s9 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s8 (s9.proc p0) s9.cell ⟨rfl, rfl⟩ rfl
  have h9 := h8.snoc step9
  let s10 : LocalConfig 5 := fixtureSnapshot ⟨.supWaitAckMain, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.main, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.msg .ackMain)
  have step10 : system.step (asConfig s9) ⟨p2, .access .cell .step⟩ (asConfig s10) := by
    have e : (⟨updateProc s9.proc p2 (s10.proc p2), s10.cell⟩ : LocalConfig 5) = s10 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s9 (s10.proc p2) s10.cell ⟨rfl, rfl⟩ rfl
  have h10 := h9.snoc step10
  let s11 : LocalConfig 5 := fixtureSnapshot ⟨.supDrain, 0, 1, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.main, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.count ⟨0, by decide⟩)
  have step11 : system.step (asConfig s10) ⟨p0, .access .cell .step⟩ (asConfig s11) := by
    have e : (⟨updateProc s10.proc p0 (s11.proc p0), s11.cell⟩ : LocalConfig 5) = s11 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s10 (s11.proc p0) s11.cell ⟨rfl, rfl⟩ rfl
  have h11 := h10.snoc step11
  let s12 : LocalConfig 5 := fixtureSnapshot ⟨.supWaitAckCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.main, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.msg .enterCrit)
  have step12 : system.step (asConfig s11) ⟨p0, .access .cell .step⟩ (asConfig s12) := by
    have e : (⟨updateProc s11.proc p0 (s12.proc p0), s12.cell⟩ : LocalConfig 5) = s12 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s11 (s12.proc p0) s12.cell ⟨rfl, rfl⟩ rfl
  have h12 := h11.snoc step12
  let s13 : LocalConfig 5 := fixtureSnapshot ⟨.supWaitAckCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.msg .ackCrit)
  have step13 : system.step (asConfig s12) ⟨p2, .access .cell .step⟩ (asConfig s13) := by
    have e : (⟨updateProc s12.proc p2 (s13.proc p2), s13.cell⟩ : LocalConfig 5) = s13 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s12 (s13.proc p2) s13.cell ⟨rfl, rfl⟩ rfl
  have h13 := h12.snoc step13
  let s14 : LocalConfig 5 := fixtureSnapshot ⟨.supSend, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.count ⟨0, by decide⟩)
  have step14 : system.step (asConfig s13) ⟨p0, .access .cell .step⟩ (asConfig s14) := by
    have e : (⟨updateProc s13.proc p0 (s14.proc p0), s14.cell⟩ : LocalConfig 5) = s14 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s13 (s14.proc p0) s14.cell ⟨rfl, rfl⟩ rfl
  have h14 := h13.snoc step14
  let s15 : LocalConfig 5 := fixtureSnapshot ⟨.emitRem, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.msg .handoffDone)
  have step15 : system.step (asConfig s14) ⟨p0, .access .cell .step⟩ (asConfig s15) := by
    have e : (⟨updateProc s14.proc p0 (s15.proc p0), s15.cell⟩ : LocalConfig 5) = s15 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s14 (s15.proc p0) s15.cell ⟨rfl, rfl⟩ rfl
  have h15 := h14.snoc step15
  let s16 : LocalConfig 5 := fixtureSnapshot ⟨.emitRem, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.emitCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.count ⟨0, by decide⟩)
  have step16 : system.step (asConfig s15) ⟨p2, .access .cell .step⟩ (asConfig s16) := by
    have e : (⟨updateProc s15.proc p2 (s16.proc p2), s16.cell⟩ : LocalConfig 5) = s16 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s15 (s16.proc p2) s16.cell ⟨rfl, rfl⟩ rfl
  have h16 := h15.snoc step16
  let s17 : LocalConfig 5 := fixtureSnapshot initProc ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.emitCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.count ⟨0, by decide⟩)
  have step17 : system.step (asConfig s16) ⟨p0, .port .output .done⟩ (asConfig s17) := by
    have e : (⟨updateProc s16.proc p0 (s17.proc p0), s16.cell⟩ : LocalConfig 5) = s17 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p0 s16 .done (s17.proc p0) ⟨rfl, rfl⟩ rfl
  have h17 := h16.snoc step17
  let s18 : LocalConfig 5 := fixtureSnapshot initProc ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.inCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWork, 0, 0, 2, 0, none⟩ (.count ⟨0, by decide⟩)
  have step18 : system.step (asConfig s17) ⟨p2, .port .output .grant⟩ (asConfig s18) := by
    have e : (⟨updateProc s17.proc p2 (s18.proc p2), s17.cell⟩ : LocalConfig 5) = s18 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p2 s17 .grant (s18.proc p2) ⟨rfl, rfl⟩ rfl
  have h18 := h17.snoc step18
  let s19 : LocalConfig 5 := fixtureSnapshot initProc ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.inCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.msg .sleep)
  have step19 : system.step (asConfig s18) ⟨p4, .access .cell .step⟩ (asConfig s19) := by
    have e : (⟨updateProc s18.proc p4 (s19.proc p4), s19.cell⟩ : LocalConfig 5) = s19 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p4 s18 (s19.proc p4) s19.cell ⟨rfl, rfl⟩ rfl
  have h19 := h18.snoc step19
  let s20 : LocalConfig 5 := fixtureSnapshot ⟨.enter, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.inCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.msg .sleep)
  have step20 : system.step (asConfig s19) ⟨p0, .port .input .tryEntry⟩ (asConfig s20) := by
    have e : (⟨updateProc s19.proc p0 (s20.proc p0), s19.cell⟩ : LocalConfig 5) = s20 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p0 s19 .tryEntry (s20.proc p0) rfl rfl rfl
  have h20 := h19.snoc step20
  let s21 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.inCrit, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨1, by decide⟩)
  have step21 : system.step (asConfig s20) ⟨p0, .access .cell .step⟩ (asConfig s21) := by
    have e : (⟨updateProc s20.proc p0 (s21.proc p0), s21.cell⟩ : LocalConfig 5) = s21 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p0 s20 (s21.proc p0) s21.cell ⟨rfl, rfl⟩ rfl
  have h21 := h20.snoc step21
  let s22 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supCheck, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨1, by decide⟩)
  have step22 : system.step (asConfig s21) ⟨p2, .port .input .release⟩ (asConfig s22) := by
    have e : (⟨updateProc s21.proc p2 (s22.proc p2), s21.cell⟩ : LocalConfig 5) = s22 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p2 s21 .release (s22.proc p2) rfl rfl rfl
  have h22 := h21.snoc step22
  let s23 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supCheck, 1, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨0, by decide⟩)
  have step23 : system.step (asConfig s22) ⟨p2, .access .cell .step⟩ (asConfig s23) := by
    have e : (⟨updateProc s22.proc p2 (s23.proc p2), s23.cell⟩ : LocalConfig 5) = s23 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s22 (s23.proc p2) s23.cell ⟨rfl, rfl⟩ rfl
  have h23 := h22.snoc step23
  let s24 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supWaitAckMain, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.msg .enterMain)
  have step24 : system.step (asConfig s23) ⟨p2, .access .cell .step⟩ (asConfig s24) := by
    have e : (⟨updateProc s23.proc p2 (s24.proc p2), s24.cell⟩ : LocalConfig 5) = s24 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s23 (s24.proc p2) s24.cell ⟨rfl, rfl⟩ rfl
  have h24 := h23.snoc step24
  let s25 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supWaitAckMain, 0, 0, 0, 0, none⟩ ⟨.main, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.msg .ackMain)
  have step25 : system.step (asConfig s24) ⟨p3, .access .cell .step⟩ (asConfig s25) := by
    have e : (⟨updateProc s24.proc p3 (s25.proc p3), s25.cell⟩ : LocalConfig 5) = s25 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p3 s24 (s25.proc p3) s25.cell ⟨rfl, rfl⟩ rfl
  have h25 := h24.snoc step25
  let s26 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supDrain, 0, 1, 0, 0, none⟩ ⟨.main, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨0, by decide⟩)
  have step26 : system.step (asConfig s25) ⟨p2, .access .cell .step⟩ (asConfig s26) := by
    have e : (⟨updateProc s25.proc p2 (s26.proc p2), s26.cell⟩ : LocalConfig 5) = s26 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s25 (s26.proc p2) s26.cell ⟨rfl, rfl⟩ rfl
  have h26 := h25.snoc step26
  let s27 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supWaitAckCrit, 0, 0, 0, 0, none⟩ ⟨.main, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.msg .enterCrit)
  have step27 : system.step (asConfig s26) ⟨p2, .access .cell .step⟩ (asConfig s27) := by
    have e : (⟨updateProc s26.proc p2 (s27.proc p2), s27.cell⟩ : LocalConfig 5) = s27 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s26 (s27.proc p2) s27.cell ⟨rfl, rfl⟩ rfl
  have h27 := h26.snoc step27
  let s28 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supWaitAckCrit, 0, 0, 0, 0, none⟩ ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.msg .ackCrit)
  have step28 : system.step (asConfig s27) ⟨p3, .access .cell .step⟩ (asConfig s28) := by
    have e : (⟨updateProc s27.proc p3 (s28.proc p3), s28.cell⟩ : LocalConfig 5) = s28 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p3 s27 (s28.proc p3) s28.cell ⟨rfl, rfl⟩ rfl
  have h28 := h27.snoc step28
  let s29 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.supSend, 0, 0, 0, 0, none⟩ ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨0, by decide⟩)
  have step29 : system.step (asConfig s28) ⟨p2, .access .cell .step⟩ (asConfig s29) := by
    have e : (⟨updateProc s28.proc p2 (s29.proc p2), s29.cell⟩ : LocalConfig 5) = s29 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s28 (s29.proc p2) s29.cell ⟨rfl, rfl⟩ rfl
  have h29 := h28.snoc step29
  let s30 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.emitRem, 0, 0, 0, 0, none⟩ ⟨.recvState, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.msg .handoffDone)
  have step30 : system.step (asConfig s29) ⟨p2, .access .cell .step⟩ (asConfig s30) := by
    have e : (⟨updateProc s29.proc p2 (s30.proc p2), s30.cell⟩ : LocalConfig 5) = s30 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p2 s29 (s30.proc p2) s30.cell ⟨rfl, rfl⟩ rfl
  have h30 := h29.snoc step30
  let s31 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ ⟨.emitRem, 0, 0, 0, 0, none⟩ ⟨.emitCrit, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨0, by decide⟩)
  have step31 : system.step (asConfig s30) ⟨p3, .access .cell .step⟩ (asConfig s31) := by
    have e : (⟨updateProc s30.proc p3 (s31.proc p3), s31.cell⟩ : LocalConfig 5) = s31 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p3 s30 (s31.proc p3) s31.cell ⟨rfl, rfl⟩ rfl
  have h31 := h30.snoc step31
  let s32 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.emitCrit, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨0, by decide⟩)
  have step32 : system.step (asConfig s31) ⟨p2, .port .output .done⟩ (asConfig s32) := by
    have e : (⟨updateProc s31.proc p2 (s32.proc p2), s31.cell⟩ : LocalConfig 5) = s32 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p2 s31 .done (s32.proc p2) ⟨rfl, rfl⟩ rfl
  have h32 := h31.snoc step32
  let s33 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.inCrit, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨0, by decide⟩)
  have step33 : system.step (asConfig s32) ⟨p3, .port .output .grant⟩ (asConfig s33) := by
    have e : (⟨updateProc s32.proc p3 (s33.proc p3), s32.cell⟩ : LocalConfig 5) = s33 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p3 s32 .grant (s33.proc p3) ⟨rfl, rfl⟩ rfl
  have h33 := h32.snoc step33
  let s34 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.supCheck, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ (.count ⟨0, by decide⟩)
  have step34 : system.step (asConfig s33) ⟨p3, .port .input .release⟩ (asConfig s34) := by
    have e : (⟨updateProc s33.proc p3 (s34.proc p3), s33.cell⟩ : LocalConfig 5) = s34 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessInput p3 s33 .release (s34.proc p3) rfl rfl rfl
  have h34 := h33.snoc step34
  let s35 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc ⟨.emitRem, 0, 0, 0, 0, none⟩ ⟨.execWaitStop, 0, 0, 1, 1, none⟩ .idle
  have step35 : system.step (asConfig s34) ⟨p3, .access .cell .step⟩ (asConfig s35) := by
    have e : (⟨updateProc s34.proc p3 (s35.proc p3), s35.cell⟩ : LocalConfig 5) = s35 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessAccess p3 s34 (s35.proc p3) s35.cell ⟨rfl, rfl⟩ rfl
  have h35 := h34.snoc step35
  let s36 : LocalConfig 5 := fixtureSnapshot ⟨.asleep, 0, 0, 0, 0, none⟩ ⟨.buf, 0, 0, 0, 0, none⟩ initProc initProc ⟨.execWaitStop, 0, 0, 1, 1, none⟩ .idle
  have step36 : system.step (asConfig s35) ⟨p3, .port .output .done⟩ (asConfig s36) := by
    have e : (⟨updateProc s35.proc p3 (s36.proc p3), s35.cell⟩ : LocalConfig 5) = s36 :=
      fixtureStatesEq rfl rfl rfl rfl rfl rfl
    rw [← e]
    exact witnessOutput p3 s35 .done (s36.proc p3) ⟨rfl, rfl⟩ rfl
  have h36 := h35.snoc step36
  let q37 : ProcState := ⟨.execOwnFree, 0, 0, 0, 2, none⟩
  let s37 : LocalConfig 5 := ⟨updateProc s36.proc p4 q37, .msg .sleep⟩
  have h37 := h36.snoc (witnessAccess p4 s36 q37 (.msg .sleep) ⟨rfl, rfl⟩ rfl)
  let q38 : ProcState := ⟨.asleep, 0, 0, 0, 0, none⟩
  let s38 : LocalConfig 5 := ⟨updateProc s37.proc p1 q38, .count (finZero 5)⟩
  have h38 := h37.snoc (witnessAccess p1 s37 q38 (.count (finZero 5)) ⟨rfl, rfl⟩ rfl)
  let q39 : ProcState := ⟨.emitCrit, 0, 0, 0, 2, none⟩
  let s39 : LocalConfig 5 := ⟨updateProc s38.proc p4 q39, .count (finZero 5)⟩
  have h39 := h38.snoc (witnessAccess p4 s38 q39 (.count (finZero 5)) ⟨rfl, rfl⟩ rfl)
  let q40 : ProcState := ⟨.inCrit, 0, 0, 0, 2, none⟩
  let s40 : LocalConfig 5 := ⟨updateProc s39.proc p4 q40, .count (finZero 5)⟩
  have h40 := h39.snoc (witnessOutput p4 s39 .grant q40 ⟨rfl, rfl⟩ rfl)

  obtain ⟨initialMoves, start⟩ := initialized_waiting_start
  have reachable {actions s} (path : Execution system (asConfig waitingStart) actions (asConfig s)) :
      Reachable (machine 5) cyclicUsers (asConfig s) := by
    have attach {x y z : Config cyclicUsers} {as bs}
        (first : Execution system x as y) (last : Execution system y bs z) :
        Execution system x (as ++ bs) z := by
      induction first with
      | nil => exact last
      | cons st _ ih => exact .cons st (ih last)
    exact ⟨asConfig (initLocalConfig 5), initialMoves ++ actions, initial, attach start path⟩
  have starting : s0 = waitingStart := fixtureStatesEq rfl rfl rfl rfl rfl rfl
  refine ⟨asConfig s37, asConfig s40, reachable (starting ▸ h37),
    reachable (starting ▸ h40), rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro t h
  have impossible : (s37.proc p4).pc = .emitCrit := h.1.1.1.1
  cases impossible

#print axioms initialized_waiting_start
#print axioms reserved_sweep_before_grant
#print axioms theorem_10_43
end DistributedAlgorithms.MutualExclusion.ExecutiveME

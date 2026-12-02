import DistributedAlgorithms.MutualExclusion.BufferMainME

/-! A concrete interrupted handoff in the three-user BufferMainME machine. -/
namespace DistributedAlgorithms.MutualExclusion.BufferMainME
open IOA SharedMemory.LocalReplay

example (n : Nat) :
    Solves (machine n) ∧
    (∀ U, BoundedBypass (machine n) U 2) ∧
    @Fintype.card ((signature n).Value .cell) (instFintypeCellVal n) = n + 10 :=
  theorem_10_42 n

#print axioms theorem_10_42

namespace InterruptedHandoff

/-- Standard 3-user cyclic user collection for the capture/restore fixture. -/
def threeUsers : Collection (signature 3) where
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

private def p0 : Fin 3 := ⟨0, by decide⟩
private def p1 : Fin 3 := ⟨1, by decide⟩
private def p2 : Fin 3 := ⟨2, by decide⟩

/-- Helper constructing a concrete 3-process configuration whose user regions match local PCs. -/
def mkCfg (q0 q1 q2 : ProcState) (c : CellVal 3) : Config threeUsers :=
  (⟨fun i => match i.val with | 0 => q0 | 1 => q1 | _ => q2, fun _ => c⟩,
   fun i => (match i.val with | 0 => q0 | 1 => q1 | _ => q2).pc.region)

private def c0 : Fin 4 := finZero 3
private def c1 : Fin 4 := finOneSat 3

private theorem mkCfg_rmw_step {q0 q1 q2 q0' q1' q2' : ProcState} {c c' : CellVal 3}
    (i : Fin 3)
    (hready : (pcAt (mkCfg q0 q1 q2 c) i).rmwReady = true)
    (hrmw : (procAt (mkCfg q0' q1' q2' c') i, c') = rmwStep (procAt (mkCfg q0 q1 q2 c) i) c)
    (hreg_eq : (pcAt (mkCfg q0' q1' q2' c') i).region = (pcAt (mkCfg q0 q1 q2 c) i).region)
    (hne : ∀ j : Fin 3, j ≠ i → procAt (mkCfg q0' q1' q2' c') j = procAt (mkCfg q0 q1 q2 c) j) :
    (closed (machine 3) threeUsers).step (mkCfg q0 q1 q2 c) ⟨i, .access .cell .step⟩
      (mkCfg q0' q1' q2' c') := by
  refine ⟨⟨⟨hready, ⟨hready, hrmw⟩, fun y hy => by cases y; exact (hy rfl).elim⟩,
    fun j hj => hne j hj⟩, hreg_eq, fun j hj => ?_⟩
  exact congrArg (fun p => p.pc.region) (hne j hj)

private theorem mkCfg_port_in_step {q0 q1 q2 q0' q1' q2' : ProcState} {c : CellVal 3}
    (i : Fin 3) (b : Request)
    (hport : portStep (d := .input) b (procAt (mkCfg q0 q1 q2 c) i) (procAt (mkCfg q0' q1' q2' c) i))
    (hsrc : (pcAt (mkCfg q0 q1 q2 c) i).region = b.source)
    (htgt : (pcAt (mkCfg q0' q1' q2' c) i).region = b.target)
    (hne : ∀ j : Fin 3, j ≠ i → procAt (mkCfg q0' q1' q2' c) j = procAt (mkCfg q0 q1 q2 c) j) :
    (closed (machine 3) threeUsers).step (mkCfg q0 q1 q2 c) ⟨i, .port .input b⟩
      (mkCfg q0' q1' q2' c) := by
  refine ⟨⟨⟨hport, rfl⟩, fun j hj => hne j hj⟩, ⟨hsrc, htgt⟩, fun j hj => ?_⟩
  exact congrArg (fun p => p.pc.region) (hne j hj)

private theorem mkCfg_port_out_step {q0 q1 q2 q0' q1' q2' : ProcState} {c : CellVal 3}
    (i : Fin 3) (b : Reply)
    (hport : portStep (d := .output) b (procAt (mkCfg q0 q1 q2 c) i) (procAt (mkCfg q0' q1' q2' c) i))
    (htgt : (pcAt (mkCfg q0' q1' q2' c) i).region = b.target)
    (hne : ∀ j : Fin 3, j ≠ i → procAt (mkCfg q0' q1' q2' c) j = procAt (mkCfg q0 q1 q2 c) j) :
    (closed (machine 3) threeUsers).step (mkCfg q0 q1 q2 c) ⟨i, .port .output b⟩
      (mkCfg q0' q1' q2' c) := by
  refine ⟨⟨⟨hport, rfl⟩, fun j hj => hne j hj⟩, htgt, fun j hj => ?_⟩
  exact congrArg (fun p => p.pc.region) (hne j hj)

private abbrev stRem : ProcState := ⟨.rem, 0, 0⟩
private abbrev stEnt : ProcState := ⟨.enter, 0, 0⟩
private abbrev stBuf : ProcState := ⟨.buf, 0, 0⟩
private abbrev stMain : ProcState := ⟨.main, 0, 0⟩

/-- Exact initialized 21-step trace capturing and restoring `handoffDone` across distributed
supervisor handoff (when `p0` is already in `.remainder`, `p2` interrupts `handoffDone`,
`p1` in `recvState` absorbs `count 1 → count 0`, `p2` restores `handoffDone`, and `p1` enters
`inCrit` with `p1.buf = 1`). -/
def w0  := mkCfg stRem                stRem                stRem                      .idle
def w1  := mkCfg stEnt                stRem                stRem                      .idle
def w2  := mkCfg ⟨.emitCrit, 0, 0⟩    stRem                stRem                      (.count c0)
def w3  := mkCfg ⟨.inCrit, 0, 0⟩      stRem                stRem                      (.count c0)
def w4  := mkCfg ⟨.inCrit, 0, 0⟩      stEnt                stRem                      (.count c0)
def w5  := mkCfg ⟨.inCrit, 0, 0⟩      stBuf                stRem                      (.count c1)
def w6  := mkCfg ⟨.supCheck, 0, 0⟩    stBuf                stRem                      (.count c1)
def w7  := mkCfg ⟨.supCheck, 1, 0⟩    stBuf                stRem                      (.count c0)
def w8  := mkCfg ⟨.supWaitAckMain, 0, 0⟩ stBuf             stRem                      (.msg .enterMain)
def w9  := mkCfg ⟨.supWaitAckMain, 0, 0⟩ stMain            stRem                      (.msg .ackMain)
def w10 := mkCfg ⟨.supDrain, 0, 1⟩    stMain               stRem                      (.count c0)
def w11 := mkCfg ⟨.supWaitAckCrit, 0, 0⟩ stMain            stRem                      (.msg .enterCrit)
def w12 := mkCfg ⟨.supWaitAckCrit, 0, 0⟩ ⟨.recvState, 0, 0⟩ stRem                     (.msg .ackCrit)
def w13 := mkCfg ⟨.supSend, 0, 0⟩     ⟨.recvState, 0, 0⟩   stRem                      (.count c0)
def w14 := mkCfg ⟨.emitRem, 0, 0⟩     ⟨.recvState, 0, 0⟩   stRem                      (.msg .handoffDone)
def w15 := mkCfg stRem                ⟨.recvState, 0, 0⟩   stRem                      (.msg .handoffDone)
def w16 := mkCfg stRem                ⟨.recvState, 0, 0⟩   stEnt                      (.msg .handoffDone)
def w17 := mkCfg stRem                ⟨.recvState, 0, 0⟩   ⟨.restore .handoffDone, 0, 0⟩ (.count c1)
def w18 := mkCfg stRem                ⟨.recvState, 1, 0⟩   ⟨.restore .handoffDone, 0, 0⟩ (.count c0)
def w19 := mkCfg stRem                ⟨.recvState, 1, 0⟩   stBuf                      (.msg .handoffDone)
def w20 := mkCfg stRem                ⟨.emitCrit, 1, 0⟩    stBuf                      (.count c0)
def w21 := mkCfg stRem                ⟨.inCrit, 1, 0⟩      stBuf                      (.count c0)

theorem witness_init : (closed (machine 3) threeUsers).initial w0 := by
  refine ⟨⟨fun i => ?_, fun x => ?_⟩, fun i => ?_⟩
  · match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  · cases x; rfl
  · match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

private theorem fin3_ne_0 {j : Fin 3} (h : j ≠ p0) : j = p1 ∨ j = p2 := by
  match j with
  | ⟨0, _⟩ => exact (h rfl).elim
  | ⟨1, _⟩ => exact Or.inl rfl
  | ⟨2, _⟩ => exact Or.inr rfl

private theorem fin3_ne_1 {j : Fin 3} (h : j ≠ p1) : j = p0 ∨ j = p2 := by
  match j with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact (h rfl).elim
  | ⟨2, _⟩ => exact Or.inr rfl

private theorem fin3_ne_2 {j : Fin 3} (h : j ≠ p2) : j = p0 ∨ j = p1 := by
  match j with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
  | ⟨2, _⟩ => exact (h rfl).elim

theorem witness_step_0  : (closed (machine 3) threeUsers).step w0  ⟨p0, .port .input .tryEntry⟩ w1  :=
  mkCfg_port_in_step p0 .tryEntry rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_1  : (closed (machine 3) threeUsers).step w1  ⟨p0, .access .cell .step⟩ w2  :=
  mkCfg_rmw_step p0 rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_2  : (closed (machine 3) threeUsers).step w2  ⟨p0, .port .output .grant⟩ w3  :=
  mkCfg_port_out_step p0 .grant ⟨rfl, rfl⟩ rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_3  : (closed (machine 3) threeUsers).step w3  ⟨p1, .port .input .tryEntry⟩ w4  :=
  mkCfg_port_in_step p1 .tryEntry rfl rfl rfl (fun j hj => by rcases fin3_ne_1 hj with rfl | rfl <;> rfl)
theorem witness_step_4  : (closed (machine 3) threeUsers).step w4  ⟨p1, .access .cell .step⟩ w5  :=
  mkCfg_rmw_step p1 rfl rfl rfl (fun j hj => by rcases fin3_ne_1 hj with rfl | rfl <;> rfl)
theorem witness_step_5  : (closed (machine 3) threeUsers).step w5  ⟨p0, .port .input .release⟩ w6  :=
  mkCfg_port_in_step p0 .release rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_6  : (closed (machine 3) threeUsers).step w6  ⟨p0, .access .cell .step⟩ w7  :=
  mkCfg_rmw_step p0 rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_7  : (closed (machine 3) threeUsers).step w7  ⟨p0, .access .cell .step⟩ w8  :=
  mkCfg_rmw_step p0 rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_8  : (closed (machine 3) threeUsers).step w8  ⟨p1, .access .cell .step⟩ w9  :=
  mkCfg_rmw_step p1 rfl rfl rfl (fun j hj => by rcases fin3_ne_1 hj with rfl | rfl <;> rfl)
theorem witness_step_9  : (closed (machine 3) threeUsers).step w9  ⟨p0, .access .cell .step⟩ w10 :=
  mkCfg_rmw_step p0 rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_10 : (closed (machine 3) threeUsers).step w10 ⟨p0, .access .cell .step⟩ w11 :=
  mkCfg_rmw_step p0 rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_11 : (closed (machine 3) threeUsers).step w11 ⟨p1, .access .cell .step⟩ w12 :=
  mkCfg_rmw_step p1 rfl rfl rfl (fun j hj => by rcases fin3_ne_1 hj with rfl | rfl <;> rfl)
theorem witness_step_12 : (closed (machine 3) threeUsers).step w12 ⟨p0, .access .cell .step⟩ w13 :=
  mkCfg_rmw_step p0 rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_13 : (closed (machine 3) threeUsers).step w13 ⟨p0, .access .cell .step⟩ w14 :=
  mkCfg_rmw_step p0 rfl rfl rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_14 : (closed (machine 3) threeUsers).step w14 ⟨p0, .port .output .done⟩ w15 :=
  mkCfg_port_out_step p0 .done ⟨rfl, rfl⟩ rfl (fun j hj => by rcases fin3_ne_0 hj with rfl | rfl <;> rfl)
theorem witness_step_15 : (closed (machine 3) threeUsers).step w15 ⟨p2, .port .input .tryEntry⟩ w16 :=
  mkCfg_port_in_step p2 .tryEntry rfl rfl rfl (fun j hj => by rcases fin3_ne_2 hj with rfl | rfl <;> rfl)
theorem witness_step_16 : (closed (machine 3) threeUsers).step w16 ⟨p2, .access .cell .step⟩ w17 :=
  mkCfg_rmw_step p2 rfl rfl rfl (fun j hj => by rcases fin3_ne_2 hj with rfl | rfl <;> rfl)
theorem witness_step_17 : (closed (machine 3) threeUsers).step w17 ⟨p1, .access .cell .step⟩ w18 :=
  mkCfg_rmw_step p1 rfl rfl rfl (fun j hj => by rcases fin3_ne_1 hj with rfl | rfl <;> rfl)
theorem witness_step_18 : (closed (machine 3) threeUsers).step w18 ⟨p2, .access .cell .step⟩ w19 :=
  mkCfg_rmw_step p2 rfl rfl rfl (fun j hj => by rcases fin3_ne_2 hj with rfl | rfl <;> rfl)
theorem witness_step_19 : (closed (machine 3) threeUsers).step w19 ⟨p1, .access .cell .step⟩ w20 :=
  mkCfg_rmw_step p1 rfl rfl rfl (fun j hj => by rcases fin3_ne_1 hj with rfl | rfl <;> rfl)
theorem witness_step_20 : (closed (machine 3) threeUsers).step w20 ⟨p1, .port .output .grant⟩ w21 :=
  mkCfg_port_out_step p1 .grant ⟨rfl, rfl⟩ rfl (fun j hj => by rcases fin3_ne_1 hj with rfl | rfl <;> rfl)

/-- The initialized execution captures the final handoff tag, moves its
arrival count to the new owner, restores the tag, and grants the successor. -/
theorem initialized_interrupted_handoff :
    InitialExecution (closed (machine 3) threeUsers) w0
      [⟨p0, .port .input .tryEntry⟩,
       ⟨p0, .access .cell .step⟩,
       ⟨p0, .port .output .grant⟩,
       ⟨p1, .port .input .tryEntry⟩,
       ⟨p1, .access .cell .step⟩,
       ⟨p0, .port .input .release⟩,
       ⟨p0, .access .cell .step⟩,
       ⟨p0, .access .cell .step⟩,
       ⟨p1, .access .cell .step⟩,
       ⟨p0, .access .cell .step⟩,
       ⟨p0, .access .cell .step⟩,
       ⟨p1, .access .cell .step⟩,
       ⟨p0, .access .cell .step⟩,
       ⟨p0, .access .cell .step⟩,
       ⟨p0, .port .output .done⟩,
       ⟨p2, .port .input .tryEntry⟩,
       ⟨p2, .access .cell .step⟩,
       ⟨p1, .access .cell .step⟩,
       ⟨p2, .access .cell .step⟩,
       ⟨p1, .access .cell .step⟩,
       ⟨p1, .port .output .grant⟩] w21 := by
  refine ⟨witness_init, ?_⟩
  exact
    .cons witness_step_0 (
    .cons witness_step_1 (
    .cons witness_step_2 (
    .cons witness_step_3 (
    .cons witness_step_4 (
    .cons witness_step_5 (
    .cons witness_step_6 (
    .cons witness_step_7 (
    .cons witness_step_8 (
    .cons witness_step_9 (
    .cons witness_step_10 (
    .cons witness_step_11 (
    .cons witness_step_12 (
    .cons witness_step_13 (
    .cons witness_step_14 (
    .cons witness_step_15 (
    .cons witness_step_16 (
    .cons witness_step_17 (
    .cons witness_step_18 (
    .cons witness_step_19 (
    .cons witness_step_20 (
    .nil w21)))))))))))))))))))))

example : pcAt w15 p0 = .rem ∧ pcAt w17 p2 = .restore .handoffDone ∧
    bufAt w18 p1 = 1 ∧ cellAt w19 = .msg .handoffDone ∧
    pcAt w20 p1 = .emitCrit ∧ pcAt w21 p1 = .inCrit :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Before restoration the receiver's next RMW polls. After restoration it
-- consumes the final tag and moves to the separate grant output.
example : rmwStep (procAt w18 p1) (cellAt w18) = (procAt w18 p1, cellAt w18) := rfl
example : rmwStep (procAt w19 p1) (cellAt w19) = (procAt w20 p1, cellAt w20) := rfl

#print axioms initialized_interrupted_handoff

end InterruptedHandoff
end DistributedAlgorithms.MutualExclusion.BufferMainME

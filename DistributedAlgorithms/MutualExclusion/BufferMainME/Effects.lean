import DistributedAlgorithms.MutualExclusion.BufferMainME.RegistrationDelta

/-!
# `BufferMainME` Exhaustive Atomic RMW Effect Classifier

Typed exhaustive case classification for every active (`PC.rmwReady = true`) atomic
RMW transition of Lynch §10.9.2 `BufferMainME` (`rmwStep`). Reuses `enter_delta` and
`restore_delta` from `RegistrationDelta`, factors positive-count absorption across its
exact mode set (`PC.canAbsorb`), and collects all no-op spins into a single neutral
`RMWSpin` case.
-/

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

/-! ### Positive-Count Absorption Mode Set -/

/-- Exact set of control modes that absorb a positive arrival count from the shared
cell into their local `buf` counter while staying in the same mode and zeroing the cell. -/
def PC.canAbsorb : PC → Bool
  | .recvState | .supCheck | .supDrain | .supWaitAckMain
  | .supWaitAckCrit | .supSend | .supWaitAckXfer => true
  | .rem | .enter | .restore _ | .buf | .main
  | .emitCrit | .inCrit | .emitRem => false

theorem PC.canAbsorb_iff (pc : PC) :
    pc.canAbsorb = true ↔
      pc = .recvState ∨ pc = .supCheck ∨ pc = .supDrain ∨
      pc = .supWaitAckMain ∨ pc = .supWaitAckCrit ∨
      pc = .supSend ∨ pc = .supWaitAckXfer := by
  cases pc <;> simp [PC.canAbsorb]

theorem PC.rmwReady_of_canAbsorb {pc : PC} (h : pc.canAbsorb = true) :
    pc.rmwReady = true := by
  cases pc <;> simp [PC.canAbsorb, PC.rmwReady] at h ⊢

/-! ### Reusable Projection Records and Helpers -/

private theorem procState_eq : ∀ {a b : ProcState},
    a.pc = b.pc → a.buf = b.buf → a.main = b.main → a = b
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

/-- Exact pre- and post-step actor and shared-cell projections of a non-spin RMW step. -/
structure RMWDelta {n : Nat} {U : Collection (signature n)}
    (s t : Config U) (i : Fin n)
    (pcPre : PC) (cellPre : CellVal n)
    (pcPost : PC) (bufPost mainPost : Nat) (cellPost : CellVal n) : Prop where
  pcPreEq    : pcAt s i = pcPre
  cellPreEq  : cellAt s = cellPre
  pcPostEq   : pcAt t i = pcPost
  bufPostEq  : bufAt t i = bufPost
  mainPostEq : mainAt t i = mainPost
  cellPostEq : cellAt t = cellPost

theorem RMWDelta.procPostEq {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    {pcPre : PC} {cellPre : CellVal n}
    {pcPost : PC} {bufPost mainPost : Nat} {cellPost : CellVal n}
    (d : RMWDelta s t i pcPre cellPre pcPost bufPost mainPost cellPost) :
    procAt t i = ⟨pcPost, bufPost, mainPost⟩ :=
  procState_eq d.pcPostEq d.bufPostEq d.mainPostEq

/-- Shared neutral spin outcome: actor local state and shared cell are unchanged. -/
structure RMWSpin {n : Nat} {U : Collection (signature n)}
    (s t : Config U) (i : Fin n) : Prop where
  procEq : procAt t i = procAt s i
  cellEq : cellAt t = cellAt s

theorem RMWSpin.pcEq {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} (h : RMWSpin s t i) :
    pcAt t i = pcAt s i :=
  congrArg ProcState.pc h.procEq

theorem RMWSpin.bufEq {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} (h : RMWSpin s t i) :
    bufAt t i = bufAt s i :=
  congrArg ProcState.buf h.procEq

theorem RMWSpin.mainEq {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} (h : RMWSpin s t i) :
    mainAt t i = mainAt s i :=
  congrArg ProcState.main h.procEq

private theorem mk_rmw_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    {pcPre : PC} {cellPre : CellVal n}
    {pcPost : PC} {bufPost mainPost : Nat} {cellPost : CellVal n}
    (hpcPre : pcAt s i = pcPre)
    (hcellPre : cellAt s = cellPre)
    (h : (procAt t i, cellAt t) = (⟨pcPost, bufPost, mainPost⟩, cellPost)) :
    RMWDelta s t i pcPre cellPre pcPost bufPost mainPost cellPost :=
  ⟨hpcPre, hcellPre,
   congrArg (fun p : ProcState × CellVal n => p.1.pc) h,
   congrArg (fun p : ProcState × CellVal n => p.1.buf) h,
   congrArg (fun p : ProcState × CellVal n => p.1.main) h,
   congrArg Prod.snd h⟩

private theorem mk_rmw_spin {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (h : (procAt t i, cellAt t) = (procAt s i, cellAt s)) :
    RMWSpin s t i :=
  ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-! ### Exhaustive Typed RMW Effect Classifier -/

/-- Complete typed case split for an active `BufferMainME` RMW step, with one case
per non-spin effect (sharing `absorb` across `PC.canAbsorb`) and one neutral `spin`
case. -/
inductive RMWEffect {n : Nat} {U : Collection (signature n)}
    (s t : Config U) (i : Fin n) : Prop where
  | enterIdle :
      RMWDelta s t i .enter .idle .emitCrit 0 0 (.count (finZero n)) →
      RMWEffect s t i
  | enterCount (c : Fin (n + 1)) :
      RMWDelta s t i .enter (.count c) .buf 0 0 (.count (incSat c)) →
      RMWEffect s t i
  | enterMsg (m : Msg) :
      RMWDelta s t i .enter (.msg m) (.restore m) 0 0 (.count (finOneSat n)) →
      RMWEffect s t i
  | restore (m : Msg) (c : Fin (n + 1)) :
      c.val = 0 →
      RMWDelta s t i (.restore m) (.count c) .buf 0 0 (.msg m) →
      RMWEffect s t i
  | bufEnterMain :
      RMWDelta s t i .buf (.msg .enterMain) .main 0 0 (.msg .ackMain) →
      RMWEffect s t i
  | mainEnterCrit :
      RMWDelta s t i .main (.msg .enterCrit) .recvState 0 0 (.msg .ackCrit) →
      RMWEffect s t i
  | absorb (pc : PC) (c : Fin (n + 1)) :
      pc.canAbsorb = true →
      0 < c.val →
      RMWDelta s t i pc (.count c) pc (bufAt s i + c.val) (mainAt s i) (.count (finZero n)) →
      RMWEffect s t i
  | recvIncMain :
      RMWDelta s t i .recvState (.msg .incMain)
        .recvState (bufAt s i) (mainAt s i + 1) (.msg .ackXfer) →
      RMWEffect s t i
  | recvIncBuf :
      RMWDelta s t i .recvState (.msg .incBuf)
        .recvState (bufAt s i + 1) (mainAt s i) (.msg .ackXfer) →
      RMWEffect s t i
  | recvHandoffDone :
      RMWDelta s t i .recvState (.msg .handoffDone)
        .emitCrit (bufAt s i) (mainAt s i) (.count (finZero n)) →
      RMWEffect s t i
  | supCheckEnterCrit (c : Fin (n + 1)) :
      c.val = 0 →
      0 < mainAt s i →
      RMWDelta s t i .supCheck (.count c)
        .supWaitAckCrit (bufAt s i) (mainAt s i - 1) (.msg .enterCrit) →
      RMWEffect s t i
  | supCheckEnterMain (c : Fin (n + 1)) :
      c.val = 0 →
      mainAt s i = 0 →
      0 < bufAt s i →
      RMWDelta s t i .supCheck (.count c)
        .supWaitAckMain (bufAt s i - 1) 0 (.msg .enterMain) →
      RMWEffect s t i
  | supCheckIdle (c : Fin (n + 1)) :
      c.val = 0 →
      mainAt s i = 0 →
      bufAt s i = 0 →
      RMWDelta s t i .supCheck (.count c) .emitRem 0 0 .idle →
      RMWEffect s t i
  | supDrainEnterMain (c : Fin (n + 1)) :
      c.val = 0 →
      0 < bufAt s i →
      RMWDelta s t i .supDrain (.count c)
        .supWaitAckMain (bufAt s i - 1) (mainAt s i) (.msg .enterMain) →
      RMWEffect s t i
  | supDrainEnterCrit (c : Fin (n + 1)) :
      c.val = 0 →
      bufAt s i = 0 →
      RMWDelta s t i .supDrain (.count c)
        .supWaitAckCrit 0 (mainAt s i - 1) (.msg .enterCrit) →
      RMWEffect s t i
  | supWaitAckMainAck :
      RMWDelta s t i .supWaitAckMain (.msg .ackMain)
        .supDrain (bufAt s i) (mainAt s i + 1) (.count (finZero n)) →
      RMWEffect s t i
  | supWaitAckCritAck :
      RMWDelta s t i .supWaitAckCrit (.msg .ackCrit)
        .supSend (bufAt s i) (mainAt s i) (.count (finZero n)) →
      RMWEffect s t i
  | supSendIncMain (c : Fin (n + 1)) :
      c.val = 0 →
      0 < mainAt s i →
      RMWDelta s t i .supSend (.count c)
        .supWaitAckXfer (bufAt s i) (mainAt s i - 1) (.msg .incMain) →
      RMWEffect s t i
  | supSendIncBuf (c : Fin (n + 1)) :
      c.val = 0 →
      mainAt s i = 0 →
      0 < bufAt s i →
      RMWDelta s t i .supSend (.count c)
        .supWaitAckXfer (bufAt s i - 1) 0 (.msg .incBuf) →
      RMWEffect s t i
  | supSendHandoffDone (c : Fin (n + 1)) :
      c.val = 0 →
      mainAt s i = 0 →
      bufAt s i = 0 →
      RMWDelta s t i .supSend (.count c) .emitRem 0 0 (.msg .handoffDone) →
      RMWEffect s t i
  | supWaitAckXferAck :
      RMWDelta s t i .supWaitAckXfer (.msg .ackXfer)
        .supSend (bufAt s i) (mainAt s i) (.count (finZero n)) →
      RMWEffect s t i
  | spin :
      RMWSpin s t i →
      RMWEffect s t i

/-! ### Per-Mode Dispatch Helpers -/

theorem enter_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .enter)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  cases enter_delta pc effect with
  | idle hcell hpc hbuf hmain hcell' =>
    exact .enterIdle ⟨pc, hcell, hpc, hbuf, hmain, hcell'⟩
  | count c hcell hpc hbuf hmain hcell' =>
    exact .enterCount c ⟨pc, hcell, hpc, hbuf, hmain, hcell'⟩
  | msg m hcell hpc hbuf hmain hcell' =>
    exact .enterMsg m ⟨pc, hcell, hpc, hbuf, hmain, hcell'⟩

theorem restore_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (pc : pcAt s i = .restore m)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  cases restore_delta pc effect with
  | restored c hcell hzero hpc hbuf hmain hcell' =>
    exact .restore m c hzero ⟨pc, hcell, hpc, hbuf, hmain, hcell'⟩
  | waitCount _ hcell _ hpc hbuf hmain hcell' =>
    exact .spin ⟨procState_eq (hpc.trans pc.symm) hbuf hmain, hcell'.trans hcell.symm⟩
  | waitIdle hcell hpc hbuf hmain hcell' =>
    exact .spin ⟨procState_eq (hpc.trans pc.symm) hbuf hmain, hcell'.trans hcell.symm⟩
  | waitMsg _ hcell hpc hbuf hmain hcell' =>
    exact .spin ⟨procState_eq (hpc.trans pc.symm) hbuf hmain, hcell'.trans hcell.symm⟩

theorem buf_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .buf)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .buf := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count _ =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | msg m =>
    by_cases hm : m = .enterMain
    · subst hm
      exact .bufEnterMain
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    · cases m <;>
        first
        | exact absurd rfl hm
        | exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem main_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .main)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .main := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count _ =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | msg m =>
    by_cases hm : m = .enterCrit
    · subst hm
      exact .mainEnterCrit
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    · cases m <;>
        first
        | exact absurd rfl hm
        | exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem recvState_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .recvState)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .recvState := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count c =>
    by_cases hpos : c.val > 0
    · exact .absorb .recvState c rfl hpos
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC, ite_eq_left hpos] using effect))
    · exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos] using effect))
  | msg m =>
    cases m with
    | incMain =>
      exact .recvIncMain
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    | incBuf =>
      exact .recvIncBuf
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    | handoffDone =>
      exact .recvHandoffDone
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    | enterMain =>
      exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
    | ackMain =>
      exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
    | enterCrit =>
      exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
    | ackCrit =>
      exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
    | ackXfer =>
      exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem supCheck_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .supCheck)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .supCheck := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count c =>
    by_cases hpos : c.val > 0
    · exact .absorb .supCheck c rfl hpos
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC, ite_eq_left hpos] using effect))
    · have hzero : c.val = 0 := by omega
      by_cases hmain : (procAt s i).main > 0
      · exact .supCheckEnterCrit c hzero hmain
          (mk_rmw_delta pc hcell
            (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_left hmain] using effect))
      · have hmain0 : (procAt s i).main = 0 := by omega
        by_cases hbuf : (procAt s i).buf > 0
        · exact .supCheckEnterMain c hzero hmain0 hbuf
            (mk_rmw_delta pc hcell
              (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_right hmain, ite_eq_left hbuf] using effect))
        · have hbuf0 : (procAt s i).buf = 0 := by omega
          exact .supCheckIdle c hzero hmain0 hbuf0
            (mk_rmw_delta pc hcell
              (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_right hmain, ite_eq_right hbuf] using effect))
  | msg _ =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem supDrain_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .supDrain)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .supDrain := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count c =>
    by_cases hpos : c.val > 0
    · exact .absorb .supDrain c rfl hpos
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC, ite_eq_left hpos] using effect))
    · have hzero : c.val = 0 := by omega
      by_cases hbuf : (procAt s i).buf > 0
      · exact .supDrainEnterMain c hzero hbuf
          (mk_rmw_delta pc hcell
            (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_left hbuf] using effect))
      · have hbuf0 : (procAt s i).buf = 0 := by omega
        exact .supDrainEnterCrit c hzero hbuf0
          (mk_rmw_delta pc hcell
            (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_right hbuf] using effect))
  | msg _ =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem supWaitAckMain_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .supWaitAckMain)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .supWaitAckMain := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count c =>
    by_cases hpos : c.val > 0
    · exact .absorb .supWaitAckMain c rfl hpos
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC, ite_eq_left hpos] using effect))
    · exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos] using effect))
  | msg m =>
    by_cases hm : m = .ackMain
    · subst hm
      exact .supWaitAckMainAck
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    · cases m <;>
        first
        | exact absurd rfl hm
        | exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem supWaitAckCrit_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .supWaitAckCrit)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .supWaitAckCrit := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count c =>
    by_cases hpos : c.val > 0
    · exact .absorb .supWaitAckCrit c rfl hpos
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC, ite_eq_left hpos] using effect))
    · exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos] using effect))
  | msg m =>
    by_cases hm : m = .ackCrit
    · subst hm
      exact .supWaitAckCritAck
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    · cases m <;>
        first
        | exact absurd rfl hm
        | exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem supSend_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .supSend)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .supSend := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count c =>
    by_cases hpos : c.val > 0
    · exact .absorb .supSend c rfl hpos
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC, ite_eq_left hpos] using effect))
    · have hzero : c.val = 0 := by omega
      by_cases hmain : (procAt s i).main > 0
      · exact .supSendIncMain c hzero hmain
          (mk_rmw_delta pc hcell
            (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_left hmain] using effect))
      · have hmain0 : (procAt s i).main = 0 := by omega
        by_cases hbuf : (procAt s i).buf > 0
        · exact .supSendIncBuf c hzero hmain0 hbuf
            (mk_rmw_delta pc hcell
              (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_right hmain, ite_eq_left hbuf] using effect))
        · have hbuf0 : (procAt s i).buf = 0 := by omega
          exact .supSendHandoffDone c hzero hmain0 hbuf0
            (mk_rmw_delta pc hcell
              (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos, ite_eq_right hmain, ite_eq_right hbuf] using effect))
  | msg _ =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

theorem supWaitAckXfer_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .supWaitAckXfer)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  have localPC : (procAt s i).pc = .supWaitAckXfer := pc
  cases hcell : cellAt s with
  | idle =>
    exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))
  | count c =>
    by_cases hpos : c.val > 0
    · exact .absorb .supWaitAckXfer c rfl hpos
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC, ite_eq_left hpos] using effect))
    · exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC, ite_eq_right hpos] using effect))
  | msg m =>
    by_cases hm : m = .ackXfer
    · subst hm
      exact .supWaitAckXferAck
        (mk_rmw_delta pc hcell (by simpa only [hcell, rmwStep, localPC] using effect))
    · cases m <;>
        first
        | exact absurd rfl hm
        | exact .spin (mk_rmw_spin (by simpa only [hcell, rmwStep, localPC] using effect))

/-! ### Exhaustive RMW Effect Theorems -/

/-- Exhaustive typed classification of every active (`PC.rmwReady = true`) atomic RMW
step of `BufferMainME`. -/
theorem rmw_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hready : (pcAt s i).rmwReady = true)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  cases hpc : pcAt s i with
  | rem => simp [hpc, PC.rmwReady] at hready
  | emitCrit => simp [hpc, PC.rmwReady] at hready
  | inCrit => simp [hpc, PC.rmwReady] at hready
  | emitRem => simp [hpc, PC.rmwReady] at hready
  | enter => exact enter_effect hpc effect
  | restore m => exact restore_effect hpc effect
  | buf => exact buf_effect hpc effect
  | main => exact main_effect hpc effect
  | recvState => exact recvState_effect hpc effect
  | supCheck => exact supCheck_effect hpc effect
  | supDrain => exact supDrain_effect hpc effect
  | supWaitAckMain => exact supWaitAckMain_effect hpc effect
  | supWaitAckCrit => exact supWaitAckCrit_effect hpc effect
  | supSend => exact supSend_effect hpc effect
  | supWaitAckXfer => exact supWaitAckXfer_effect hpc effect

/-- Direct entry point from `StepEffect.rmw` yielded by `step_effect`. -/
theorem rmw_effect_of_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (h : StepEffect s t i (.access .cell .step)) :
    RMWEffect s t i := by
  cases h with
  | rmw hready effect _ => exact rmw_effect hready effect

#print axioms rmw_effect
#print axioms rmw_effect_of_step

end DistributedAlgorithms.MutualExclusion.BufferMainME

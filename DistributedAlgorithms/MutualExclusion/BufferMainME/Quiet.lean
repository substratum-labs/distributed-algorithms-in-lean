import DistributedAlgorithms.MutualExclusion.BufferMainME.Invariant

/-!
# Distributed `BufferMainME`: Quiet-Suffix Stabilization and Immediate Output Service

Provides reusable discrete/path helpers, eventual same-user output service from
`emitCrit` and `emitRem`, and quiet-suffix stabilization on grant-free tails under
weak per-process fairness (`ProcessFair`), supporting Lynch §10.9.2, Theorem 10.42.

All path lemmas handle both active (`some`) and padded/finite (`none`) event slots
uniformly via `closedRun_step_cases`, `closedRun_persists`, and `exists_exit_step`.
-/

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

section Quiet

variable {n : Nat}

/-! ### Reusable Discrete, Path, and Event Helpers -/

/-- Stepwise monotonicity from `k` onward yields `f a ≤ f b` for all `k ≤ a ≤ b`. -/
theorem mono_le_of_step {f : Nat → Nat} {k a b : Nat}
    (hmono : ∀ l ≥ k, f l ≤ f (l + 1)) (hka : k ≤ a) (hab : a ≤ b) :
    f a ≤ f b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih => exact Nat.le_trans ih (hmono m (Nat.le_trans hka hm))

/-- Any bounded non-decreasing `Nat`-valued sequence from `k` onward eventually stabilizes. -/
theorem exists_stabilization_of_mono_bounded {f : Nat → Nat} {k B : Nat}
    (hmono : ∀ l ≥ k, f l ≤ f (l + 1))
    (hbound : ∀ l ≥ k, f l ≤ B) :
    ∃ k₀ ≥ k, ∀ l ≥ k₀, f l = f k₀ := by
  suffices h : ∀ d k', k ≤ k' → B - f k' ≤ d → ∃ k₀ ≥ k', ∀ l ≥ k₀, f l = f k₀ from
    h (B - f k) k (Nat.le_refl k) (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro k' hk' hd
    refine ⟨k', Nat.le_refl k', fun l hl => ?_⟩
    have hle : f k' ≤ f l := mono_le_of_step hmono hk' hl
    have hB1 : f l ≤ B := hbound l (Nat.le_trans hk' hl)
    have hB2 : f k' ≤ B := hbound k' hk'
    omega
  | succ d ih =>
    intro k' hk' hd
    by_cases hst : ∀ l ≥ k', f l = f k'
    · exact ⟨k', Nat.le_refl k', hst⟩
    · have hnot : ∃ m, ¬ (m ≥ k' → f m = f k') := Classical.not_forall.mp hst
      rcases hnot with ⟨m, hm⟩
      have hmk' : k' ≤ m := Classical.byContradiction fun h => hm (fun h' => absurd h' h)
      have hne : f m ≠ f k' := fun h => hm (fun _ => h)
      have hle : f k' ≤ f m := mono_le_of_step hmono hk' hmk'
      have hlt : f k' < f m := Nat.lt_of_le_of_ne hle (Ne.symm hne)
      have hBm : f m ≤ B := hbound m (Nat.le_trans hk' hmk')
      obtain ⟨k₀, hk₀m, hconst⟩ := ih m (Nat.le_trans hk' hmk') (by omega)
      exact ⟨k₀, Nat.le_trans hmk' hk₀m, hconst⟩

/-- Padded (`none`) slot leaves `stateAt` unchanged. -/
theorem stateAt_succ_of_none {U : Collection (signature n)} {r : ClosedRun U} {l : Nat}
    (he : r.events.get? l = none) :
    r.stateAt (l + 1) = r.stateAt l := by
  simp [Path.stateAt, he]

/-- Active (`some`) slot advances `stateAt` to the recorded post-state. -/
theorem stateAt_succ_of_some {U : Collection (signature n)} {r : ClosedRun U} {l : Nat}
    {a : Label (signature n)} {t : Config U}
    (he : r.events.get? l = some (a, t)) :
    r.stateAt (l + 1) = t := by
  simp [Path.stateAt, he]

/-- Uniform one-step case split over padded (`none`) and active (`some`) event slots. -/
theorem closedRun_step_cases {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (l : Nat)
    {P : Config U → Prop}
    (hnone : r.events.get? l = none → P (r.stateAt l))
    (hsome : ∀ (j : Fin n) (op : Op (ports (signature n)) j) (t : Config U),
      r.events.get? l = some (⟨j, op⟩, t) →
      (closed (machine n) U).step (r.stateAt l) ⟨j, op⟩ t →
      P t) :
    P (r.stateAt (l + 1)) := by
  cases he : r.events.get? l with
  | none =>
    rw [stateAt_succ_of_none he]
    exact hnone he
  | some e =>
    rcases e with ⟨⟨j, op⟩, t⟩
    rw [stateAt_succ_of_some he]
    exact hsome j op t he (run.2 l ⟨j, op⟩ t he)

/-- Suffix persistence on a `ClosedRun`, handling padded (`none`) slots automatically. -/
theorem closedRun_persists {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat} {P : Config U → Prop}
    (h0 : P (r.stateAt k))
    (hstep : ∀ l ≥ k, P (r.stateAt l) →
      ∀ (j : Fin n) (op : Op (ports (signature n)) j) (t : Config U),
        r.events.get? l = some (⟨j, op⟩, t) →
        (closed (machine n) U).step (r.stateAt l) ⟨j, op⟩ t →
        P t) :
    ∀ l ≥ k, P (r.stateAt l) := by
  intro l hl
  induction hl with
  | refl => exact h0
  | @step m hm ih =>
    exact closedRun_step_cases run m (fun _ => ih)
      (fun j op t he st => hstep m hm ih j op t he st)

/-- If `P` holds at `a` and fails at `b ≥ a`, some actual (non-padded) step `w ∈ [a, b)`
transitions from `P` to `¬ P`. -/
theorem exists_exit_step {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {P : Config U → Prop} {a b : Nat}
    (hab : a ≤ b) (ha : P (r.stateAt a)) (hb : ¬ P (r.stateAt b)) :
    ∃ w, a ≤ w ∧ w < b ∧ P (r.stateAt w) ∧
      ∃ (j : Fin n) (op : Op (ports (signature n)) j) (t : Config U),
        r.events.get? w = some (⟨j, op⟩, t) ∧
        (closed (machine n) U).step (r.stateAt w) ⟨j, op⟩ t ∧
        r.stateAt (w + 1) = t ∧
        ¬ P t := by
  obtain ⟨w, haw, hwb, hw1, hw2⟩ :=
    exists_exit_pred (P := fun idx => P (r.stateAt idx)) hab ha hb
  cases he : r.events.get? w with
  | none =>
    rw [stateAt_succ_of_none he] at hw2
    exact (hw2 hw1).elim
  | some e =>
    rcases e with ⟨⟨j, op⟩, t⟩
    have hpost : r.stateAt (w + 1) = t := stateAt_succ_of_some he
    rw [hpost] at hw2
    exact ⟨w, haw, hwb, hw1, j, op, t, he, run.2 w ⟨j, op⟩ t he, hpost, hw2⟩

/-- A user-specific output reply implies the corresponding global `Emits` event. -/
theorem emits_of_replyAt {U : Collection (signature n)} {r : ClosedRun U}
    {l : Nat} {i : Fin n} {b : Reply} (h : ReplyAt r l i b) :
    Emits r l b :=
  let ⟨t, he⟩ := h
  ⟨i, t, he⟩

/-- Absence of a global `Emits` event rules out every user-specific `ReplyAt`. -/
theorem not_replyAt_of_not_emits {U : Collection (signature n)} {r : ClosedRun U}
    {l : Nat} {i : Fin n} {b : Reply} (h : ¬ Emits r l b) :
    ¬ ReplyAt r l i b :=
  fun hr => h (emits_of_replyAt hr)

/-! ### Small `PC`, `cellCount`, `RMWEffect`, and `rmwStep` Micro-Lemmas -/

/-- Every absorbing control mode lies in an active user region (`.trying` or `.exit`). -/
theorem PC.active_of_canAbsorb {pc : PC} (h : pc.canAbsorb = true) :
    Active pc.region := by
  rcases (PC.canAbsorb_iff pc).mp h with h | h | h | h | h | h | h <;>
    simp [h, PC.region, Active]

private theorem cellCount_eq_zero_of_idle {U : Collection (signature n)} {s : Config U}
    (h : cellAt s = .idle) : cellCount s = 0 := by
  simp [cellCount, h]

private theorem cellCount_eq_zero_of_msg {U : Collection (signature n)} {s : Config U}
    {m : Msg} (h : cellAt s = .msg m) : cellCount s = 0 := by
  simp [cellCount, h]

private theorem cellCount_eq_zero_of_finZero {U : Collection (signature n)} {s : Config U}
    (h : cellAt s = .count (finZero n)) : cellCount s = 0 := by
  simp [cellCount, h, finZero]

private theorem rmwDelta_pcPreEq {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    {pcPre : PC} {cellPre : CellVal n}
    {pcPost : PC} {bufPost mainPost : Nat} {cellPost : CellVal n}
    (d : RMWDelta s t i pcPre cellPre pcPost bufPost mainPost cellPost) :
    pcAt s i = pcPre := d.pcPreEq

private theorem rmwDelta_pcPostEq {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    {pcPre : PC} {cellPre : CellVal n}
    {pcPost : PC} {bufPost mainPost : Nat} {cellPost : CellVal n}
    (d : RMWDelta s t i pcPre cellPre pcPost bufPost mainPost cellPost) :
    pcAt t i = pcPost := d.pcPostEq

private theorem rmwDelta_cellPostEq {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    {pcPre : PC} {cellPre : CellVal n}
    {pcPost : PC} {bufPost mainPost : Nat} {cellPost : CellVal n}
    (d : RMWDelta s t i pcPre cellPre pcPost bufPost mainPost cellPost) :
    cellAt t = cellPost := d.cellPostEq

/-- Any RMW step preserves `PC.isPostEnterTry = true`. -/
theorem rmwEffect_isPostEnterTry_preserved {U : Collection (signature n)}
    {s t : Config U} {j : Fin n}
    (heff : RMWEffect s t j) (hpre : (pcAt s j).isPostEnterTry = true) :
    (pcAt t j).isPostEnterTry = true := by
  cases heff with
  | enterIdle d | enterCount _ d | enterMsg _ d
  | supCheckEnterCrit _ _ _ d | supCheckEnterMain _ _ _ _ d | supCheckIdle _ _ _ _ d
  | supDrainEnterMain _ _ _ d | supDrainEnterCrit _ _ _ d
  | supWaitAckMainAck d | supWaitAckCritAck d
  | supSendIncMain _ _ _ d | supSendIncBuf _ _ _ _ d =>
    rw [d.pcPreEq] at hpre
    cases hpre
  | restore _ _ _ d | bufEnterMain d | mainEnterCrit d
  | recvIncMain d | recvIncBuf d | recvHandoffDone d =>
    rw [d.pcPostEq]
    rfl
  | absorb _ _ _ _ d =>
    rw [d.pcPostEq, ← d.pcPreEq]
    exact hpre
  | _ =>
    first
    | have h : pcAt s j = .supSend :=
        rmwDelta_pcPreEq (s := s) (t := t) (i := j) (pcPre := .supSend) (by assumption)
      rw [h] at hpre
      cases hpre
    | have h : pcAt s j = .supWaitAckXfer :=
        rmwDelta_pcPreEq (s := s) (t := t) (i := j) (pcPre := .supWaitAckXfer) (by assumption)
      rw [h] at hpre
      cases hpre
    | have h : RMWSpin s t j := by assumption
      rw [h.pcEq]
      exact hpre

/-- Any non-`enter` RMW step preserves `cellCount = 0`. -/
theorem rmwEffect_cellCount_zero_preserved {U : Collection (signature n)}
    {s t : Config U} {j : Fin n}
    (heff : RMWEffect s t j) (hcc : cellCount s = 0) (hne : pcAt s j ≠ .enter) :
    cellCount t = 0 := by
  cases heff with
  | enterIdle d | enterCount _ d | enterMsg _ d =>
    exact (hne d.pcPreEq).elim
  | restore _ _ _ d | bufEnterMain d | mainEnterCrit d
  | recvIncMain d | recvIncBuf d
  | supCheckEnterCrit _ _ _ d | supCheckEnterMain _ _ _ _ d
  | supDrainEnterMain _ _ _ d | supDrainEnterCrit _ _ _ d
  | supSendIncMain _ _ _ d | supSendIncBuf _ _ _ _ d =>
    exact cellCount_eq_zero_of_msg d.cellPostEq
  | supCheckIdle _ _ _ _ d =>
    exact cellCount_eq_zero_of_idle d.cellPostEq
  | absorb _ _ _ _ d | recvHandoffDone d | supWaitAckMainAck d | supWaitAckCritAck d =>
    exact cellCount_eq_zero_of_finZero d.cellPostEq
  | _ =>
    first
    | have h : cellAt t = .msg .handoffDone :=
        rmwDelta_cellPostEq (s := s) (t := t) (i := j) (cellPost := .msg .handoffDone) (by assumption)
      exact cellCount_eq_zero_of_msg h
    | have h : cellAt t = .count (finZero n) :=
        rmwDelta_cellPostEq (s := s) (t := t) (i := j) (cellPost := .count (finZero n)) (by assumption)
      exact cellCount_eq_zero_of_finZero h
    | have h : RMWSpin s t j := by assumption
      simpa [cellCount, h.cellEq] using hcc

/-- Any non-`enter` RMW step preserves `(pcAt _ j).isRestore = false`. -/
theorem rmwEffect_no_restorer_preserved {U : Collection (signature n)}
    {s t : Config U} {j : Fin n}
    (heff : RMWEffect s t j) (hnores : (pcAt s j).isRestore = false)
    (hne : pcAt s j ≠ .enter) :
    (pcAt t j).isRestore = false := by
  cases heff with
  | enterIdle d | enterCount _ d | enterMsg _ d =>
    exact (hne d.pcPreEq).elim
  | restore _ _ _ d | bufEnterMain d | mainEnterCrit d
  | recvIncMain d | recvIncBuf d | recvHandoffDone d
  | supCheckEnterCrit _ _ _ d | supCheckEnterMain _ _ _ _ d | supCheckIdle _ _ _ _ d
  | supDrainEnterMain _ _ _ d | supDrainEnterCrit _ _ _ d
  | supWaitAckMainAck d | supWaitAckCritAck d
  | supSendIncMain _ _ _ d | supSendIncBuf _ _ _ _ d =>
    rw [d.pcPostEq]
    rfl
  | absorb _ _ _ _ d =>
    rw [d.pcPostEq, ← d.pcPreEq]
    exact hnores
  | _ =>
    first
    | have h : pcAt t j = .emitRem :=
        rmwDelta_pcPostEq (s := s) (t := t) (i := j) (pcPost := .emitRem) (by assumption)
      rw [h]; rfl
    | have h : pcAt t j = .supSend :=
        rmwDelta_pcPostEq (s := s) (t := t) (i := j) (pcPost := .supSend) (by assumption)
      rw [h]; rfl
    | have h : RMWSpin s t j := by assumption
      rw [h.pcEq]
      exact hnores

/-- Any RMW step that leaves `restore m` moves the actor to `buf`. -/
theorem rmwEffect_restore_exit_buf {U : Collection (signature n)}
    {s t : Config U} {j : Fin n} {m : Msg}
    (heff : RMWEffect s t j) (hp : pcAt s j = .restore m) (hne : pcAt t j ≠ .restore m) :
    pcAt t j = .buf := by
  cases heff with
  | restore _ _ _ d =>
    exact d.pcPostEq
  | absorb _ _ hcan _ d =>
    rw [d.pcPreEq] at hp
    rw [hp] at hcan
    cases hcan
  | enterIdle d | enterCount _ d | enterMsg _ d
  | bufEnterMain d | mainEnterCrit d
  | recvIncMain d | recvIncBuf d | recvHandoffDone d
  | supCheckEnterCrit _ _ _ d | supCheckEnterMain _ _ _ _ d | supCheckIdle _ _ _ _ d
  | supDrainEnterMain _ _ _ d | supDrainEnterCrit _ _ _ d
  | supWaitAckMainAck d | supWaitAckCritAck d
  | supSendIncMain _ _ _ d | supSendIncBuf _ _ _ _ d =>
    rw [d.pcPreEq] at hp
    cases hp
  | _ =>
    first
    | have h : pcAt s j = .supSend :=
        rmwDelta_pcPreEq (s := s) (t := t) (i := j) (pcPre := .supSend) (by assumption)
      rw [h] at hp
      cases hp
    | have h : pcAt s j = .supWaitAckXfer :=
        rmwDelta_pcPreEq (s := s) (t := t) (i := j) (pcPre := .supWaitAckXfer) (by assumption)
      rw [h] at hp
      cases hp
    | have h : RMWSpin s t j := by assumption
      exact (hne (h.pcEq.trans hp)).elim

/-- No RMW step can transition a process into `inCrit`. -/
theorem rmwEffect_no_inCrit_preserved {U : Collection (signature n)}
    {s t : Config U} {j : Fin n}
    (heff : RMWEffect s t j) (hne : pcAt s j ≠ .inCrit) :
    pcAt t j ≠ .inCrit := by
  cases heff with
  | enterIdle d | enterCount _ d | enterMsg _ d
  | restore _ _ _ d | bufEnterMain d | mainEnterCrit d
  | recvIncMain d | recvIncBuf d | recvHandoffDone d
  | supCheckEnterCrit _ _ _ d | supCheckEnterMain _ _ _ _ d | supCheckIdle _ _ _ _ d
  | supDrainEnterMain _ _ _ d | supDrainEnterCrit _ _ _ d
  | supWaitAckMainAck d | supWaitAckCritAck d
  | supSendIncMain _ _ _ d | supSendIncBuf _ _ _ _ d =>
    rw [d.pcPostEq]
    intro h
    cases h
  | absorb _ _ _ _ d =>
    rw [d.pcPostEq, ← d.pcPreEq]
    exact hne
  | _ =>
    first
    | have h : pcAt t j = .emitRem :=
        rmwDelta_pcPostEq (s := s) (t := t) (i := j) (pcPost := .emitRem) (by assumption)
      rw [h]; intro hc; cases hc
    | have h : pcAt t j = .supSend :=
        rmwDelta_pcPostEq (s := s) (t := t) (i := j) (pcPost := .supSend) (by assumption)
      rw [h]; intro hc; cases hc
    | have h : RMWSpin s t j := by assumption
      rw [h.pcEq]
      exact hne

/-- Forward progress of an `enter` RMW step: it never spins and always lands in `isPostEnterTry`. -/
theorem rmw_enter_isPostEnterTry {U : Collection (signature n)}
    {s t : Config U} {j : Fin n}
    (hp : pcAt s j = .enter)
    (heffect : (procAt t j, cellAt t) = rmwStep (procAt s j) (cellAt s)) :
    (pcAt t j).isPostEnterTry = true := by
  cases hcell : cellAt s with
  | idle =>
    simp [rmwStep, hp, hcell] at heffect
    have hpc : pcAt t j = .emitCrit := congrArg ProcState.pc heffect.1
    rw [hpc]; rfl
  | count c =>
    simp [rmwStep, hp, hcell] at heffect
    have hpc : pcAt t j = .buf := congrArg ProcState.pc heffect.1
    rw [hpc]; rfl
  | msg m =>
    simp [rmwStep, hp, hcell] at heffect
    have hpc : pcAt t j = .restore m := congrArg ProcState.pc heffect.1
    rw [hpc]; rfl

/-- Forward progress of an absorbing RMW step on a strictly positive cell count:
it always zeroes the shared cell to `count (finZero n)`. -/
theorem rmw_absorb_pos {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {c : Fin (n + 1)}
    (habs : (pcAt s i).canAbsorb = true)
    (hcell : cellAt s = .count c) (hcpos : 0 < c.val)
    (heffect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    cellAt t = .count (finZero n) := by
  have hcgt : c.val > 0 := hcpos
  rcases (PC.canAbsorb_iff (pcAt s i)).mp habs with
    h | h | h | h | h | h | h <;>
    (simp [rmwStep, h, hcell, hcgt] at heffect; exact heffect.2)

/-- Forward progress of a `restore m` RMW step when the cell holds `count 0`:
it always moves the restorer to `buf` and restores `msg m`. -/
theorem rmw_restore_zero {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg} {c : Fin (n + 1)}
    (hp : pcAt s i = .restore m)
    (hcell : cellAt s = .count c) (hc0 : c.val = 0)
    (heffect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .buf ∧ cellAt t = .msg m := by
  simp [rmwStep, hp, hcell, hc0] at heffect
  exact ⟨congrArg ProcState.pc heffect.1, heffect.2⟩

/-! ### Immediate Same-User Output Service (`emitRem` and `emitCrit`) -/

/-- A process in `emitRem` eventually emits its own `done` output under `ProcessFair`. -/
theorem emitRem_emits_done {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .emitRem) :
    ∃ l ≥ k, ReplyAt r l i .done := by
  by_contra hno
  have hnd : ∀ l ≥ k, ¬ ReplyAt r l i .done := fun l le h => hno ⟨l, le, h⟩
  have hstay : ∀ l ≥ k, pcAt (r.stateAt l) i = .emitRem :=
    closedRun_persists run (k := k) (P := fun s => pcAt s i = .emitRem) hs
      fun l le ih j op t he st => by
        by_cases hji : j = i
        · subst j
          cases step_effect ((path_inv run l).regionSync i) st with
          | done _ _ _ _ =>
            exact absurd ⟨t, he⟩ (hnd l le)
          | tryEntry hp _ _ _ _ | release hp _ _ _ _ | grant hp _ _ _ =>
            rw [ih] at hp
            cases hp
          | rmw hready _ _ =>
            rw [ih] at hready
            cases hready
        · rw [step_pc_ne st (Ne.symm hji)]
          exact ih
  obtain ⟨l, le, op, t, own, he⟩ := pfair i k fun l le =>
    enabled_iff_active.mpr (by simp [hstay l le, PC.region, Active])
  have hop : op = (.port .output .done : Op (ports (signature n)) i) :=
    step_owned_from_emitRem ((path_inv run l).regionSync i)
      (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  subst hop
  exact hnd l le ⟨t, he⟩

/-- A process in `emitCrit` eventually emits its own `grant` output under `ProcessFair`. -/
theorem emitCrit_emits_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .emitCrit) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  by_contra hno
  have hng : ∀ l ≥ k, ¬ ReplyAt r l i .grant := fun l le h => hno ⟨l, le, h⟩
  have hstay : ∀ l ≥ k, pcAt (r.stateAt l) i = .emitCrit :=
    closedRun_persists run (k := k) (P := fun s => pcAt s i = .emitCrit) hs
      fun l le ih j op t he st => by
        by_cases hji : j = i
        · subst j
          cases step_effect ((path_inv run l).regionSync i) st with
          | grant _ _ _ _ =>
            exact absurd ⟨t, he⟩ (hng l le)
          | tryEntry hp _ _ _ _ | release hp _ _ _ _ | done hp _ _ _ =>
            rw [ih] at hp
            cases hp
          | rmw hready _ _ =>
            rw [ih] at hready
            cases hready
        · rw [step_pc_ne st (Ne.symm hji)]
          exact ih
  obtain ⟨l, le, op, t, own, he⟩ := pfair i k fun l le =>
    enabled_iff_active.mpr (by simp [hstay l le, PC.region, Active])
  have hop : op = (.port .output .grant : Op (ports (signature n)) i) :=
    step_owned_from_emitCrit ((path_inv run l).regionSync i)
      (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  subst hop
  exact hng l le ⟨t, he⟩

/-- On a grant-free suffix under `ProcessFair`, no process can be in `emitCrit`. -/
theorem no_emitCrit_of_grant_free {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} (hng : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∀ l ≥ k, ∀ p : Fin n, pcAt (r.stateAt l) p ≠ .emitCrit := by
  intro l hl p hp
  obtain ⟨l', hl', hrep⟩ := emitCrit_emits_grant run pfair hp
  exact hng l' (Nat.le_trans hl hl') (emits_of_replyAt hrep)

/-! ### Registration Stabilization on Grant-Free Suffixes -/

/-- Number of processes currently past the `enter` RMW step in the trying region. -/
def registeredCount {U : Collection (signature n)} (s : Config U) : Nat :=
  (Finset.univ.filter fun p : Fin n => (pcAt s p).isPostEnterTry = true).card

/-- No `enter` RMW step occurs at or after step index `k₀`. -/
def NoEnterStep {U : Collection (signature n)} (r : ClosedRun U) (k₀ : Nat) : Prop :=
  ∀ l ≥ k₀, ∀ (j : Fin n) (t : Config U),
    r.events.get? l = some (⟨j, Op.access SharedVar.cell RMWOp.step⟩, t) →
    pcAt (r.stateAt l) j ≠ .enter

private theorem registeredCount_frame {U : Collection (signature n)}
    {s t : Config U} {j : Fin n} {op : Op (ports (signature n)) j}
    (st : (closed (machine n) U).step s ⟨j, op⟩ t) :
    registeredCount t + (if (pcAt s j).isPostEnterTry = true then 1 else 0) =
    registeredCount s + (if (pcAt t j).isPostEnterTry = true then 1 else 0) :=
  card_filter_eq_of_eq_ne (i := j)
    (p := fun p => (pcAt s p).isPostEnterTry = true)
    (q := fun p => (pcAt t p).isPostEnterTry = true)
    (fun p hp => by simp [step_pc_ne st hp])

private theorem registeredCount_le_of_not_pre {U : Collection (signature n)}
    {s t : Config U} {j : Fin n} {op : Op (ports (signature n)) j}
    (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hpre : (pcAt s j).isPostEnterTry = false) :
    registeredCount s ≤ registeredCount t := by
  have hcard := registeredCount_frame st
  by_cases hpost : (pcAt t j).isPostEnterTry = true <;>
    simp [hpre, hpost] at hcard <;> omega

/-- Every non-`grant` step leaves `registeredCount` non-decreasing. -/
theorem registeredCount_mono_of_nonGrant {U : Collection (signature n)}
    {s t : Config U} {j : Fin n} {op : Op (ports (signature n)) j}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hng : op ≠ (.port .output .grant : Op (ports (signature n)) j)) :
    registeredCount s ≤ registeredCount t := by
  cases step_effect (hinv.regionSync j) st with
  | tryEntry hp _ _ _ _ =>
    exact registeredCount_le_of_not_pre st (by rw [hp]; rfl)
  | release hp _ _ _ _ =>
    exact registeredCount_le_of_not_pre st (by rw [hp]; rfl)
  | grant _ _ _ _ =>
    exact (hng rfl).elim
  | done hp _ _ _ =>
    exact registeredCount_le_of_not_pre st (by rw [hp]; rfl)
  | rmw hready heffect _ =>
    cases hpre : (pcAt s j).isPostEnterTry with
    | false => exact registeredCount_le_of_not_pre st hpre
    | true =>
      have hcard := registeredCount_frame st
      have hpost : (pcAt t j).isPostEnterTry = true :=
        rmwEffect_isPostEnterTry_preserved (rmw_effect hready heffect) hpre
      simp [hpre, hpost] at hcard
      omega

/-- Every `enter` RMW step strictly increases `registeredCount` by `1`. -/
theorem registeredCount_succ_of_enter {U : Collection (signature n)}
    {s t : Config U} {j : Fin n}
    (hinv : Inv s)
    (st : (closed (machine n) U).step s ⟨j, Op.access SharedVar.cell RMWOp.step⟩ t)
    (hp : pcAt s j = .enter) :
    registeredCount t = registeredCount s + 1 := by
  have hcard := registeredCount_frame st
  have hpre : (pcAt s j).isPostEnterTry = false := by rw [hp]; rfl
  cases step_effect (hinv.regionSync j) st with
  | rmw _ heffect _ =>
    have hpost : (pcAt t j).isPostEnterTry = true :=
      rmw_enter_isPostEnterTry hp heffect
    simp [hpre, hpost] at hcard
    omega

/-- `registeredCount` is bounded above by the finite population size `n`. -/
theorem registeredCount_le_n {U : Collection (signature n)} (s : Config U) :
    registeredCount s ≤ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun p : Fin n => (pcAt s p).isPostEnterTry = true)
  simpa [registeredCount] using h

/-- On any grant-free suffix, only finitely many `enter` RMW steps can occur. -/
theorem eventually_no_enter {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat}
    (hng : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∃ k₀ ≥ k, NoEnterStep r k₀ := by
  have hmono : ∀ l ≥ k,
      registeredCount (r.stateAt l) ≤ registeredCount (r.stateAt (l + 1)) := by
    intro l hl
    exact closedRun_step_cases run l
      (P := fun t => registeredCount (r.stateAt l) ≤ registeredCount t)
      (fun _ => Nat.le_refl _)
      (fun j op t he st => by
        have hne : op ≠ (.port .output .grant : Op (ports (signature n)) j) := by
          intro hop
          subst hop
          exact hng l hl ⟨j, t, he⟩
        exact registeredCount_mono_of_nonGrant (path_inv run l) st hne)
  have hbound : ∀ l ≥ k, registeredCount (r.stateAt l) ≤ n :=
    fun l _ => registeredCount_le_n (r.stateAt l)
  obtain ⟨k₀, hk₀, hconst⟩ := exists_stabilization_of_mono_bounded hmono hbound
  refine ⟨k₀, hk₀, fun l hl j t he hp => ?_⟩
  have hpost : r.stateAt (l + 1) = t := stateAt_succ_of_some he
  have hinc := registeredCount_succ_of_enter (path_inv run l)
    (run.2 l ⟨j, Op.access SharedVar.cell RMWOp.step⟩ t he) hp
  have h1 : registeredCount (r.stateAt l) = registeredCount (r.stateAt k₀) := hconst l hl
  have h2 : registeredCount (r.stateAt (l + 1)) = registeredCount (r.stateAt k₀) :=
    hconst (l + 1) (Nat.le_trans hl (Nat.le_succ l))
  rw [hpost] at h2
  omega

/-! ### Post-Stabilization Persistence (`cellCount = 0`, No Restorers, No `inCrit`) -/

/-- Any step other than an `enter` RMW preserves `cellCount = 0`. -/
theorem cellCount_zero_step {U : Collection (signature n)} {s t : Config U}
    {j : Fin n} {op : Op (ports (signature n)) j}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hcc : cellCount s = 0)
    (hne : op = (.access .cell .step : Op (ports (signature n)) j) → pcAt s j ≠ .enter) :
    cellCount t = 0 := by
  cases step_effect (hinv.regionSync j) st with
  | tryEntry _ _ _ _ hc | release _ _ _ _ hc | grant _ _ _ hc | done _ _ _ hc =>
    simpa [cellCount, hc] using hcc
  | rmw hready heffect _ =>
    exact rmwEffect_cellCount_zero_preserved (rmw_effect hready heffect) hcc (hne rfl)

/-- Under `NoEnterStep r k₀`, once `cellCount` is `0` at `k₁ ≥ k₀`, it remains `0` forever. -/
theorem cellCount_zero_persists {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k₀ k₁ : Nat}
    (hk : k₀ ≤ k₁) (hne : NoEnterStep r k₀)
    (hcc : cellCount (r.stateAt k₁) = 0) :
    ∀ l ≥ k₁, cellCount (r.stateAt l) = 0 :=
  closedRun_persists run (k := k₁) (P := fun s => cellCount s = 0) hcc
    fun l hl ih j op t he st =>
      cellCount_zero_step (path_inv run l) st ih fun hop => by
        subst hop
        exact hne l (Nat.le_trans hk hl) j t he

/-- Any step other than an `enter` RMW preserves the absence of restorers. -/
theorem no_restorer_step {U : Collection (signature n)} {s t : Config U}
    {j : Fin n} {op : Op (ports (signature n)) j}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hnores : ∀ p : Fin n, (pcAt s p).isRestore = false)
    (hne : op = (.access .cell .step : Op (ports (signature n)) j) → pcAt s j ≠ .enter) :
    ∀ p : Fin n, (pcAt t p).isRestore = false := by
  intro p
  by_cases hpj : p = j
  · subst p
    cases step_effect (hinv.regionSync j) st with
    | tryEntry _ hti _ _ _ =>
      have hpc : pcAt t j = .enter := congrArg ProcState.pc hti
      rw [hpc]; rfl
    | release _ hti _ _ _ =>
      have hpc : pcAt t j = .supCheck := congrArg ProcState.pc hti
      rw [hpc]; rfl
    | grant _ hti _ _ =>
      have hpc : pcAt t j = .inCrit := congrArg ProcState.pc hti
      rw [hpc]; rfl
    | done _ hti _ _ =>
      have hpc : pcAt t j = .rem := congrArg ProcState.pc hti
      rw [hpc]; rfl
    | rmw hready heffect _ =>
      exact rmwEffect_no_restorer_preserved (rmw_effect hready heffect) (hnores j) (hne rfl)
  · rw [step_pc_ne st hpj]
    exact hnores p

/-- Under `NoEnterStep r k₀`, once no process is in a `restore` mode at `k₂ ≥ k₀`,
no process is ever in a `restore` mode thereafter. -/
theorem no_restorer_persists {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k₀ k₂ : Nat}
    (hk : k₀ ≤ k₂) (hne : NoEnterStep r k₀)
    (hnores : ∀ p : Fin n, (pcAt (r.stateAt k₂) p).isRestore = false) :
    ∀ l ≥ k₂, ∀ p : Fin n, (pcAt (r.stateAt l) p).isRestore = false :=
  closedRun_persists run (k := k₂) (P := fun s => ∀ p : Fin n, (pcAt s p).isRestore = false) hnores
    fun l hl ih j op t he st =>
      no_restorer_step (path_inv run l) st ih fun hop => by
        subst hop
        exact hne l (Nat.le_trans hk hl) j t he

/-- Any non-`grant` step preserves the absence of processes in `inCrit`. -/
theorem no_inCrit_step {U : Collection (signature n)} {s t : Config U}
    {j : Fin n} {op : Op (ports (signature n)) j}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hnic : ∀ p : Fin n, pcAt s p ≠ .inCrit)
    (hng : op ≠ (.port .output .grant : Op (ports (signature n)) j)) :
    ∀ p : Fin n, pcAt t p ≠ .inCrit := by
  intro p
  by_cases hpj : p = j
  · subst p
    cases step_effect (hinv.regionSync j) st with
    | tryEntry _ hti _ _ _ =>
      have hpc : pcAt t j = .enter := congrArg ProcState.pc hti
      rw [hpc]; intro h; cases h
    | release _ hti _ _ _ =>
      have hpc : pcAt t j = .supCheck := congrArg ProcState.pc hti
      rw [hpc]; intro h; cases h
    | grant _ _ _ _ =>
      exact (hng rfl).elim
    | done _ hti _ _ =>
      have hpc : pcAt t j = .rem := congrArg ProcState.pc hti
      rw [hpc]; intro h; cases h
    | rmw hready heffect _ =>
      exact rmwEffect_no_inCrit_preserved (rmw_effect hready heffect) (hnic j)
  · rw [step_pc_ne st hpj]
    exact hnic p

/-- On a grant-free suffix, once no process is in `inCrit` at `k₁ ≥ k`, no process
is in `inCrit` thereafter. -/
theorem no_inCrit_persists {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k k₁ : Nat}
    (hk : k ≤ k₁) (hng : ∀ l ≥ k, ¬ Emits r l .grant)
    (hnic : ∀ p : Fin n, pcAt (r.stateAt k₁) p ≠ .inCrit) :
    ∀ l ≥ k₁, ∀ p : Fin n, pcAt (r.stateAt l) p ≠ .inCrit :=
  closedRun_persists run (k := k₁) (P := fun s => ∀ p : Fin n, pcAt s p ≠ .inCrit) hnic
    fun l hl ih j op t he st =>
      no_inCrit_step (path_inv run l) st ih fun hop => by
        subst hop
        exact hng l (Nat.le_trans hk hl) ⟨j, t, he⟩

/-! ### Count Absorption and Restorer Completion under `ProcessFair` -/

/-- If process `a` is in an absorbing mode (`PC.canAbsorb = true`) at `k₀` under
`NoEnterStep r k₀` and `ProcessFair r`, then `cellCount` eventually reaches `0`
and stays `0` forever. -/
theorem eventually_cellCount_zero_of_absorber {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k₀ : Nat} (hne : NoEnterStep r k₀) {a : Fin n}
    (habs : (pcAt (r.stateAt k₀) a).canAbsorb = true) :
    ∃ k₁ ≥ k₀, ∀ l ≥ k₁, cellCount (r.stateAt l) = 0 := by
  by_cases hex : ∃ k₁ ≥ k₀, cellCount (r.stateAt k₁) = 0
  · obtain ⟨k₁, hk₁, hcc⟩ := hex
    exact ⟨k₁, hk₁, cellCount_zero_persists run hk₁ hne hcc⟩
  · exfalso
    have hpos : ∀ l ≥ k₀, 0 < cellCount (r.stateAt l) := by
      intro l hl
      have hne0 : cellCount (r.stateAt l) ≠ 0 := fun h => hex ⟨l, hl, h⟩
      omega
    have hstay : ∀ l ≥ k₀, pcAt (r.stateAt l) a = pcAt (r.stateAt k₀) a :=
      closedRun_persists run (k := k₀) (P := fun s => pcAt s a = pcAt (r.stateAt k₀) a) rfl
        fun l hl ih j op t he st => by
          by_cases hja : j = a
          · subst j
            have hpa_abs : (pcAt (r.stateAt l) a).canAbsorb = true := by
              rw [ih]; exact habs
            have hcc := hpos l hl
            cases hcell : cellAt (r.stateAt l) with
            | idle | msg _ =>
              simp [cellCount, hcell] at hcc
            | count c =>
              have hcpos : 0 < c.val := by simpa [cellCount, hcell] using hcc
              cases step_effect ((path_inv run l).regionSync a) st with
              | tryEntry hp _ _ _ _ | release hp _ _ _ _ | grant hp _ _ _ | done hp _ _ _ =>
                rw [hp] at hpa_abs
                cases hpa_abs
              | rmw _ heffect _ =>
                have hcell_t : cellAt t = .count (finZero n) :=
                  rmw_absorb_pos hpa_abs hcell hcpos heffect
                have hpost : r.stateAt (l + 1) = t := stateAt_succ_of_some he
                have hcc_next : cellCount (r.stateAt (l + 1)) = 0 := by
                  rw [hpost]
                  exact cellCount_eq_zero_of_finZero hcell_t
                exact (hex ⟨l + 1, Nat.le_trans hl (Nat.le_succ l), hcc_next⟩).elim
          · rw [step_pc_ne st (Ne.symm hja)]
            exact ih
    obtain ⟨l, hl, op, t, own, he⟩ := pfair a k₀ fun l hl =>
      enabled_iff_active.mpr (PC.active_of_canAbsorb (by rw [hstay l hl]; exact habs))
    have hpa_abs : (pcAt (r.stateAt l) a).canAbsorb = true := by
      rw [hstay l hl]; exact habs
    have hop : op = (.access .cell .step : Op (ports (signature n)) a) :=
      step_owned_from_rmwReady ((path_inv run l).regionSync a)
        (run.2 l ⟨a, op⟩ t he) own (PC.rmwReady_of_canAbsorb hpa_abs)
    subst hop
    have hcc := hpos l hl
    cases hcell : cellAt (r.stateAt l) with
    | idle | msg _ =>
      simp [cellCount, hcell] at hcc
    | count c =>
      have hcpos : 0 < c.val := by simpa [cellCount, hcell] using hcc
      cases step_effect ((path_inv run l).regionSync a)
          (run.2 l ⟨a, Op.access SharedVar.cell RMWOp.step⟩ t he) with
      | rmw _ heffect _ =>
        have hcell_t : cellAt t = .count (finZero n) :=
          rmw_absorb_pos hpa_abs hcell hcpos heffect
        have hpost : r.stateAt (l + 1) = t := stateAt_succ_of_some he
        have hcc_next : cellCount (r.stateAt (l + 1)) = 0 := by
          rw [hpost]
          exact cellCount_eq_zero_of_finZero hcell_t
        exact hex ⟨l + 1, Nat.le_trans hl (Nat.le_succ l), hcc_next⟩

/-- Under `NoEnterStep r k₀` and `ProcessFair r`, if a strictly positive cell count
at `k₀` has an absorbing owner, then `cellCount` eventually reaches `0` and persists. -/
theorem eventually_cellCount_zero_of_absorber_at {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k₀ : Nat} (hne : NoEnterStep r k₀)
    (habs : 0 < cellCount (r.stateAt k₀) → ∃ a : Fin n, (pcAt (r.stateAt k₀) a).canAbsorb = true) :
    ∃ k₁ ≥ k₀, ∀ l ≥ k₁, cellCount (r.stateAt l) = 0 := by
  by_cases h0 : cellCount (r.stateAt k₀) = 0
  · exact ⟨k₀, Nat.le_refl k₀, cellCount_zero_persists run (Nat.le_refl k₀) hne h0⟩
  · have hpos : 0 < cellCount (r.stateAt k₀) := by omega
    obtain ⟨a, ha⟩ := habs hpos
    exact eventually_cellCount_zero_of_absorber run pfair hne ha

/-- Once `NoEnterStep` and `cellCount = 0` hold forever, any pending restorer completes
its restoration under `ProcessFair` and no restorer exists thereafter. -/
theorem eventually_no_restorer {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k₀ k₁ : Nat} (hk : k₀ ≤ k₁) (hne : NoEnterStep r k₀)
    (hcc : ∀ l ≥ k₁, cellCount (r.stateAt l) = 0) :
    ∃ k₂ ≥ k₁, ∀ l ≥ k₂, ∀ p : Fin n, (pcAt (r.stateAt l) p).isRestore = false := by
  by_cases h0 : ∀ p : Fin n, (pcAt (r.stateAt k₁) p).isRestore = false
  · exact ⟨k₁, Nat.le_refl k₁, no_restorer_persists run hk hne h0⟩
  · have hexp : ∃ p : Fin n, ¬ ((pcAt (r.stateAt k₁) p).isRestore = false) :=
      Classical.not_forall.mp h0
    rcases hexp with ⟨p, hp⟩
    have hpr : (pcAt (r.stateAt k₁) p).isRestore = true := by
      cases h : (pcAt (r.stateAt k₁) p).isRestore with
      | false => exact (hp h).elim
      | true => rfl
    cases hpm : pcAt (r.stateAt k₁) p with
    | restore m =>
      by_cases hex : ∃ l ≥ k₁, pcAt (r.stateAt l) p ≠ .restore m
      · obtain ⟨l, hl, hne_m⟩ := hex
        obtain ⟨w, hkw, _, hw1, j, op, t, _, st, hpost, hw2⟩ :=
          exists_exit_step run (P := fun s => pcAt s p = .restore m) hl hpm hne_m
        have hjp : j = p := by
          by_contra hne_jp
          have hsame : pcAt t p = pcAt (r.stateAt w) p := step_pc_ne st (Ne.symm hne_jp)
          exact hw2 (hsame.trans hw1)
        subst j
        have hnores_t : ∀ q : Fin n, (pcAt t q).isRestore = false := by
          intro q
          by_cases hqp : q = p
          · subst q
            cases step_effect ((path_inv run w).regionSync p) st with
            | tryEntry hp' _ _ _ _ | release hp' _ _ _ _ | grant hp' _ _ _ | done hp' _ _ _ =>
              rw [hw1] at hp'
              cases hp'
            | rmw hready heffect _ =>
              have hbuf : pcAt t p = .buf :=
                rmwEffect_restore_exit_buf (rmw_effect hready heffect) hw1 hw2
              rw [hbuf]; rfl
          · rw [step_pc_ne st hqp]
            cases hqr : (pcAt (r.stateAt w) q).isRestore with
            | false => rfl
            | true =>
              have hprw : (pcAt (r.stateAt w) p).isRestore = true := by rw [hw1]; rfl
              exact (hqp ((path_inv run w).restorerUnique q p hqr hprw)).elim
        have hnores_next : ∀ q : Fin n, (pcAt (r.stateAt (w + 1)) q).isRestore = false := by
          rw [hpost]
          exact hnores_t
        have hk2 : k₁ ≤ w + 1 := Nat.le_trans hkw (Nat.le_succ w)
        exact ⟨w + 1, hk2, no_restorer_persists run (Nat.le_trans hk hk2) hne hnores_next⟩
      · exfalso
        have hstay : ∀ l ≥ k₁, pcAt (r.stateAt l) p = .restore m := fun l hl =>
          Classical.byContradiction fun hne_m => hex ⟨l, hl, hne_m⟩
        obtain ⟨l, hl, op, t, own, he⟩ := pfair p k₁ fun l hl =>
          enabled_iff_active.mpr (by simp [hstay l hl, PC.region, Active])
        have hready : (pcAt (r.stateAt l) p).rmwReady = true := by
          rw [hstay l hl]; rfl
        have hop : op = (.access .cell .step : Op (ports (signature n)) p) :=
          step_owned_from_rmwReady ((path_inv run l).regionSync p)
            (run.2 l ⟨p, op⟩ t he) own hready
        subst hop
        obtain ⟨c, hc⟩ := (path_inv run l).restorerCell p m (hstay l hl)
        have hc0 : c.val = 0 := by
          have := hcc l hl
          simpa [cellCount, hc] using this
        cases step_effect ((path_inv run l).regionSync p)
            (run.2 l ⟨p, Op.access SharedVar.cell RMWOp.step⟩ t he) with
        | rmw _ heffect _ =>
          have hbuf : pcAt t p = .buf := (rmw_restore_zero (hstay l hl) hc hc0 heffect).1
          have hpost : r.stateAt (l + 1) = t := stateAt_succ_of_some he
          have hst : pcAt (r.stateAt (l + 1)) p = .restore m :=
            hstay (l + 1) (Nat.le_trans hl (Nat.le_succ l))
          rw [hpost, hbuf] at hst
          cases hst
    | _ =>
      rw [hpm] at hpr
      cases hpr

/-! ### Quiet Suffixes and Invariant Owner Characterization -/

/-- A quiet suffix from `k₂` onward: no `enter` RMW steps, zero cell count, and no restorers. -/
structure QuietSuffix {U : Collection (signature n)} (r : ClosedRun U) (k₂ : Nat) : Prop where
  noEnter    : NoEnterStep r k₂
  zeroCount  : ∀ l ≥ k₂, cellCount (r.stateAt l) = 0
  noRestorer : ∀ l ≥ k₂, ∀ p : Fin n, (pcAt (r.stateAt l) p).isRestore = false

theorem QuietSuffix.mono {U : Collection (signature n)} {r : ClosedRun U}
    {k₂ k₃ : Nat} (hq : QuietSuffix r k₂) (hle : k₂ ≤ k₃) :
    QuietSuffix r k₃ where
  noEnter := fun l hl => hq.noEnter l (Nat.le_trans hle hl)
  zeroCount := fun l hl => hq.zeroCount l (Nat.le_trans hle hl)
  noRestorer := fun l hl => hq.noRestorer l (Nat.le_trans hle hl)

/-- On a quiet suffix, any logical token resides directly in the shared cell. -/
theorem QuietSuffix.cell_eq_msg_of_hasToken {U : Collection (signature n)} {r : ClosedRun U}
    {k₂ l : Nat} (hq : QuietSuffix r k₂) (hl : k₂ ≤ l) {m : Msg}
    (htok : hasToken (r.stateAt l) m) :
    cellAt (r.stateAt l) = .msg m := by
  rcases htok with hc | ⟨p, hp⟩
  · exact hc
  · have hnr := hq.noRestorer l hl p
    rw [hp] at hnr
    cases hnr

/-- On a quiet suffix, a non-idle shared cell with no token holds `count 0`. -/
theorem QuietSuffix.cell_count_zero_of_no_token {U : Collection (signature n)} {r : ClosedRun U}
    {k₂ l : Nat} (hq : QuietSuffix r k₂) (hl : k₂ ≤ l)
    (hne : cellAt (r.stateAt l) ≠ .idle) (hnt : ∀ m : Msg, ¬ hasToken (r.stateAt l) m) :
    ∃ c : Fin (n + 1), cellAt (r.stateAt l) = .count c ∧ c.val = 0 := by
  cases hcell : cellAt (r.stateAt l) with
  | idle => exact (hne hcell).elim
  | msg m => exact (hnt m (Or.inl hcell)).elim
  | count c =>
    have hc0 : c.val = 0 := by
      have := hq.zeroCount l hl
      simpa [cellCount, hcell] using this
    exact ⟨c, rfl, hc0⟩

/-- Under `Inv`, any strictly positive shared cell count has either an absorbing owner
(`PC.canAbsorb = true`) or a solo supervisor in `emitCrit` or `inCrit`. -/
theorem owner_of_cellCount_pos_of_inv {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) (hpos : 0 < cellCount s) :
    (∃ a : Fin n, (pcAt s a).canAbsorb = true) ∨
    (∃ sup : Fin n, pcAt s sup = .emitCrit ∨ pcAt s sup = .inCrit) := by
  have hne : cellAt s ≠ .idle := by
    intro hidle
    simp [cellCount, hidle] at hpos
  cases hinv.phase with
  | idle hcell _ _ _ =>
    exact (hne hcell).elim
  | soloSup sup _ _ _ _ htok =>
    cases hpc : pcAt s sup with
    | emitCrit => exact Or.inr ⟨sup, Or.inl hpc⟩
    | inCrit => exact Or.inr ⟨sup, Or.inr hpc⟩
    | supCheck | supDrain | supWaitAckMain | supWaitAckCrit =>
      exact Or.inl ⟨sup, by rw [hpc]; rfl⟩
    | _ =>
      simp [SoloSupToken, hpc] at htok
  | handoffPair _ recv _ _ _ hrecv _ _ _ =>
    exact Or.inl ⟨recv, by rw [hrecv]; rfl⟩
  | soloRecv recv _ hrecv _ _ _ =>
    exact Or.inl ⟨recv, by rw [hrecv]; rfl⟩

/-- Under `Inv`, the presence of any absorbing owner rules out any process in `inCrit`. -/
theorem no_inCrit_of_absorber_of_inv {U : Collection (signature n)} {s : Config U}
    (hinv : Inv s) {a : Fin n} (habs : (pcAt s a).canAbsorb = true) :
    ∀ p : Fin n, pcAt s p ≠ .inCrit := by
  intro p hp
  have hpsup : (pcAt s p).isSup = true := by rw [hp]; rfl
  cases hinv.phase with
  | idle _ hnosup _ _ =>
    have := hnosup p
    rw [hpsup] at this
    cases this
  | soloSup sup _ huniq hnorecv _ _ =>
    have hps : p = sup := huniq p hpsup
    subst p
    rcases (PC.canAbsorb_iff (pcAt s a)).mp habs with
      ha | ha | ha | ha | ha | ha | ha
    · exact hnorecv a ha
    all_goals
      have hasup : (pcAt s a).isSup = true := by rw [ha]; rfl
      have has : a = sup := huniq a hasup
      rw [has] at ha
      rw [ha] at hp
      cases hp
  | handoffPair sup _ _ _ huniq _ _ _ htok =>
    have hps : p = sup := huniq p hpsup
    subst p
    simp [HandoffToken, hp] at htok
  | soloRecv _ hnosup _ _ _ _ =>
    have := hnosup p
    rw [hpsup] at this
    cases this

/-- On a grant-free suffix under `ProcessFair`, any strictly positive cell count has
either an absorbing owner or a supervisor in `inCrit` (`emitCrit` is impossible). -/
theorem absorber_or_inCrit_of_cellCount_pos {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k l : Nat} (hng : ∀ m ≥ k, ¬ Emits r m .grant) (hl : k ≤ l)
    (hpos : 0 < cellCount (r.stateAt l)) :
    (∃ a : Fin n, (pcAt (r.stateAt l) a).canAbsorb = true) ∨
    (∃ sup : Fin n, pcAt (r.stateAt l) sup = .inCrit) := by
  rcases owner_of_cellCount_pos_of_inv (path_inv run l) hpos with habs | ⟨sup, hcrit | hin⟩
  · exact Or.inl habs
  · exact (no_emitCrit_of_grant_free run pfair hng l hl sup hcrit).elim
  · exact Or.inr ⟨sup, hin⟩

/-- Main quiet-suffix theorem: on a grant-free suffix under weak per-process fairness,
if every strictly positive cell count has an absorbing owner, then there is a quiet
suffix (`NoEnterStep`, `cellCount = 0`, and no restorers). -/
theorem eventually_quietSuffix {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} (hng : ∀ l ≥ k, ¬ Emits r l .grant)
    (habs : ∀ l ≥ k, 0 < cellCount (r.stateAt l) →
      ∃ a : Fin n, (pcAt (r.stateAt l) a).canAbsorb = true) :
    ∃ k₂ ≥ k, QuietSuffix r k₂ := by
  obtain ⟨k₀, hk₀, hne⟩ := eventually_no_enter run hng
  obtain ⟨k₁, hk₁, hcc⟩ :=
    eventually_cellCount_zero_of_absorber_at run pfair hne (habs k₀ hk₀)
  obtain ⟨k₂, hk₂, hnr⟩ := eventually_no_restorer run pfair hk₁ hne hcc
  refine ⟨k₂, Nat.le_trans hk₀ (Nat.le_trans hk₁ hk₂), ?_⟩
  exact ⟨fun l hl => hne l (Nat.le_trans (Nat.le_trans hk₁ hk₂) hl),
    fun l hl => hcc l (Nat.le_trans hk₂ hl), hnr⟩

/-- On a grant-free suffix under `ProcessFair`, if no process is in `inCrit` at `k`,
then `Inv` automatically supplies an absorbing owner whenever `cellCount > 0`,
yielding a quiet suffix without any extra assumption. -/
theorem eventually_quietSuffix_of_no_inCrit {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} (hng : ∀ l ≥ k, ¬ Emits r l .grant)
    (hnic : ∀ p : Fin n, pcAt (r.stateAt k) p ≠ .inCrit) :
    ∃ k₂ ≥ k, QuietSuffix r k₂ := by
  have hnic_all : ∀ l ≥ k, ∀ p : Fin n, pcAt (r.stateAt l) p ≠ .inCrit :=
    no_inCrit_persists run (Nat.le_refl k) hng hnic
  exact eventually_quietSuffix run pfair hng fun l hl hpos => by
    rcases absorber_or_inCrit_of_cellCount_pos run pfair hng hl hpos with habs | ⟨sup, hin⟩
    · exact habs
    · exact (hnic_all l hl sup hin).elim

/-- On a grant-free suffix under `ProcessFair`, having any absorbing owner at `k`
(e.g., an active exiting supervisor or receiver) yields a quiet suffix without
assuming `HoldersReturn`. -/
theorem eventually_quietSuffix_of_absorber {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} {a : Fin n} (hng : ∀ l ≥ k, ¬ Emits r l .grant)
    (habs : (pcAt (r.stateAt k) a).canAbsorb = true) :
    ∃ k₂ ≥ k, QuietSuffix r k₂ :=
  eventually_quietSuffix_of_no_inCrit run pfair hng
    (no_inCrit_of_absorber_of_inv (path_inv run k) habs)

/-- On a grant-free suffix under `ProcessFair`, an `idle` cell at `k` rules out
`inCrit` and yields a quiet suffix. -/
theorem eventually_quietSuffix_of_idle {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} (hng : ∀ l ≥ k, ¬ Emits r l .grant)
    (hidle : cellAt (r.stateAt k) = .idle) :
    ∃ k₂ ≥ k, QuietSuffix r k₂ := by
  refine eventually_quietSuffix_of_no_inCrit run pfair hng fun p hp => ?_
  have hpsup : (pcAt (r.stateAt k) p).isSup = true := by rw [hp]; rfl
  cases (path_inv run k).phase with
  | idle _ hnosup _ _ =>
    have := hnosup p
    rw [hpsup] at this
    cases this
  | soloSup _ _ _ _ hne _ => exact (hne hidle).elim
  | handoffPair _ _ _ _ _ _ _ hne _ => exact (hne hidle).elim
  | soloRecv _ _ _ _ hne _ => exact (hne hidle).elim

end Quiet

end DistributedAlgorithms.MutualExclusion.BufferMainME

import DistributedAlgorithms.MutualExclusion.BufferMainME.Quiet
import DistributedAlgorithms.MutualExclusion.BufferMainME.ProgressMoves

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

variable {n : Nat}

/-! ### Part 1: Rank Checkpoint (Potential, View Equivalence, and Step Transition) -/

/-- Phase stride exceeding every within-phase offset (`≤ 4 * n + 1`). -/
def rankStride (n : Nat) : Nat :=
  4 * n + 4

/-- Local progress potential of a process state. -/
def procRank (n : Nat) : ProcState → Nat
  | ⟨.emitCrit, _, _⟩       => 0
  | ⟨.recvState, _, _⟩      => 1 * rankStride n
  | ⟨.main, _, _⟩           => 2 * rankStride n
  | ⟨.buf, _, _⟩            => 3 * rankStride n
  | ⟨.enter, _, _⟩          => 4 * rankStride n
  | ⟨.rem, _, _⟩            => 5 * rankStride n
  | ⟨.emitRem, _, _⟩        => 6 * rankStride n
  | ⟨.supSend, b, m⟩        => 7 * rankStride n + 2 * (b + m)
  | ⟨.supWaitAckXfer, b, m⟩ => 7 * rankStride n + 2 * (b + m) + 1
  | ⟨.supWaitAckCrit, _, _⟩ => 8 * rankStride n
  | ⟨.supDrain, b, _⟩       => 9 * rankStride n + 2 * b
  | ⟨.supWaitAckMain, b, _⟩ => 9 * rankStride n + 2 * b + 1
  | ⟨.supCheck, _, _⟩       => 10 * rankStride n
  | ⟨.inCrit, _, _⟩         => 11 * rankStride n
  | ⟨.restore _, _, _⟩      => 0

/-- Shared-cell bonus giving slack for receive-increment steps that preserve local rank. -/
def cellBonus : CellVal n → Nat
  | .idle             => 0
  | .count _          => 0
  | .msg .incBuf      => 1
  | .msg .incMain     => 1
  | .msg .enterMain   => 0
  | .msg .ackMain     => 0
  | .msg .enterCrit   => 0
  | .msg .ackCrit     => 0
  | .msg .ackXfer     => 0
  | .msg .handoffDone => 0

/-- Global progress potential: `2 * ∑ local ranks + cellBonus`. -/
def stateRank {U : Collection (signature n)} (s : Config U) : Nat :=
  2 * (∑ i : Fin n, procRank n (procAt s i)) + cellBonus (cellAt s)

/-- Process-local and shared-cell projection equality between two configurations. -/
def SameView {U : Collection (signature n)} (s t : Config U) : Prop :=
  (∀ j : Fin n, procAt s j = procAt t j) ∧ cellAt s = cellAt t

theorem SameView.refl {U : Collection (signature n)} (s : Config U) : SameView s s :=
  ⟨fun _ => rfl, rfl⟩

theorem SameView.symm {U : Collection (signature n)} {s t : Config U}
    (h : SameView s t) : SameView t s :=
  ⟨fun j => (h.1 j).symm, h.2.symm⟩

theorem SameView.trans {U : Collection (signature n)} {s t u : Config U}
    (h₁ : SameView s t) (h₂ : SameView t u) : SameView s u :=
  ⟨fun j => (h₁.1 j).trans (h₂.1 j), h₁.2.trans h₂.2⟩

theorem SameView.stateRank_eq {U : Collection (signature n)} {s t : Config U}
    (h : SameView s t) : stateRank s = stateRank t := by
  unfold stateRank
  have hsum : (∑ j : Fin n, procRank n (procAt s j)) =
      (∑ j : Fin n, procRank n (procAt t j)) :=
    Finset.sum_congr rfl fun j _ => congrArg (procRank n) (h.1 j)
  rw [hsum, h.2]

theorem SameView.canAdvance {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} (h : SameView s t) (hadv : CanAdvance s i) : CanAdvance t i := by
  rcases hadv with hp | hp | ⟨hready, hchg⟩
  · left
    exact (congrArg ProcState.pc (h.1 i)).symm.trans hp
  · right; left
    exact (congrArg ProcState.pc (h.1 i)).symm.trans hp
  · right; right
    have hpc : pcAt t i = pcAt s i := (congrArg ProcState.pc (h.1 i)).symm
    refine ⟨?_, ?_⟩
    · rw [hpc]; exact hready
    · rw [← h.1 i, ← h.2]; exact hchg

theorem SameView.enabled {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} (h : SameView s t) (hen : Enabled (machine n) U s i) :
    Enabled (machine n) U t i := by
  rw [enabled_iff_active] at hen ⊢
  have hpc : pcAt t i = pcAt s i := (congrArg ProcState.pc (h.1 i)).symm
  rw [hpc]
  exact hen

private theorem procState_eq : ∀ {a b : ProcState},
    a.pc = b.pc → a.buf = b.buf → a.main = b.main → a = b
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

private theorem procRank_at {U : Collection (signature n)} {s : Config U} {i : Fin n}
    {pc : PC} (h : pcAt s i = pc) :
    procRank n (procAt s i) = procRank n ⟨pc, bufAt s i, mainAt s i⟩ :=
  congrArg (procRank n) (procState_eq h rfl rfl)

private theorem cellBonus_le_one (cell : CellVal n) : cellBonus cell ≤ 1 := by
  cases cell with
  | idle => simp [cellBonus]
  | count _ => simp [cellBonus]
  | msg m => cases m <;> simp [cellBonus]

private theorem stateRank_lt_of_procRank_lt {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hlt : procRank n (procAt t i) < procRank n (procAt s i)) :
    stateRank t < stateRank s := by
  have hsum :
      (∑ j : Fin n, procRank n (procAt t j)) + procRank n (procAt s i) =
      (∑ j : Fin n, procRank n (procAt s j)) + procRank n (procAt t i) :=
    sum_eq_of_eq_ne fun j hne => congrArg (procRank n) (step_proc_ne st hne)
  have hbt : cellBonus (cellAt t) ≤ 1 := cellBonus_le_one (cellAt t)
  unfold stateRank
  omega

private theorem stateRank_lt_of_bonus_lt {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (heq : procRank n (procAt t i) = procRank n (procAt s i))
    (hlt : cellBonus (cellAt t) < cellBonus (cellAt s)) :
    stateRank t < stateRank s := by
  have hsum :
      (∑ j : Fin n, procRank n (procAt t j)) + procRank n (procAt s i) =
      (∑ j : Fin n, procRank n (procAt s j)) + procRank n (procAt t i) :=
    sum_eq_of_eq_ne fun j hne => congrArg (procRank n) (step_proc_ne st hne)
  unfold stateRank
  omega

private theorem sameView_of_spin {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hspin : RMWSpin s t i) :
    SameView s t := by
  refine ⟨fun j => ?_, hspin.cellEq.symm⟩
  by_cases hji : j = i
  · subst hji; exact hspin.procEq.symm
  · exact (step_proc_ne st hji).symm

/-- Single-step rank transition: every quiet, grant-free step either preserves the
process/cell view (spin) or strictly decreases `stateRank`. -/
theorem quiet_step_rank_or_sameView {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (signature n)) i}
    (inv : Inv s)
    (zero : cellCount s = 0)
    (noRestore : ∀ p : Fin n, (pcAt s p).isRestore = false)
    (noEnter : op = .access .cell .step → pcAt s i ≠ .enter)
    (noGrant : op ≠ .port .output .grant)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    SameView s t ∨ stateRank t < stateRank s := by
  have hse := step_effect (inv.regionSync i) st
  cases hse with
  | tryEntry hp hpost _ _ _ =>
    right
    apply stateRank_lt_of_procRank_lt st
    rw [hpost, procRank_at hp]
    simp only [procRank, rankStride]
    omega
  | release hp hpost _ _ _ =>
    right
    apply stateRank_lt_of_procRank_lt st
    rw [hpost, procRank_at hp]
    simp only [procRank, rankStride]
    omega
  | grant _ _ _ _ =>
    exact (noGrant rfl).elim
  | done hp hpost _ _ =>
    right
    apply stateRank_lt_of_procRank_lt st
    rw [hpost, procRank_at hp]
    simp only [procRank, rankStride]
    omega
  | rmw hready heff _ =>
    have hne : pcAt s i ≠ .enter := noEnter rfl
    cases rmw_effect hready heff with
    | enterIdle d =>
      exact (hne d.pcPreEq).elim
    | enterCount _ d =>
      exact (hne d.pcPreEq).elim
    | enterMsg _ d =>
      exact (hne d.pcPreEq).elim
    | restore _ _ _ d =>
      have hr := noRestore i
      rw [d.pcPreEq] at hr
      simp [PC.isRestore] at hr
    | bufEnterMain d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | mainEnterCrit d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | absorb _ c _ hpos d =>
      have hz : c.val = 0 := by
        unfold cellCount at zero
        rw [d.cellPreEq] at zero
        exact zero
      omega
    | recvIncMain d =>
      right
      apply stateRank_lt_of_bonus_lt st
      · rw [d.procPostEq, procRank_at d.pcPreEq]
        rfl
      · rw [d.cellPostEq, d.cellPreEq]
        simp [cellBonus]
    | recvIncBuf d =>
      right
      apply stateRank_lt_of_bonus_lt st
      · rw [d.procPostEq, procRank_at d.pcPreEq]
        rfl
      · rw [d.cellPostEq, d.cellPreEq]
        simp [cellBonus]
    | recvHandoffDone d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supCheckEnterCrit _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supCheckEnterMain _ _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      obtain ⟨hb, _⟩ := count_bounds inv i
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supCheckIdle _ _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supDrainEnterMain _ _ hbuf d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supDrainEnterCrit _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supWaitAckMainAck d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supWaitAckCritAck d =>
      right
      apply stateRank_lt_of_procRank_lt st
      obtain ⟨hb, hm⟩ := count_bounds inv i
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supSendIncMain _ _ hmain d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supSendIncBuf _ _ hmain hbuf d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supSendHandoffDone _ _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supWaitAckXferAck d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | spin hspin =>
      left
      exact sameView_of_spin st hspin

/-- Indexed-event rank transition on a quiet, grant-free suffix. -/
theorem quiet_event_rank_or_sameView {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    {k : Nat}
    (quiet : QuietSuffix r k)
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant)
    {l : Nat} (hl : l ≥ k)
    {i : Fin n} {op : Op (ports (signature n)) i} {t : Config U}
    (he : r.events.get? l = some (⟨i, op⟩, t)) :
    SameView (r.stateAt l) t ∨ stateRank t < stateRank (r.stateAt l) := by
  have st : (closed (machine n) U).step (r.stateAt l) ⟨i, op⟩ t := run.2 l ⟨i, op⟩ t he
  refine quiet_step_rank_or_sameView (path_inv run l) (quiet.zeroCount l hl)
    (quiet.noRestorer l hl) ?_ ?_ st
  · intro hop
    subst hop
    exact quiet.noEnter l hl i t he
  · intro hop
    subst hop
    exact noGrant l hl ⟨i, t, he⟩

/-- One-step `stateAt` rank transition on a quiet, grant-free suffix, including
terminal stuttering (`none` slots). -/
theorem quiet_stateAt_rank_or_sameView {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    {k : Nat}
    (quiet : QuietSuffix r k)
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant)
    {l : Nat} (hl : l ≥ k) :
    SameView (r.stateAt l) (r.stateAt (l + 1)) ∨
      stateRank (r.stateAt (l + 1)) < stateRank (r.stateAt l) := by
  cases he : r.events.get? l with
  | none =>
    rw [stateAt_succ_of_none he]
    exact Or.inl (SameView.refl _)
  | some e =>
    rcases e with ⟨⟨i, op⟩, t⟩
    rw [stateAt_succ_of_some he]
    exact quiet_event_rank_or_sameView run quiet noGrant hl he

/-- `stateRank` is non-increasing along a quiet, grant-free suffix. -/
theorem quiet_rank_antitone {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    {k : Nat}
    (quiet : QuietSuffix r k)
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant)
    {l₁ l₂ : Nat} (hk : k ≤ l₁) (hle : l₁ ≤ l₂) :
    stateRank (r.stateAt l₂) ≤ stateRank (r.stateAt l₁) := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    rcases quiet_stateAt_rank_or_sameView run quiet noGrant (Nat.le_trans hk hm) with hsame | hlt
    · rw [← hsame.stateRank_eq]
      exact ih
    · exact Nat.le_trans (Nat.le_of_lt hlt) ih

/-! ### Part 2: Eventual Constant Process/Cell View -/

private theorem exists_min_on_tail (f : Nat → Nat) :
    ∀ v k, f k ≤ v → ∃ k' ≥ k, ∀ l ≥ k', f k' ≤ f l
  | 0, k, h => ⟨k, Nat.le_refl k, fun _ _ => Nat.le_trans h (Nat.zero_le _)⟩
  | v + 1, k, h => by
    by_cases hdrop : ∃ m ≥ k, f m ≤ v
    · rcases hdrop with ⟨m, hkm, hmv⟩
      rcases exists_min_on_tail f v m hmv with ⟨k', hmk', hmin⟩
      exact ⟨k', Nat.le_trans hkm hmk', hmin⟩
    · refine ⟨k, Nat.le_refl k, fun l hkl => ?_⟩
      by_cases hlv : f l ≤ v
      · exact (hdrop ⟨l, hkl, hlv⟩).elim
      · omega

/-- On any quiet, grant-free suffix, the process-local states and shared cell
eventually remain constant forever. -/
theorem quiet_eventual_constant_view {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    {k : Nat}
    (quiet : QuietSuffix r k)
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∃ k' ≥ k, ∀ l ≥ k', SameView (r.stateAt k') (r.stateAt l) := by
  obtain ⟨k', hkk', hmin⟩ :=
    exists_min_on_tail (fun l => stateRank (r.stateAt l)) (stateRank (r.stateAt k)) k (Nat.le_refl _)
  refine ⟨k', hkk', ?_⟩
  apply on_suffix (P := fun s => SameView (r.stateAt k') s) (SameView.refl _)
  rintro m hm ⟨i, op⟩ t he ih
  rcases quiet_event_rank_or_sameView run quiet noGrant (Nat.le_trans hkk' hm) he with hsame | hlt
  · exact ih.trans hsame
  · have heq : stateRank (r.stateAt k') = stateRank (r.stateAt m) := ih.stateRank_eq
    have hle : stateRank (r.stateAt k') ≤ stateRank (r.stateAt (m + 1)) :=
      hmin (m + 1) (Nat.le.step hm)
    rw [stateAt_succ_of_some he] at hle
    omega

/-! ### Part 3: Fairness Contradiction on Active Quiet Grant-Free Suffixes -/

/-- A process-fair execution cannot stay on a quiet, grant-free suffix with no
critical holder while keeping at least one user active at every index. -/
theorem no_active_quiet_grant_free_suffix {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    (pfair : ProcessFair r)
    {k : Nat}
    (quiet : QuietSuffix r k)
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant)
    (clear : ∀ l ≥ k, ∀ i, At r l i ≠ .critical)
    (active : ∀ l ≥ k, ∃ i, Active (At r l i)) :
    False := by
  obtain ⟨k', hkk', hconst⟩ := quiet_eventual_constant_view run quiet noGrant
  obtain ⟨i, hadv⟩ := advance_of_quiet (path_inv run k') (quiet.zeroCount k' hkk')
    (quiet.noRestorer k' hkk') (clear k' hkk') (active k' hkk')
  have hen : ∀ l ≥ k', Enabled (machine n) U (r.stateAt l) i := fun l hl =>
    ((hconst l hl).canAdvance hadv).enabled
  obtain ⟨l, hlk', op, t, hown, he⟩ := pfair i k' hen
  have hchg := CanAdvance.changes (path_inv run l) ((hconst l hlk').canAdvance hadv)
    (run.2 l ⟨i, op⟩ t he) hown
  have hstep : SameView (r.stateAt l) (r.stateAt (l + 1)) :=
    (hconst l hlk').symm.trans (hconst (l + 1) (Nat.le.step hlk'))
  have hsame : SameView (r.stateAt l) t := by
    rwa [stateAt_succ_of_some he] at hstep
  rcases hchg with hproc | hcell
  · exact hproc (hsame.1 i).symm
  · exact hcell hsame.2.symm

end DistributedAlgorithms.MutualExclusion.BufferMainME

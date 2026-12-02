import DistributedAlgorithms.MutualExclusion.ExecutiveME.ExecutiveInvariant
import DistributedAlgorithms.MutualExclusion.ExecutiveME.Closed

/-!
# Quiescence and Local-Snapshot Stabilization for `ExecutiveME`

This module proves the first liveness stage toward Theorem 10.43 for `ExecutiveME`:
on any closed execution suffix with no port events (and `2 ≤ n`), the local machine
snapshot stabilizes completely, without invoking fairness.

Structure of the proof:
1. **Bounded monotone local PC rank (`procRank`)**: every concrete `rmwStep` preserves
   or strictly increases `procRank` under `ExecMassInv` and `2 ≤ n`. Summing across
   `Fin n` yields a common tail `k₀` on which every process's `procRank` is constant.
2. **Exact classification on the constant-rank tail (`EqualRankMutation`)**: every
   mutating RMW on the constant-rank tail belongs to one of five concrete categories:
   positive-count absorption, `STOP` (`.msg .sleep`) posting, old-ACK consumption,
   terminal request posting, or the three-step transfer loop. Direct corollaries
   establish `STOP` persistence, absence of fresh positive counts, and invariance of
   active exit membership.
3. **Secondary cell-phase score (`cellPhaseScore`)**: monotonically non-decreasing
   and bounded by `10` on the constant-rank tail, strictly increasing on every
   non-transfer `EqualRankMutation`, yielding a further tail `k₁` where only the
   transfer loop (`XferMutation`) can mutate state.
4. **Transfer potential (`xferPotential`) and full local-snapshot stabilization**:
   strictly decreases by `1` on every `XferMutation`, yielding a final tail `k₂`
   after which `snapshot (r.stateAt l) = snapshot (r.stateAt k₂)` for all `l ≥ k₂`.

Note: Full lockout freedom (Theorem 10.43) remains downstream; it will combine this
stabilization theorem with `ProcessFair` and cyclic region accounting to rule out
non-progressing quiescent snapshots when grants cease.
-/

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

/-! ### Finite Sums over `Fin n` and Discrete Stabilization Helpers -/

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

theorem sumFin_le_sumFin : {n : Nat} → {f g : Fin n → Nat} →
    (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, _, _, h =>
      Nat.add_le_add (h ⟨0, Nat.zero_lt_succ _⟩)
        (sumFin_le_sumFin (fun i => h i.succ))

theorem sumFin_le_const : {n : Nat} → {f : Fin n → Nat} → {B : Nat} →
    (∀ i, f i ≤ B) → sumFin f ≤ n * B
  | 0, _, _, _ => by simp [sumFin]
  | m + 1, f, B, h => by
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ ≤ B := h ⟨0, Nat.zero_lt_succ m⟩
      have htail : sumFin (fun i => f i.succ) ≤ m * B :=
        sumFin_le_const (fun i => h i.succ)
      have hmul : (m + 1) * B = B + m * B := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simp only [sumFin]
      omega

theorem eq_of_le_of_sumFin_eq : {n : Nat} → {f g : Fin n → Nat} →
    (∀ i, f i ≤ g i) → sumFin f = sumFin g → ∀ i, f i = g i
  | 0, _, _, _, _, i => Fin.elim0 i
  | m + 1, f, g, hle, heq, i => by
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ ≤ g ⟨0, Nat.zero_lt_succ m⟩ :=
        hle ⟨0, Nat.zero_lt_succ m⟩
      have htail : sumFin (fun j => f j.succ) ≤ sumFin (fun j => g j.succ) :=
        sumFin_le_sumFin (fun j => hle j.succ)
      simp only [sumFin] at heq
      have h0eq : f ⟨0, Nat.zero_lt_succ m⟩ = g ⟨0, Nat.zero_lt_succ m⟩ := by omega
      have htaileq : sumFin (fun j => f j.succ) = sumFin (fun j => g j.succ) := by omega
      cases i with
      | mk val hlt =>
        cases val with
        | zero => exact h0eq
        | succ k =>
            exact eq_of_le_of_sumFin_eq (fun j => hle j.succ) htaileq
              ⟨k, Nat.lt_of_succ_lt_succ hlt⟩

theorem sumFin_add_eq_of_single_dec : {n : Nat} → {f g : Fin n → Nat} →
    {i : Fin n} → {d : Nat} →
    (∀ j, j ≠ i → g j = f j) → g i + d = f i → sumFin g + d = sumFin f
  | 0, _, _, i, _, _, _ => Fin.elim0 i
  | m + 1, f, g, ⟨val, hlt⟩, d, hframe, hdec => by
      cases val with
      | zero =>
          have htail : (fun j : Fin m => g j.succ) = (fun j : Fin m => f j.succ) := by
            funext j
            apply hframe j.succ
            intro heq
            have hval : j.val + 1 = 0 := congrArg Fin.val heq
            omega
          simp only [sumFin, htail]
          omega
      | succ k =>
          have h0 : g ⟨0, Nat.zero_lt_succ m⟩ = f ⟨0, Nat.zero_lt_succ m⟩ := by
            apply hframe ⟨0, Nat.zero_lt_succ m⟩
            intro heq
            have hval : 0 = k + 1 := congrArg Fin.val heq
            omega
          have htail : sumFin (fun j : Fin m => g j.succ) + d =
              sumFin (fun j : Fin m => f j.succ) := by
            apply sumFin_add_eq_of_single_dec (i := ⟨k, Nat.lt_of_succ_lt_succ hlt⟩)
            · intro j hj
              apply hframe j.succ
              intro heq
              apply hj
              apply Fin.ext
              have hval : j.val + 1 = k + 1 := congrArg Fin.val heq
              exact Nat.succ.inj hval
            · exact hdec
          simp only [sumFin, h0]
          omega

private theorem quiet_mono_le_of_step {f : Nat → Nat} {k a b : Nat}
    (hmono : ∀ l ≥ k, f l ≤ f (l + 1)) (hka : k ≤ a) (hab : a ≤ b) :
    f a ≤ f b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih => exact Nat.le_trans ih (hmono m (Nat.le_trans hka hm))

private theorem quiet_anti_le_of_step {f : Nat → Nat} {k a b : Nat}
    (hanti : ∀ l ≥ k, f (l + 1) ≤ f l) (hka : k ≤ a) (hab : a ≤ b) :
    f b ≤ f a := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih => exact Nat.le_trans (hanti m (Nat.le_trans hka hm)) ih

private theorem quiet_exists_stabilization_of_mono_bounded {f : Nat → Nat} {k B : Nat}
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
      have hle : f k' ≤ f l := quiet_mono_le_of_step hmono hk' hl
      have hB1 : f l ≤ B := hbound l (Nat.le_trans hk' hl)
      have hB2 : f k' ≤ B := hbound k' hk'
      omega
  | succ d ih =>
      intro k' hk' hd
      by_cases hst : ∀ l ≥ k', f l = f k'
      · exact ⟨k', Nat.le_refl k', hst⟩
      · have hnot : ∃ m, ¬ (m ≥ k' → f m = f k') := Classical.not_forall.mp hst
        rcases hnot with ⟨m, hm⟩
        have hmk' : k' ≤ m :=
          Classical.byContradiction fun h => hm (fun h' => absurd h' h)
        have hne : f m ≠ f k' := fun h => hm (fun _ => h)
        have hle : f k' ≤ f m := quiet_mono_le_of_step hmono hk' hmk'
        have hlt : f k' < f m := Nat.lt_of_le_of_ne hle (Ne.symm hne)
        have hBm : f m ≤ B := hbound m (Nat.le_trans hk' hmk')
        obtain ⟨k₀, hk₀m, hconst⟩ := ih m (Nat.le_trans hk' hmk') (by omega)
        exact ⟨k₀, Nat.le_trans hmk' hk₀m, hconst⟩

private theorem quiet_exists_stabilization_of_anti {f : Nat → Nat} {k : Nat}
    (hanti : ∀ l ≥ k, f (l + 1) ≤ f l) :
    ∃ k₀ ≥ k, ∀ l ≥ k₀, f l = f k₀ := by
  have hmono : ∀ l ≥ k, f k - f l ≤ f k - f (l + 1) := by
    intro l hl
    have hstep := hanti l hl
    omega
  have hbound : ∀ l ≥ k, f k - f l ≤ f k := fun _ _ => Nat.sub_le _ _
  obtain ⟨k₀, hk₀, hconst⟩ :=
    quiet_exists_stabilization_of_mono_bounded hmono hbound
  refine ⟨k₀, hk₀, fun l hl => ?_⟩
  have h1 : f l ≤ f k := quiet_anti_le_of_step hanti (Nat.le_refl k) (Nat.le_trans hk₀ hl)
  have h2 : f k₀ ≤ f k := quiet_anti_le_of_step hanti (Nat.le_refl k) hk₀
  have hsub := hconst l hl
  omega

/-! ### Bounded Monotone Local PC Rank -/

/-- Bounded monotone local control rank on a no-port execution suffix.
Trying modes strictly advance along:
`enter (sleepers = 0)` → `execWork` → `execWaitStop` → `execOwnFree` →
`enter (sleepers > 0)` → `restore _` → `buf` → `asleep` → `main` →
`recvState` → `emitCrit`.
Active exit modes share rank `13`, with `emitRem` strictly above at `14`;
inactive modes `rem` (`0`) and `inCrit` (`12`) are fixed on a no-port suffix. -/
def procRank (p : ProcState) : Nat :=
  match p.pc with
  | .rem => 0
  | .enter => if p.sleepers = 0 then 1 else 5
  | .execWork => 2
  | .execWaitStop => 3
  | .execOwnFree => 4
  | .restore _ => 6
  | .buf => 7
  | .asleep => 8
  | .main => 9
  | .recvState => 10
  | .emitCrit => 11
  | .inCrit => 12
  | .supCheck | .supDrain | .supWaitAckWake | .supWaitAckMain
  | .supWaitAckCrit | .supSend | .supWaitAckXfer => 13
  | .emitRem => 14

theorem procRank_le_max (p : ProcState) : procRank p ≤ 14 := by
  unfold procRank
  cases p.pc <;> dsimp only <;> try omega
  split <;> omega

/-- Aggregate local PC rank across all `n` processes. -/
def totalProcRank {n : Nat} (s : LocalConfig n) : Nat :=
  sumFin (fun i => procRank (s.proc i))

theorem totalProcRank_le_bound {n : Nat} (s : LocalConfig n) :
    totalProcRank s ≤ n * 14 :=
  sumFin_le_const (fun i => procRank_le_max (s.proc i))

/-- A process is in an active exit-supervisor mode (excluding `emitRem`). -/
def isActiveExit (p : ProcState) : Prop :=
  p.pc = .supCheck ∨ p.pc = .supDrain ∨ p.pc = .supWaitAckWake ∨
  p.pc = .supWaitAckMain ∨ p.pc = .supWaitAckCrit ∨ p.pc = .supSend ∨
  p.pc = .supWaitAckXfer

theorem isActiveExit_iff_procRank_eq_thirteen (p : ProcState) :
    isActiveExit p ↔ procRank p = 13 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc <;> simp [isActiveExit, procRank]
  split <;> omega

private theorem sleepers_pos_of_exec_debt_zero {n : Nat} (hn : 2 ≤ n)
    {st : ProcState}
    (hmass : isActiveExec st → half n ≤ execLocalMass st)
    (hact : st.pc = .execWork ∨ st.pc = .execWaitStop)
    (hdebt : st.debt = 0) :
    0 < st.sleepers := by
  have hhalf : 0 < half n := half_pos_of_two_le hn
  rcases hact with hpc | hpc
  · have hge := hmass (Or.inl hpc)
    simp [execLocalMass, hpc, hdebt] at hge
    omega
  · have hge := hmass (Or.inr (Or.inl hpc))
    simp [execLocalMass, hpc, hdebt] at hge
    omega

/-- Every concrete `rmwStep` preserves or strictly increases `procRank` under
`ExecMassInv` and `2 ≤ n`. -/
theorem procRank_rmwStep_le {n : Nat} (hn : 2 ≤ n)
    {st : ProcState} {cell : CellVal n}
    (hmass : isActiveExec st → half n ≤ execLocalMass st) :
    procRank st ≤ procRank (rmwStep st cell).1 := by
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | rem | emitCrit | inCrit | emitRem =>
      cases cell <;> simp [rmwStep]
  | enter =>
      cases cell with
      | idle =>
          simp only [rmwStep, procRank]
          split <;> omega
      | count c =>
          simp only [rmwStep]
          by_cases h1 : c.val + 1 < half n + 1
          · simp only [h1, ↓reduceDIte, procRank]
            split <;> omega
          · by_cases h2 : sleepers = 0 ∧ 0 < half n
            · simp [h1, h2, h2.1, procRank]
            · simp [h1, h2]
      | msg m =>
          simp only [rmwStep]
          by_cases hm : m = .sleep
          · by_cases hs : sleepers = 0
            · simp [hm, hs, procRank]
            · simp [hm, hs]
          · simp only [hm, ↓reduceIte, procRank]
            split <;> omega
  | execWork =>
      cases cell with
      | idle =>
          cases held with
          | none =>
              simp only [rmwStep]
              split <;> simp [procRank]
          | some _ => simp [rmwStep]
      | count c =>
          by_cases hpos : debt + c.val > 0
          · simp [rmwStep, hpos, procRank]
          · have hdebt : debt = 0 := by omega
            have hsl : 0 < sleepers :=
              sleepers_pos_of_exec_debt_zero hn hmass (Or.inl rfl) hdebt
            have hslne : sleepers ≠ 0 := by omega
            cases held <;> simp [rmwStep, hpos, procRank, hslne]
      | msg m =>
          by_cases hm : m = .sleep
          · simp [rmwStep, hm]
          · cases held with
            | none =>
                by_cases hd : debt > 0
                · simp [rmwStep, hm, hd, procRank]
                · have hdebt : debt = 0 := by omega
                  have hsl : 0 < sleepers :=
                    sleepers_pos_of_exec_debt_zero hn hmass (Or.inl rfl) hdebt
                  have hslne : sleepers ≠ 0 := by omega
                  simp [rmwStep, hm, hd, procRank, hslne]
            | some _ => simp [rmwStep, hm]
  | execWaitStop =>
      cases cell with
      | idle =>
          cases held with
          | none =>
              simp only [rmwStep]
              split <;> simp [procRank]
          | some _ => simp [rmwStep]
      | count c =>
          by_cases hpos : debt + c.val > 0
          · simp [rmwStep, hpos, procRank]
          · have hdebt : debt = 0 := by omega
            have hsl : 0 < sleepers :=
              sleepers_pos_of_exec_debt_zero hn hmass (Or.inr rfl) hdebt
            have hslne : sleepers ≠ 0 := by omega
            cases held <;> simp [rmwStep, hpos, procRank, hslne]
      | msg m =>
          by_cases hm : m = .sleep
          · simp [rmwStep, hm]
          · cases held with
            | none =>
                by_cases hd : debt > 0
                · simp [rmwStep, hm, hd, procRank]
                · have hdebt : debt = 0 := by omega
                  have hsl : 0 < sleepers :=
                    sleepers_pos_of_exec_debt_zero hn hmass (Or.inr rfl) hdebt
                  have hslne : sleepers ≠ 0 := by omega
                  simp [rmwStep, hm, hd, procRank, hslne]
            | some _ => simp [rmwStep, hm]
  | execOwnFree =>
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          cases held with
          | none =>
              simp only [rmwStep]
              split <;> simp [procRank]
          | some _ => simp [rmwStep]
      | msg _ => simp [rmwStep]
  | asleep =>
      cases cell with
      | idle | count _ => simp [rmwStep]
      | msg m => cases m <;> simp [rmwStep, procRank]
  | restore r =>
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          simp only [rmwStep]
          split <;> simp [procRank]
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            simp only [rmwStep]
            split <;> simp [procRank]
          · cases m <;> simp_all [rmwStep]
  | buf =>
      cases cell with
      | idle | count _ => simp [rmwStep]
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            simp only [rmwStep]
            split <;> simp [procRank]
          · by_cases h2 : m = .enterMain
            · subst h2; simp [rmwStep, procRank]
            · cases m <;> simp_all [rmwStep]
  | main =>
      cases cell with
      | idle | count _ => simp [rmwStep]
      | msg m => cases m <;> simp [rmwStep, procRank]
  | recvState =>
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          simp only [rmwStep]
          split <;> simp [procRank]
      | msg m => cases m <;> simp [rmwStep, procRank]
  | supCheck =>
      cases cell with
      | idle | msg _ => simp [rmwStep]
      | count c =>
          simp only [rmwStep]
          repeat (split <;> try (simp [procRank]; done))
  | supDrain =>
      cases cell with
      | idle | msg _ => simp [rmwStep]
      | count c =>
          simp only [rmwStep]
          repeat (split <;> try (simp [procRank]; done))
  | supWaitAckWake | supWaitAckMain | supWaitAckCrit | supWaitAckXfer =>
      cases cell with
      | idle => simp [rmwStep]
      | count c =>
          simp only [rmwStep]
          split <;> simp [procRank]
      | msg m => cases m <;> simp [rmwStep, procRank]
  | supSend =>
      cases cell with
      | idle | msg _ => simp [rmwStep]
      | count c =>
          simp only [rmwStep]
          repeat (split <;> try (simp [procRank]; done))

/-! ### Exact Classification of Equal-Rank Mutating RMWs -/

/-- Exact classification of every concrete `rmwStep` that mutates `(st, cell)`
while leaving `procRank` unchanged. -/
inductive EqualRankMutation {n : Nat} (st : ProcState) (cell : CellVal n) : Prop where
  | absorbCount (c : Fin (half n + 1)) (hcell : cell = .count c) (hpos : c.val > 0)
      (hpc : st.pc = .recvState ∨ st.pc = .supCheck ∨ st.pc = .supDrain ∨
        st.pc = .supWaitAckWake ∨ st.pc = .supWaitAckMain ∨
        st.pc = .supWaitAckCrit ∨ st.pc = .supSend ∨ st.pc = .supWaitAckXfer)
  | postStopCount (c : Fin (half n + 1)) (hcell : cell = .count c)
      (hpos : st.debt + c.val > 0)
      (hpc : st.pc = .execWaitStop ∨ (st.pc = .execOwnFree ∧ st.held = none))
  | postStopMsg (m : Msg) (hcell : cell = .msg m) (hne : m ≠ .sleep)
      (hpc : st.pc = .execWaitStop) (hheld : st.held = none) (hdebt : st.debt > 0)
  | consumeOldAckWake (hpc : st.pc = .supWaitAckWake) (hcell : cell = .msg .ackWake)
  | consumeOldAckMain (hpc : st.pc = .supWaitAckMain) (hcell : cell = .msg .ackMain)
  | consumeOldAckCrit (hpc : st.pc = .supWaitAckCrit) (hcell : cell = .msg .ackCrit)
  | postTermReqCheck (c : Fin (half n + 1)) (hcell : cell = .count c) (hc : c.val = 0)
      (hpc : st.pc = .supCheck) (hwork : st.sleepers > 0 ∨ st.main > 0 ∨ st.buf > 0)
  | postTermReqDrain (c : Fin (half n + 1)) (hcell : cell = .count c) (hc : c.val = 0)
      (hpc : st.pc = .supDrain)
  | xferPublishMain (c : Fin (half n + 1)) (hcell : cell = .count c) (hc : c.val = 0)
      (hpc : st.pc = .supSend) (hmain : st.main > 0)
  | xferPublishBuf (c : Fin (half n + 1)) (hcell : cell = .count c) (hc : c.val = 0)
      (hpc : st.pc = .supSend) (hmain : st.main = 0) (hbuf : st.buf > 0)
  | xferRecvMain (hpc : st.pc = .recvState) (hcell : cell = .msg .incMain)
  | xferRecvBuf (hpc : st.pc = .recvState) (hcell : cell = .msg .incBuf)
  | xferAck (hpc : st.pc = .supWaitAckXfer) (hcell : cell = .msg .ackXfer)

/-- Any mutating `rmwStep` that keeps `procRank` constant satisfies `EqualRankMutation`. -/
theorem equalRankMutation_of_rmwStep {n : Nat} (hn : 2 ≤ n)
    {st : ProcState} {cell : CellVal n}
    (hmass : isActiveExec st → half n ≤ execLocalMass st)
    (heq : procRank (rmwStep st cell).1 = procRank st)
    (hmut : rmwStep st cell ≠ (st, cell)) :
    EqualRankMutation st cell := by
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | rem | emitCrit | inCrit | emitRem =>
      cases cell <;> simp [rmwStep] at hmut
  | enter =>
      cases cell with
      | idle =>
          simp only [rmwStep, procRank] at heq
          split at heq <;> omega
      | count c =>
          by_cases h1 : c.val + 1 < half n + 1
          · simp only [rmwStep, h1, ↓reduceDIte, procRank] at heq
            split at heq <;> omega
          · by_cases h2 : sleepers = 0 ∧ 0 < half n
            · simp [rmwStep, h1, h2, h2.1, procRank] at heq
            · simp [rmwStep, h1, h2] at hmut
      | msg m =>
          by_cases hm : m = .sleep
          · by_cases hs : sleepers = 0
            · simp [rmwStep, hm, hs, procRank] at heq
            · simp [rmwStep, hm, hs] at hmut
          · simp only [rmwStep, hm, ↓reduceIte, procRank] at heq
            split at heq <;> omega
  | execWork =>
      cases cell with
      | idle =>
          cases held with
          | none =>
              by_cases hd : debt > 0 <;> simp [rmwStep, hd, procRank] at heq
          | some _ => simp [rmwStep] at hmut
      | count c =>
          by_cases hpos : debt + c.val > 0
          · simp [rmwStep, hpos, procRank] at heq
          · have hdebt : debt = 0 := by omega
            have hsl : 0 < sleepers :=
              sleepers_pos_of_exec_debt_zero hn hmass (Or.inl rfl) hdebt
            have hslne : sleepers ≠ 0 := by omega
            cases held <;> simp [rmwStep, hpos, procRank, hslne] at heq
      | msg m =>
          by_cases hm : m = .sleep
          · simp [rmwStep, hm] at hmut
          · cases held with
            | none =>
                by_cases hd : debt > 0
                · simp [rmwStep, hm, hd, procRank] at heq
                · have hdebt : debt = 0 := by omega
                  have hsl : 0 < sleepers :=
                    sleepers_pos_of_exec_debt_zero hn hmass (Or.inl rfl) hdebt
                  have hslne : sleepers ≠ 0 := by omega
                  simp [rmwStep, hm, hd, procRank, hslne] at heq
            | some _ => simp [rmwStep, hm] at hmut
  | execWaitStop =>
      cases cell with
      | idle =>
          cases held with
          | none =>
              by_cases hd : debt > 0 <;> simp [rmwStep, hd, procRank] at heq
          | some _ => simp [rmwStep] at hmut
      | count c =>
          by_cases hpos : debt + c.val > 0
          · exact .postStopCount c rfl hpos (Or.inl rfl)
          · have hdebt : debt = 0 := by omega
            have hsl : 0 < sleepers :=
              sleepers_pos_of_exec_debt_zero hn hmass (Or.inr rfl) hdebt
            have hslne : sleepers ≠ 0 := by omega
            cases held <;> simp [rmwStep, hpos, procRank, hslne] at heq
      | msg m =>
          by_cases hm : m = .sleep
          · simp [rmwStep, hm] at hmut
          · cases held with
            | none =>
                by_cases hd : debt > 0
                · exact .postStopMsg m rfl hm rfl rfl hd
                · have hdebt : debt = 0 := by omega
                  have hsl : 0 < sleepers :=
                    sleepers_pos_of_exec_debt_zero hn hmass (Or.inr rfl) hdebt
                  have hslne : sleepers ≠ 0 := by omega
                  simp [rmwStep, hm, hd, procRank, hslne] at heq
            | some _ => simp [rmwStep, hm] at hmut
  | execOwnFree =>
      cases cell with
      | idle => simp [rmwStep] at hmut
      | count c =>
          cases held with
          | none =>
              by_cases hpos : debt + c.val > 0
              · exact .postStopCount c rfl hpos (Or.inr ⟨rfl, rfl⟩)
              · simp [rmwStep, hpos, procRank] at heq
          | some _ => simp [rmwStep] at hmut
      | msg _ => simp [rmwStep] at hmut
  | asleep =>
      cases cell with
      | idle | count _ => simp [rmwStep] at hmut
      | msg m => cases m <;> simp [rmwStep, procRank] at heq hmut
  | restore r =>
      cases cell with
      | idle => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val = 0
          · simp [rmwStep, hc, procRank] at heq
          · simp [rmwStep, hc] at hmut
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            by_cases hs : sleepers = 0
            · simp [rmwStep, hs, procRank] at heq
            · simp [rmwStep, hs] at hmut
          · cases m <;> simp_all [rmwStep]
  | buf =>
      cases cell with
      | idle | count _ => simp [rmwStep] at hmut
      | msg m =>
          by_cases hm : m = .sleep
          · subst hm
            by_cases hs : sleepers = 0
            · simp [rmwStep, hs, procRank] at heq
            · simp [rmwStep, hs] at hmut
          · by_cases h2 : m = .enterMain
            · subst h2; simp [rmwStep, procRank] at heq
            · cases m <;> simp_all [rmwStep]
  | main =>
      cases cell with
      | idle | count _ => simp [rmwStep] at hmut
      | msg m => cases m <;> simp [rmwStep, procRank] at heq hmut
  | recvState =>
      cases cell with
      | idle => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc (Or.inl rfl)
          · simp [rmwStep, hc] at hmut
      | msg m =>
          by_cases h1 : m = .incMain
          · subst h1; exact .xferRecvMain rfl rfl
          · by_cases h2 : m = .incBuf
            · subst h2; exact .xferRecvBuf rfl rfl
            · by_cases h3 : m = .handoffDone
              · subst h3; simp [rmwStep, procRank] at heq
              · cases m <;> simp_all [rmwStep]
  | supCheck =>
      cases cell with
      | idle | msg _ => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc (Or.inr (Or.inl rfl))
          · have hc0 : c.val = 0 := by omega
            by_cases hs : sleepers > 0
            · exact .postTermReqCheck c rfl hc0 rfl (Or.inl hs)
            · by_cases hm : main > 0
              · exact .postTermReqCheck c rfl hc0 rfl (Or.inr (Or.inl hm))
              · by_cases hb : buf > 0
                · exact .postTermReqCheck c rfl hc0 rfl (Or.inr (Or.inr hb))
                · simp [rmwStep, hc, hs, hm, hb, procRank] at heq
  | supDrain =>
      cases cell with
      | idle | msg _ => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc (Or.inr (Or.inr (Or.inl rfl)))
          · have hc0 : c.val = 0 := by omega
            exact .postTermReqDrain c rfl hc0 rfl
  | supWaitAckWake =>
      cases cell with
      | idle => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · simp [rmwStep, hc] at hmut
      | msg m =>
          by_cases hm : m = .ackWake
          · subst hm; exact .consumeOldAckWake rfl rfl
          · cases m <;> simp_all [rmwStep]
  | supWaitAckMain =>
      cases cell with
      | idle => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · simp [rmwStep, hc] at hmut
      | msg m =>
          by_cases hm : m = .ackMain
          · subst hm; exact .consumeOldAckMain rfl rfl
          · cases m <;> simp_all [rmwStep]
  | supWaitAckCrit =>
      cases cell with
      | idle => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · simp [rmwStep, hc] at hmut
      | msg m =>
          by_cases hm : m = .ackCrit
          · subst hm; exact .consumeOldAckCrit rfl rfl
          · cases m <;> simp_all [rmwStep]
  | supSend =>
      cases cell with
      | idle | msg _ => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          · have hc0 : c.val = 0 := by omega
            by_cases hm : main > 0
            · exact .xferPublishMain c rfl hc0 rfl hm
            · have hm0 : main = 0 := by omega
              by_cases hb : buf > 0
              · exact .xferPublishBuf c rfl hc0 rfl hm0 hb
              · simp [rmwStep, hc, hm, hb, procRank] at heq
  | supWaitAckXfer =>
      cases cell with
      | idle => simp [rmwStep] at hmut
      | count c =>
          by_cases hc : c.val > 0
          · exact .absorbCount c rfl hc
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
          · simp [rmwStep, hc] at hmut
      | msg m =>
          by_cases hm : m = .ackXfer
          · subst hm; exact .xferAck rfl rfl
          · cases m <;> simp_all [rmwStep]

/-- On an equal-rank step, a `STOP` (`.msg .sleep`) cell forces every RMW to poll. -/
theorem equalRank_sleep_nop {n : Nat} (hn : 2 ≤ n)
    {st : ProcState}
    (hmass : isActiveExec st → half n ≤ execLocalMass st)
    (heq : procRank (rmwStep (n := n) st (.msg .sleep)).1 = procRank st) :
    rmwStep (n := n) st (.msg .sleep) = (st, .msg .sleep) := by
  by_contra hmut
  have hcls := equalRankMutation_of_rmwStep hn hmass heq hmut
  cases hcls with
  | postStopMsg m hcell hne =>
      cases hcell
      exact hne rfl
  | absorbCount _ hcell | postStopCount _ hcell
  | consumeOldAckWake _ hcell | consumeOldAckMain _ hcell | consumeOldAckCrit _ hcell
  | postTermReqCheck _ hcell | postTermReqDrain _ hcell
  | xferPublishMain _ hcell | xferPublishBuf _ hcell
  | xferRecvMain _ hcell | xferRecvBuf _ hcell | xferAck _ hcell =>
      cases hcell

/-- No equal-rank mutating RMW ever produces a positive physical arrival count. -/
theorem equalRank_no_fresh_posCount {n : Nat} (hn : 2 ≤ n)
    {st : ProcState} {cell : CellVal n}
    (hmass : isActiveExec st → half n ≤ execLocalMass st)
    (heq : procRank (rmwStep st cell).1 = procRank st)
    (hmut : rmwStep st cell ≠ (st, cell))
    {c : Fin (half n + 1)} (hcell' : (rmwStep st cell).2 = .count c) :
    c.val = 0 := by
  have hcls := equalRankMutation_of_rmwStep hn hmass heq hmut
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  cases hcls with
  | absorbCount c0 hcell hpos hpc =>
      subst hcell
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [rmwStep, hpos] at hcell'; subst hcell'; rfl)
  | postStopCount c0 hcell hpos hpc =>
      subst hcell
      rcases hpc with rfl | ⟨rfl, rfl⟩ <;> simp [rmwStep, hpos] at hcell'
  | postStopMsg m hcell hne hpc hheld hdebt =>
      subst hcell; subst hpc; subst hheld
      simp [rmwStep, hne, hdebt] at hcell'
  | consumeOldAckWake hpc hcell =>
      subst hpc; subst hcell
      simp [rmwStep] at hcell'; subst hcell'; rfl
  | consumeOldAckMain hpc hcell =>
      subst hpc; subst hcell
      simp [rmwStep] at hcell'; subst hcell'; rfl
  | consumeOldAckCrit hpc hcell =>
      subst hpc; subst hcell
      simp [rmwStep] at hcell'; subst hcell'; rfl
  | postTermReqCheck c0 hcell hc hpc hwork =>
      subst hcell; subst hpc
      have hnpos : ¬ c0.val > 0 := by omega
      change sleepers > 0 ∨ main > 0 ∨ buf > 0 at hwork
      by_cases hs : sleepers > 0
      · simp [rmwStep, hnpos, hs] at hcell'
      · by_cases hm : main > 0
        · simp [rmwStep, hnpos, hs, hm] at hcell'
        · by_cases hb : buf > 0
          · simp [rmwStep, hnpos, hs, hm, hb] at hcell'
          · omega
  | postTermReqDrain c0 hcell hc hpc =>
      subst hcell; subst hpc
      have hnpos : ¬ c0.val > 0 := by omega
      by_cases hb : buf > 0 <;> simp [rmwStep, hnpos, hb] at hcell'
  | xferPublishMain c0 hcell hc hpc hmain =>
      subst hcell; subst hpc
      have hnpos : ¬ c0.val > 0 := by omega
      simp [rmwStep, hnpos, hmain] at hcell'
  | xferPublishBuf c0 hcell hc hpc hmain hbuf =>
      subst hcell; subst hpc
      have hnpos : ¬ c0.val > 0 := by omega
      change main = 0 at hmain
      have hnm : ¬ main > 0 := by omega
      simp [rmwStep, hnpos, hnm, hbuf] at hcell'
  | xferRecvMain hpc hcell =>
      subst hpc; subst hcell
      simp [rmwStep] at hcell'
  | xferRecvBuf hpc hcell =>
      subst hpc; subst hcell
      simp [rmwStep] at hcell'
  | xferAck hpc hcell =>
      subst hpc; subst hcell
      simp [rmwStep] at hcell'; subst hcell'; rfl

/-! ### Secondary Cell-Phase Score and Transfer-Loop Isolation -/

/-- Phase score of a message tag on the constant-rank tail:
old ACKs (`2`) < transfer/idle/handoff (`4`) < terminal requests (`8`) < `STOP` (`10`). -/
def msgPhaseScore : Msg → Nat
  | .ackWake | .ackMain | .ackCrit => 2
  | .wake | .enterMain | .enterCrit => 8
  | .sleep => 10
  | _ => 4

theorem msgPhaseScore_le_ten (m : Msg) : msgPhaseScore m ≤ 10 := by
  cases m <;> simp [msgPhaseScore]

theorem msgPhaseScore_lt_ten_of_ne_sleep {m : Msg} (hne : m ≠ .sleep) :
    msgPhaseScore m < 10 := by
  cases m <;> simp [msgPhaseScore] at hne ⊢

/-- Phase score of the shared cell on the constant-rank tail:
positive physical count (`0`) < old ACKs (`2`) < zero count / transfer / idle (`4`)
< terminal requests (`8`) < `STOP` (`10`). -/
def cellPhaseScore {n : Nat} : CellVal n → Nat
  | .count c => if c.val > 0 then 0 else 4
  | .idle => 4
  | .msg m => msgPhaseScore m

theorem cellPhaseScore_le_ten {n : Nat} (cell : CellVal n) :
    cellPhaseScore cell ≤ 10 := by
  cases cell with
  | idle => simp [cellPhaseScore]
  | count c =>
      simp only [cellPhaseScore]
      split <;> omega
  | msg m => exact msgPhaseScore_le_ten m

/-- The five concrete transfer-loop RMW transitions that preserve both `procRank`
and `cellPhaseScore`. -/
inductive XferMutation {n : Nat} (st : ProcState) (cell : CellVal n) : Prop where
  | publishMain (c : Fin (half n + 1)) (hcell : cell = .count c) (hc : c.val = 0)
      (hpc : st.pc = .supSend) (hmain : st.main > 0)
  | publishBuf (c : Fin (half n + 1)) (hcell : cell = .count c) (hc : c.val = 0)
      (hpc : st.pc = .supSend) (hmain : st.main = 0) (hbuf : st.buf > 0)
  | recvMain (hpc : st.pc = .recvState) (hcell : cell = .msg .incMain)
  | recvBuf (hpc : st.pc = .recvState) (hcell : cell = .msg .incBuf)
  | ack (hpc : st.pc = .supWaitAckXfer) (hcell : cell = .msg .ackXfer)

/-- Every `EqualRankMutation` either strictly increases `cellPhaseScore` or preserves
`cellPhaseScore` and belongs to `XferMutation`. -/
theorem cellPhaseScore_of_equalRankMutation {n : Nat}
    {st : ProcState} {cell : CellVal n}
    (hcls : EqualRankMutation st cell) :
    cellPhaseScore cell < cellPhaseScore (rmwStep st cell).2 ∨
    (cellPhaseScore (rmwStep st cell).2 = cellPhaseScore cell ∧ XferMutation st cell) := by
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  cases hcls with
  | absorbCount c hcell hpos hpc =>
      subst hcell
      left
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [rmwStep, hpos, cellPhaseScore, finZero_val]
  | postStopCount c hcell hpos hpc =>
      subst hcell
      left
      rcases hpc with rfl | ⟨rfl, rfl⟩ <;>
        (simp only [rmwStep, hpos, ↓reduceIte, cellPhaseScore, msgPhaseScore]; split <;> omega)
  | postStopMsg m hcell hne hpc hheld hdebt =>
      subst hcell; subst hpc; subst hheld
      left
      have hlt := msgPhaseScore_lt_ten_of_ne_sleep hne
      simp [rmwStep, hne, hdebt, cellPhaseScore, msgPhaseScore]
      exact hlt
  | consumeOldAckWake hpc hcell =>
      subst hpc; subst hcell
      left
      simp [rmwStep, cellPhaseScore, msgPhaseScore, finZero_val]
  | consumeOldAckMain hpc hcell =>
      subst hpc; subst hcell
      left
      simp [rmwStep, cellPhaseScore, msgPhaseScore, finZero_val]
  | consumeOldAckCrit hpc hcell =>
      subst hpc; subst hcell
      left
      simp [rmwStep, cellPhaseScore, msgPhaseScore, finZero_val]
  | postTermReqCheck c hcell hc hpc hwork =>
      subst hcell; subst hpc
      left
      have hnpos : ¬ c.val > 0 := by omega
      change sleepers > 0 ∨ main > 0 ∨ buf > 0 at hwork
      by_cases hs : sleepers > 0
      · simp [rmwStep, hnpos, hs, cellPhaseScore, msgPhaseScore]
      · by_cases hm : main > 0
        · simp [rmwStep, hnpos, hs, hm, cellPhaseScore, msgPhaseScore]
        · by_cases hb : buf > 0
          · simp [rmwStep, hnpos, hs, hm, hb, cellPhaseScore, msgPhaseScore]
          · omega
  | postTermReqDrain c hcell hc hpc =>
      subst hcell; subst hpc
      left
      have hnpos : ¬ c.val > 0 := by omega
      by_cases hb : buf > 0 <;> simp [rmwStep, hnpos, hb, cellPhaseScore, msgPhaseScore]
  | xferPublishMain c hcell hc hpc hmain =>
      subst hcell; subst hpc
      right
      have hnpos : ¬ c.val > 0 := by omega
      exact ⟨by simp [rmwStep, hnpos, hmain, cellPhaseScore, msgPhaseScore],
             .publishMain c rfl hc rfl hmain⟩
  | xferPublishBuf c hcell hc hpc hmain hbuf =>
      subst hcell; subst hpc
      right
      have hnpos : ¬ c.val > 0 := by omega
      change main = 0 at hmain
      have hnm : ¬ main > 0 := by omega
      exact ⟨by simp [rmwStep, hnpos, hnm, hbuf, cellPhaseScore, msgPhaseScore],
             .publishBuf c rfl hc rfl hmain hbuf⟩
  | xferRecvMain hpc hcell =>
      subst hpc; subst hcell
      right
      exact ⟨by simp [rmwStep, cellPhaseScore, msgPhaseScore], .recvMain rfl rfl⟩
  | xferRecvBuf hpc hcell =>
      subst hpc; subst hcell
      right
      exact ⟨by simp [rmwStep, cellPhaseScore, msgPhaseScore], .recvBuf rfl rfl⟩
  | xferAck hpc hcell =>
      subst hpc; subst hcell
      right
      exact ⟨by simp [rmwStep, cellPhaseScore, msgPhaseScore, finZero_val], .ack rfl rfl⟩

theorem cellPhaseScore_le_of_equalRank {n : Nat} (hn : 2 ≤ n)
    {st : ProcState} {cell : CellVal n}
    (hmass : isActiveExec st → half n ≤ execLocalMass st)
    (heq : procRank (rmwStep st cell).1 = procRank st) :
    cellPhaseScore cell ≤ cellPhaseScore (rmwStep st cell).2 := by
  by_cases hmut : rmwStep st cell = (st, cell)
  · rw [hmut]
  · have hcls := equalRankMutation_of_rmwStep hn hmass heq hmut
    rcases cellPhaseScore_of_equalRankMutation hcls with hlt | ⟨hsame, _⟩
    · exact Nat.le_of_lt hlt
    · omega

theorem xferMutation_of_equalRank_equalPhase {n : Nat} (hn : 2 ≤ n)
    {st : ProcState} {cell : CellVal n}
    (hmass : isActiveExec st → half n ≤ execLocalMass st)
    (heq : procRank (rmwStep st cell).1 = procRank st)
    (hphase : cellPhaseScore (rmwStep st cell).2 = cellPhaseScore cell)
    (hmut : rmwStep st cell ≠ (st, cell)) :
    XferMutation st cell := by
  have hcls := equalRankMutation_of_rmwStep hn hmass heq hmut
  rcases cellPhaseScore_of_equalRankMutation hcls with hlt | ⟨_, hxfer⟩
  · omega
  · exact hxfer

/-! ### Local-Configuration Steps, Transfer Potential, and Stabilization -/

/-- Atomic RMW transition by process `i` between local configurations. -/
def RmwStep {n : Nat} (i : Fin n) (s t : LocalConfig n) : Prop :=
  (t.proc i, t.cell) = rmwStep (s.proc i) s.cell ∧
  ∀ j, j ≠ i → t.proc j = s.proc j

/-- Single transition on a no-port suffix: either stutter or an atomic RMW step. -/
def NoPortStep {n : Nat} (s t : LocalConfig n) : Prop :=
  t = s ∨ ∃ i : Fin n, RmwStep i s t

private theorem localConfig_eq {n : Nat} {s t : LocalConfig n}
    (hproc : ∀ j : Fin n, t.proc j = s.proc j) (hcell : t.cell = s.cell) :
    t = s := by
  cases s with
  | mk sp sc =>
    cases t with
    | mk tp tc =>
      simp only at hproc hcell
      have hp : tp = sp := funext hproc
      subst hp
      subst hcell
      rfl

theorem RmwStep.eq_of_rmwStep_eq {n : Nat} {i : Fin n} {s t : LocalConfig n}
    (hstep : RmwStep i s t)
    (hnop : rmwStep (s.proc i) s.cell = (s.proc i, s.cell)) :
    t = s := by
  have hout := hstep.1.trans hnop
  simp only [Prod.mk.injEq] at hout
  apply localConfig_eq _ hout.2
  intro j
  by_cases hji : j = i
  · subst hji; exact hout.1
  · exact hstep.2 j hji

theorem procRank_rmwStep_le_config {n : Nat} (hn : 2 ≤ n)
    {i : Fin n} {s t : LocalConfig n}
    (hmass : ExecMassInv s.proc)
    (hstep : RmwStep i s t) (j : Fin n) :
    procRank (s.proc j) ≤ procRank (t.proc j) := by
  by_cases hji : j = i
  · subst hji
    have hp : t.proc j = (rmwStep (s.proc j) s.cell).1 := congrArg Prod.fst hstep.1
    rw [hp]
    exact procRank_rmwStep_le hn (hmass j)
  · rw [hstep.2 j hji]

theorem procRank_noPortStep_le {n : Nat} (hn : 2 ≤ n)
    {s t : LocalConfig n}
    (hmass : ExecMassInv s.proc)
    (hstep : NoPortStep s t) (j : Fin n) :
    procRank (s.proc j) ≤ procRank (t.proc j) := by
  rcases hstep with rfl | ⟨i, hrmw⟩
  · exact Nat.le_refl _
  · exact procRank_rmwStep_le_config hn hmass hrmw j

theorem totalProcRank_noPortStep_le {n : Nat} (hn : 2 ≤ n)
    {s t : LocalConfig n}
    (hmass : ExecMassInv s.proc)
    (hstep : NoPortStep s t) :
    totalProcRank s ≤ totalProcRank t :=
  sumFin_le_sumFin (procRank_noPortStep_le hn hmass hstep)

/-- Remaining items (`buf + main`) owned by a process in transfer-sender modes. -/
def senderLoad (p : ProcState) : Nat :=
  match p.pc with
  | .supSend | .supWaitAckXfer => p.buf + p.main
  | _ => 0

/-- Remaining cell sub-steps in a three-stage `incMain`/`incBuf` → `ackXfer` → `count 0`
transfer round. -/
def xferCellRem {n : Nat} : CellVal n → Nat
  | .msg .incMain | .msg .incBuf => 2
  | .msg .ackXfer => 1
  | _ => 0

/-- Scalar potential strictly decreasing by `1` on every `XferMutation` step. -/
def xferPotential {n : Nat} (s : LocalConfig n) : Nat :=
  3 * sumFin (fun j => senderLoad (s.proc j)) + xferCellRem s.cell

theorem xferPotential_dec_of_xferMutation {n : Nat} {i : Fin n} {s t : LocalConfig n}
    (hstep : RmwStep i s t)
    (hxfer : XferMutation (s.proc i) s.cell) :
    xferPotential t + 1 = xferPotential s := by
  have outcome := hstep.1
  generalize hspi : s.proc i = st at outcome hxfer
  rcases st with ⟨pc, buf, main, debt, sleepers, held⟩
  cases hxfer with
  | publishMain c hcell hc hpc hmain =>
      subst hpc
      change main > 0 at hmain
      have hnpos : ¬ c.val > 0 := by omega
      have hout := outcome
      rw [hcell] at hout
      simp [rmwStep, hnpos, hmain] at hout
      rcases hout with ⟨htp, htc⟩
      have hdec : senderLoad (t.proc i) + 1 = senderLoad (s.proc i) := by
        rw [htp, hspi]
        simp [senderLoad]
        omega
      have hsum : sumFin (fun j => senderLoad (t.proc j)) + 1 =
          sumFin (fun j => senderLoad (s.proc j)) :=
        sumFin_add_eq_of_single_dec (i := i) (d := 1)
          (fun j hj => by rw [hstep.2 j hj]) hdec
      simp only [xferPotential, hcell, htc, xferCellRem]
      omega
  | publishBuf c hcell hc hpc hmain hbuf =>
      subst hpc
      change buf > 0 at hbuf
      have hnpos : ¬ c.val > 0 := by omega
      change main = 0 at hmain
      have hnm : ¬ main > 0 := by omega
      have hout := outcome
      rw [hcell] at hout
      simp [rmwStep, hnpos, hnm, hbuf] at hout
      rcases hout with ⟨htp, htc⟩
      have hdec : senderLoad (t.proc i) + 1 = senderLoad (s.proc i) := by
        rw [htp, hspi]
        simp [senderLoad]
        omega
      have hsum : sumFin (fun j => senderLoad (t.proc j)) + 1 =
          sumFin (fun j => senderLoad (s.proc j)) :=
        sumFin_add_eq_of_single_dec (i := i) (d := 1)
          (fun j hj => by rw [hstep.2 j hj]) hdec
      simp only [xferPotential, hcell, htc, xferCellRem]
      omega
  | recvMain hpc hcell =>
      subst hpc
      have hout := outcome
      rw [hcell] at hout
      simp [rmwStep] at hout
      rcases hout with ⟨htp, htc⟩
      have hsum : sumFin (fun j => senderLoad (t.proc j)) =
          sumFin (fun j => senderLoad (s.proc j)) := by
        apply congrArg sumFin
        funext j
        by_cases hji : j = i
        · subst hji; rw [htp, hspi]; simp [senderLoad]
        · rw [hstep.2 j hji]
      simp only [xferPotential, hcell, htc, xferCellRem, hsum]
  | recvBuf hpc hcell =>
      subst hpc
      have hout := outcome
      rw [hcell] at hout
      simp [rmwStep] at hout
      rcases hout with ⟨htp, htc⟩
      have hsum : sumFin (fun j => senderLoad (t.proc j)) =
          sumFin (fun j => senderLoad (s.proc j)) := by
        apply congrArg sumFin
        funext j
        by_cases hji : j = i
        · subst hji; rw [htp, hspi]; simp [senderLoad]
        · rw [hstep.2 j hji]
      simp only [xferPotential, hcell, htc, xferCellRem, hsum]
  | ack hpc hcell =>
      subst hpc
      have hout := outcome
      rw [hcell] at hout
      simp [rmwStep] at hout
      rcases hout with ⟨htp, htc⟩
      have hsum : sumFin (fun j => senderLoad (t.proc j)) =
          sumFin (fun j => senderLoad (s.proc j)) := by
        apply congrArg sumFin
        funext j
        by_cases hji : j = i
        · subst hji; rw [htp, hspi]; simp [senderLoad]
        · rw [hstep.2 j hji]
      simp only [xferPotential, hcell, htc, xferCellRem, hsum]

/-! ### Stage 1–3 Stabilization Theorems on Local-Snapshot Traces -/

/-- Stage 1: On any no-port local-snapshot suffix with `ExecMassInv` and `2 ≤ n`,
there is a common tail `k₀ ≥ k` after which every process's `procRank` is constant. -/
theorem exists_const_procRank_tail {n : Nat} (hn : 2 ≤ n)
    {S : Nat → LocalConfig n} {k : Nat}
    (hmass : ∀ l ≥ k, ExecMassInv (S l).proc)
    (hstep : ∀ l ≥ k, NoPortStep (S l) (S (l + 1))) :
    ∃ k₀ ≥ k, ∀ l ≥ k₀, ∀ i : Fin n,
      procRank ((S l).proc i) = procRank ((S k₀).proc i) := by
  have hmono : ∀ l ≥ k, totalProcRank (S l) ≤ totalProcRank (S (l + 1)) :=
    fun l hl => totalProcRank_noPortStep_le hn (hmass l hl) (hstep l hl)
  have hbound : ∀ l ≥ k, totalProcRank (S l) ≤ n * 14 :=
    fun l _ => totalProcRank_le_bound (S l)
  obtain ⟨k₀, hk₀, htot⟩ := quiet_exists_stabilization_of_mono_bounded hmono hbound
  refine ⟨k₀, hk₀, fun l hl i => ?_⟩
  have hle : ∀ j : Fin n, procRank ((S k₀).proc j) ≤ procRank ((S l).proc j) := by
    intro j
    exact quiet_mono_le_of_step
      (f := fun m => procRank ((S m).proc j))
      (fun m hm => procRank_noPortStep_le hn (hmass m hm) (hstep m hm) j)
      hk₀ hl
  exact (eq_of_le_of_sumFin_eq hle (htot l hl).symm i).symm

/-- Classification on the constant-rank tail: every mutating step is an atomic RMW
whose pre-state satisfies `EqualRankMutation`. -/
theorem const_procRank_step_classification {n : Nat} (hn : 2 ≤ n)
    {S : Nat → LocalConfig n} {k₀ l : Nat}
    (hl : l ≥ k₀)
    (hmass : ExecMassInv (S l).proc)
    (hstep : NoPortStep (S l) (S (l + 1)))
    (hconst : ∀ m ≥ k₀, ∀ i : Fin n, procRank ((S m).proc i) = procRank ((S k₀).proc i))
    (hne : S (l + 1) ≠ S l) :
    ∃ i : Fin n, RmwStep i (S l) (S (l + 1)) ∧
      EqualRankMutation ((S l).proc i) (S l).cell := by
  rcases hstep with heq | ⟨i, hrmw⟩
  · exact (hne heq).elim
  · refine ⟨i, hrmw, ?_⟩
    have hmut : rmwStep ((S l).proc i) (S l).cell ≠ ((S l).proc i, (S l).cell) := by
      intro hnop
      exact hne (hrmw.eq_of_rmwStep_eq hnop)
    have hrank : procRank (rmwStep ((S l).proc i) (S l).cell).1 =
        procRank ((S l).proc i) := by
      have hp : (S (l + 1)).proc i = (rmwStep ((S l).proc i) (S l).cell).1 :=
        congrArg Prod.fst hrmw.1
      rw [← hp, hconst (l + 1) (Nat.le_trans hl (Nat.le_succ l)) i, hconst l hl i]
    exact equalRankMutation_of_rmwStep hn (hmass i) hrank hmut

/-- On the constant-rank tail, once `STOP` (`.msg .sleep`) is in the cell, all
subsequent steps are polls and the local snapshot is frozen forever. -/
theorem const_procRank_stop_freezes {n : Nat} (hn : 2 ≤ n)
    {S : Nat → LocalConfig n} {k₀ l : Nat}
    (hl : l ≥ k₀)
    (hmass : ∀ m ≥ k₀, ExecMassInv (S m).proc)
    (hstep : ∀ m ≥ k₀, NoPortStep (S m) (S (m + 1)))
    (hconst : ∀ m ≥ k₀, ∀ i : Fin n, procRank ((S m).proc i) = procRank ((S k₀).proc i))
    (hsleep : (S l).cell = .msg .sleep) :
    ∀ m ≥ l, S m = S l := by
  intro m hm
  induction hm with
  | refl => rfl
  | @step u hu ih =>
      have hcellu : (S u).cell = .msg .sleep := by rw [ih, hsleep]
      have huk₀ : u ≥ k₀ := Nat.le_trans hl hu
      have hsame : S (u + 1) = S u := by
        rcases hstep u huk₀ with heq | ⟨i, hrmw⟩
        · exact heq
        · apply hrmw.eq_of_rmwStep_eq
          rw [hcellu]
          apply equalRank_sleep_nop hn (hmass u huk₀ i)
          have hp : (S (u + 1)).proc i = (rmwStep ((S u).proc i) (S u).cell).1 :=
            congrArg Prod.fst hrmw.1
          rw [← hcellu, ← hp,
              hconst (u + 1) (Nat.le_trans huk₀ (Nat.le_succ u)) i,
              hconst u huk₀ i]
      exact hsame.trans ih

/-- On the constant-rank tail, no mutating step can write a positive physical count. -/
theorem const_procRank_no_fresh_posCount {n : Nat} (hn : 2 ≤ n)
    {S : Nat → LocalConfig n} {k₀ l : Nat}
    (hl : l ≥ k₀)
    (hmass : ExecMassInv (S l).proc)
    (hstep : NoPortStep (S l) (S (l + 1)))
    (hconst : ∀ m ≥ k₀, ∀ i : Fin n, procRank ((S m).proc i) = procRank ((S k₀).proc i))
    (hne : S (l + 1) ≠ S l)
    {c : Fin (half n + 1)} (hcell' : (S (l + 1)).cell = .count c) :
    c.val = 0 := by
  rcases hstep with heq | ⟨i, hrmw⟩
  · exact (hne heq).elim
  · have hmut : rmwStep ((S l).proc i) (S l).cell ≠ ((S l).proc i, (S l).cell) := by
      intro hnop
      exact hne (hrmw.eq_of_rmwStep_eq hnop)
    have hrank : procRank (rmwStep ((S l).proc i) (S l).cell).1 =
        procRank ((S l).proc i) := by
      have hp : (S (l + 1)).proc i = (rmwStep ((S l).proc i) (S l).cell).1 :=
        congrArg Prod.fst hrmw.1
      rw [← hp, hconst (l + 1) (Nat.le_trans hl (Nat.le_succ l)) i, hconst l hl i]
    have hc : (rmwStep ((S l).proc i) (S l).cell).2 = .count c := by
      rw [← congrArg Prod.snd hrmw.1, hcell']
    exact equalRank_no_fresh_posCount hn (hmass i) hrank hmut hc

/-- On the constant-rank tail, the set of active exit supervisors is invariant
(no ordinary controller is minted or lost). -/
theorem const_procRank_activeExit_invariant {n : Nat}
    {S : Nat → LocalConfig n} {k₀ : Nat}
    (hconst : ∀ l ≥ k₀, ∀ i : Fin n, procRank ((S l).proc i) = procRank ((S k₀).proc i)) :
    ∀ l ≥ k₀, ∀ i : Fin n,
      isActiveExit ((S l).proc i) ↔ isActiveExit ((S k₀).proc i) := by
  intro l hl i
  rw [isActiveExit_iff_procRank_eq_thirteen, isActiveExit_iff_procRank_eq_thirteen,
      hconst l hl i]

/-- Stage 2: Refining the constant-rank tail to a tail on which `cellPhaseScore` is
also constant, leaving only transfer-loop mutations (`XferMutation`). -/
theorem exists_const_rank_and_phase_tail {n : Nat} (hn : 2 ≤ n)
    {S : Nat → LocalConfig n} {k : Nat}
    (hmass : ∀ l ≥ k, ExecMassInv (S l).proc)
    (hstep : ∀ l ≥ k, NoPortStep (S l) (S (l + 1))) :
    ∃ k₁ ≥ k,
      (∀ l ≥ k₁, ∀ i : Fin n, procRank ((S l).proc i) = procRank ((S k₁).proc i)) ∧
      (∀ l ≥ k₁, cellPhaseScore (S l).cell = cellPhaseScore (S k₁).cell) := by
  obtain ⟨k₀, hk₀, hconst⟩ := exists_const_procRank_tail hn hmass hstep
  have hmono : ∀ l ≥ k₀, cellPhaseScore (S l).cell ≤ cellPhaseScore (S (l + 1)).cell := by
    intro l hl
    rcases hstep l (Nat.le_trans hk₀ hl) with heq | ⟨i, hrmw⟩
    · rw [heq]
    · have hrank : procRank (rmwStep ((S l).proc i) (S l).cell).1 =
          procRank ((S l).proc i) := by
        have hp : (S (l + 1)).proc i = (rmwStep ((S l).proc i) (S l).cell).1 :=
          congrArg Prod.fst hrmw.1
        rw [← hp, hconst (l + 1) (Nat.le_trans hl (Nat.le_succ l)) i, hconst l hl i]
      have hcell : (S (l + 1)).cell = (rmwStep ((S l).proc i) (S l).cell).2 :=
        congrArg Prod.snd hrmw.1
      rw [hcell]
      exact cellPhaseScore_le_of_equalRank hn (hmass l (Nat.le_trans hk₀ hl) i) hrank
  have hbound : ∀ l ≥ k₀, cellPhaseScore (S l).cell ≤ 10 :=
    fun l _ => cellPhaseScore_le_ten (S l).cell
  obtain ⟨k₁, hk₁, hphase⟩ := quiet_exists_stabilization_of_mono_bounded hmono hbound
  refine ⟨k₁, Nat.le_trans hk₀ hk₁, ?_, hphase⟩
  intro l hl i
  rw [hconst l (Nat.le_trans hk₁ hl) i, hconst k₁ hk₁ i]

/-- Stage 3 (Full Local-Snapshot Stabilization): on any no-port local-snapshot suffix
with `ExecMassInv` and `2 ≤ n`, the entire local snapshot stabilizes to a constant
configuration without assuming fairness. -/
theorem exists_localSnapshot_stabilization {n : Nat} (hn : 2 ≤ n)
    {S : Nat → LocalConfig n} {k : Nat}
    (hmass : ∀ l ≥ k, ExecMassInv (S l).proc)
    (hstep : ∀ l ≥ k, NoPortStep (S l) (S (l + 1))) :
    ∃ k₂ ≥ k, ∀ l ≥ k₂, S l = S k₂ := by
  obtain ⟨k₁, hk₁, hrank, hphase⟩ := exists_const_rank_and_phase_tail hn hmass hstep
  have hdec_of_ne : ∀ l ≥ k₁, S (l + 1) ≠ S l →
      xferPotential (S (l + 1)) + 1 = xferPotential (S l) := by
    intro l hl hne
    rcases hstep l (Nat.le_trans hk₁ hl) with heq | ⟨i, hrmw⟩
    · exact (hne heq).elim
    · have hmut : rmwStep ((S l).proc i) (S l).cell ≠ ((S l).proc i, (S l).cell) := by
        intro hnop
        exact hne (hrmw.eq_of_rmwStep_eq hnop)
      have hreq : procRank (rmwStep ((S l).proc i) (S l).cell).1 =
          procRank ((S l).proc i) := by
        have hp : (S (l + 1)).proc i = (rmwStep ((S l).proc i) (S l).cell).1 :=
          congrArg Prod.fst hrmw.1
        rw [← hp, hrank (l + 1) (Nat.le_trans hl (Nat.le_succ l)) i, hrank l hl i]
      have hpeq : cellPhaseScore (rmwStep ((S l).proc i) (S l).cell).2 =
          cellPhaseScore (S l).cell := by
        have hc : (S (l + 1)).cell = (rmwStep ((S l).proc i) (S l).cell).2 :=
          congrArg Prod.snd hrmw.1
        rw [← hc, hphase (l + 1) (Nat.le_trans hl (Nat.le_succ l)), hphase l hl]
      have hxfer := xferMutation_of_equalRank_equalPhase hn
        (hmass l (Nat.le_trans hk₁ hl) i) hreq hpeq hmut
      exact xferPotential_dec_of_xferMutation hrmw hxfer
  have hanti : ∀ l ≥ k₁, xferPotential (S (l + 1)) ≤ xferPotential (S l) := by
    intro l hl
    by_cases hne : S (l + 1) = S l
    · rw [hne]
    · have hdec := hdec_of_ne l hl hne
      omega
  obtain ⟨k₂, hk₂, hpot⟩ := quiet_exists_stabilization_of_anti (f := fun l => xferPotential (S l)) hanti
  have hstep_eq : ∀ l ≥ k₂, S (l + 1) = S l := by
    intro l hl
    by_contra hne
    have hdec := hdec_of_ne l (Nat.le_trans hk₂ hl) hne
    have h1 := hpot (l + 1) (Nat.le_trans hl (Nat.le_succ l))
    have h2 := hpot l hl
    omega
  refine ⟨k₂, Nat.le_trans hk₁ hk₂, ?_⟩
  intro l hl
  induction hl with
  | refl => rfl
  | @step m hm ih => exact (hstep_eq m hm).trans ih

/-! ### Closed-Run Lifting on No-Port Execution Suffixes -/

/-- Predicate recognizing port events (`port d b`) in a closed execution label. -/
def isPortLabel {n : Nat} : Label (signature n) → Prop
  | ⟨_, .port _ _⟩ => True
  | _ => False

/-- A closed run has no port events from slot `k` onward. -/
def NoPortSuffix {n : Nat} {U : Collection (signature n)}
    (r : ClosedRun U) (k : Nat) : Prop :=
  ∀ l ≥ k, ∀ a t, r.events.get? l = some (a, t) → ¬ isPortLabel a

private theorem quiet_stateAt_succ_of_none {n : Nat} {U : Collection (signature n)}
    {r : ClosedRun U} {l : Nat} (he : r.events.get? l = none) :
    r.stateAt (l + 1) = r.stateAt l := by
  simp [Path.stateAt, he]

private theorem quiet_stateAt_succ_of_some {n : Nat} {U : Collection (signature n)}
    {r : ClosedRun U} {l : Nat} {a : Label (signature n)} {t : Config U}
    (he : r.events.get? l = some (a, t)) :
    r.stateAt (l + 1) = t := by
  simp [Path.stateAt, he]

/-- Every non-port closed transition induces an `RmwStep` between snapshots. -/
theorem rmwStep_of_closed_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {a : Label (signature n)}
    (step : (closed (machine n) U).step s a t)
    (hnoport : ¬ isPortLabel a) :
    ∃ i : Fin n, RmwStep i (snapshot s) (snapshot t) := by
  obtain ⟨i, op⟩ := a
  cases op with
  | port d b => exact (hnoport trivial).elim
  | access x a =>
      cases x
      cases a
      exact ⟨i, step.1.1.2.1.2, step.1.2⟩
  | internal a => exact nomatch a
  | user a => exact nomatch a

/-- Each slot on a no-port suffix of a closed execution advances the local snapshot
by `NoPortStep` (either stutter on a padded slot or an atomic RMW step). -/
theorem noPortStep_stateAt {n : Nat} {U : Collection (signature n)}
    {r : ClosedRun U} {k l : Nat}
    (hnoport : NoPortSuffix r k)
    (hstep : ∀ m ≥ k, ∀ a t, r.events.get? m = some (a, t) →
      (closed (machine n) U).step (r.stateAt m) a t)
    (hl : l ≥ k) :
    NoPortStep (snapshot (r.stateAt l)) (snapshot (r.stateAt (l + 1))) := by
  cases he : r.events.get? l with
  | none =>
      left
      rw [quiet_stateAt_succ_of_none he]
  | some ev =>
      rcases ev with ⟨a, t⟩
      right
      rw [quiet_stateAt_succ_of_some he]
      exact rmwStep_of_closed_step (hstep l hl a t he) (hnoport l hl a t he)

/-- Closed-run Stage 1: on any no-port suffix of a closed execution with `2 ≤ n`,
all local PC ranks stabilize to constants on a common tail `k₀ ≥ k`. -/
theorem closedRun_const_procRank_tail {n : Nat} (hn : 2 ≤ n)
    {U : Collection (signature n)} {r : ClosedRun U} {k : Nat}
    (execution : r.IsExecution (closed (machine n) U))
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    (hstep : ∀ m ≥ k, ∀ a t, r.events.get? m = some (a, t) →
      (closed (machine n) U).step (r.stateAt m) a t)
    (hnoport : NoPortSuffix r k) :
    ∃ k₀ ≥ k, ∀ l ≥ k₀, ∀ i : Fin n,
      procRank ((snapshot (r.stateAt l)).proc i) =
      procRank ((snapshot (r.stateAt k₀)).proc i) := by
  refine exists_const_procRank_tail hn
    (S := fun l => snapshot (r.stateAt l)) ?_ ?_
  · intro l _
    exact (execInv_localSteps_of_phase hn hphase (snapshot_path execution l)).mass
  · intro l hl
    exact noPortStep_stateAt hnoport hstep hl

/-- Closed-run full local-snapshot stabilization: on any no-port suffix of a closed
execution with `2 ≤ n`, the local snapshot stabilizes completely without fairness. -/
theorem closedRun_snapshot_stabilizes {n : Nat} (hn : 2 ≤ n)
    {U : Collection (signature n)} {r : ClosedRun U} {k : Nat}
    (execution : r.IsExecution (closed (machine n) U))
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    (hstep : ∀ m ≥ k, ∀ a t, r.events.get? m = some (a, t) →
      (closed (machine n) U).step (r.stateAt m) a t)
    (hnoport : NoPortSuffix r k) :
    ∃ k₂ ≥ k, ∀ l ≥ k₂, snapshot (r.stateAt l) = snapshot (r.stateAt k₂) := by
  refine exists_localSnapshot_stabilization hn
    (S := fun l => snapshot (r.stateAt l)) ?_ ?_
  · intro l _
    exact (execInv_localSteps_of_phase hn hphase (snapshot_path execution l)).mass
  · intro l hl
    exact noPortStep_stateAt hnoport hstep hl

/-- Unpacked corollary of `closedRun_snapshot_stabilizes`: both all local process
states and the shared cell become constant from `k₂` onward. -/
theorem closedRun_state_stabilizes {n : Nat} (hn : 2 ≤ n)
    {U : Collection (signature n)} {r : ClosedRun U} {k : Nat}
    (execution : r.IsExecution (closed (machine n) U))
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    (hstep : ∀ m ≥ k, ∀ a t, r.events.get? m = some (a, t) →
      (closed (machine n) U).step (r.stateAt m) a t)
    (hnoport : NoPortSuffix r k) :
    ∃ k₂ ≥ k, ∀ l ≥ k₂,
      (∀ i : Fin n, (r.stateAt l).1.proc i = (r.stateAt k₂).1.proc i) ∧
      (r.stateAt l).1.heap .cell = (r.stateAt k₂).1.heap .cell := by
  obtain ⟨k₂, hk₂, hstab⟩ :=
    closedRun_snapshot_stabilizes hn execution hphase hstep hnoport
  refine ⟨k₂, hk₂, fun l hl => ?_⟩
  have hs := hstab l hl
  exact ⟨fun i => congrFun (congrArg LocalConfig.proc hs) i,
         congrArg LocalConfig.cell hs⟩

end ExecutiveME

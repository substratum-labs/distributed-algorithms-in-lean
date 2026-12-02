import DistributedAlgorithms.MutualExclusion.ExecutiveME.Solves
import DistributedAlgorithms.MutualExclusion.ExecutiveME.ServiceStages

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

/-!
# Main-Cohort Barrier and Decreasing Potential for `ExecutiveME`

This module establishes the core local-step machinery for individual service once a process
reaches `.main`:

1. Application of the reachable phase and main-balance invariants;
2. Zero-carrier credit lemmas (`ProcState.carrierTag` + `ProcShape`), idle impossibility
   in any snapshot with a `.main` process, and strict positivity of `owner.main` in `.supCheck`;
3. The no-new-main-drain barrier `MainBarrier` (absence of `.supDrain`, `.supWaitAckMain`,
   and `.execOwnFree`), established in the poststate of any actual grant and preserved across
   every `LocalStep` while a `.main` process persists;
4. The scalar decreasing potential
   `mainPotential s = count(.main ∨ .recvState ∨ .emitCrit) + sum(favored sleepers) + liveWake s`,
   proved nonincreasing across all `LocalStep`s under `MainBarrier` and strictly decreasing by `1`
   at every actual output `grant`;
5. Local progression from `.main` (cannot sleep; stays `.main` or advances to `.recvState` →
   `.emitCrit` → `.inCrit`) and exclusion of any permanently-`.main` process on a reachable trace
   with infinitely many grants.
-/

/-! ### Section 1: Finset and `updateProc` Accounting Utilities -/

private theorem updateProc_self {n : Nat} (f : Fin n → ProcState) (k : Fin n) :
    updateProc f k (f k) = f := by
  funext j
  by_cases h : j = k
  · subst h; simp [updateProc]
  · simp [updateProc, h]

private theorem sum_updateProc {n : Nat} (g : ProcState → Nat) (f : Fin n → ProcState)
    (k : Fin n) (q : ProcState) :
    Finset.univ.sum (fun j => g (updateProc f k q j)) + g (f k) =
      Finset.univ.sum (fun j => g (f j)) + g q := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j => g (updateProc f k q j)) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j => g (f j)) (Finset.mem_univ k)
  have heq :
      (Finset.univ.erase k).sum (fun j => g (updateProc f k q j)) =
        (Finset.univ.erase k).sum (fun j => g (f j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [updateProc, hne]
  have hk : updateProc f k q k = q := by simp [updateProc]
  rw [hk, heq] at h1
  omega

private theorem sum_eq_single_univ {n : Nat} (f : Fin n → Nat) (o : Fin n)
    (hzero : ∀ j : Fin n, j ≠ o → f j = 0) :
    Finset.univ.sum f = f o := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ o)
  have h2 : (Finset.univ.erase o).sum f = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j hj
    exact hzero j (Finset.mem_erase.mp hj).1
  rw [h2, Nat.add_zero] at h1
  exact h1.symm

/-- Number of processes currently in `.main`. -/
def mainCount {n : Nat} (f : Fin n → ProcState) : Nat :=
  mainProcCount f

/-- Per-process main-queue credit: local `main` counter plus carried main-credit tag. -/
def procMainSupply (p : ProcState) : Nat :=
  p.main + procMainMsgCredit p

/-- Exact main-queue conservation invariant. -/
def MainBalance {n : Nat} (s : LocalConfig n) : Prop :=
  mainCount s.proc =
    Finset.univ.sum (fun j => procMainSupply (s.proc j)) + cellMainCredit s.cell

private theorem mainBalance_localSteps {n : Nat} (hn : 2 ≤ n)
    {s : LocalConfig n} (reach : LocalSteps (initLocalConfig n) s) : MainBalance s := by
  have h := main_card_eq_of_globalBal_zero (f := s.proc) (cell := s.cell)
    (congrArg Balance.main (globalBal_localSteps hn reach))
  simpa only [MainBalance, mainCount, procMainSupply, Finset.sum_add_distrib] using h

/-! ### Section 5: Zero-Carrier Credit, Idle Impossibility, and `.supCheck` Main Positivity -/

/-- Under `ProcShape`, a process with `carrierTag = none` carries zero main-message credit. -/
theorem procMainMsgCredit_eq_zero_of_carrierTag_none {p : ProcState}
    (hs : ProcShape p) (hcar : p.carrierTag = none) :
    procMainMsgCredit p = 0 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | restore m =>
      simp only [ProcState.carrierTag] at hcar
      cases hcar
  | execWaitStop =>
      simp only [ProcState.carrierTag] at hcar
      subst hcar
      rfl
  | rem | asleep | emitRem =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, _, rfl⟩
      rfl
  | enter | execWork | buf | main | supDrain =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, rfl⟩
      rfl
  | execOwnFree | supWaitAckMain | supWaitAckCrit | supSend | supWaitAckXfer =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, rfl⟩
      rfl
  | recvState | emitCrit | inCrit | supCheck | supWaitAckWake =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, rfl⟩
      rfl

/-- Under `ProcShape`, a process with `carrierTag = none` carries zero wake-message credit. -/
theorem procWakeMsgCredit_eq_zero_of_carrierTag_none {p : ProcState}
    (hs : ProcShape p) (hcar : p.carrierTag = none) :
    procWakeMsgCredit p = 0 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | restore m =>
      simp only [ProcState.carrierTag] at hcar
      cases hcar
  | execWaitStop =>
      simp only [ProcState.carrierTag] at hcar
      subst hcar
      rfl
  | rem | asleep | emitRem =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, _, rfl⟩
      rfl
  | enter | execWork | buf | main | supDrain =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, rfl⟩
      rfl
  | execOwnFree | supWaitAckMain | supWaitAckCrit | supSend | supWaitAckXfer =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, rfl⟩
      rfl
  | recvState | emitCrit | inCrit | supCheck | supWaitAckWake =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, rfl⟩
      rfl

/-- Under `ProcShape`, any non-owner, non-receiver process has `p.main = 0`. -/
theorem proc_main_eq_zero_of_not_owner_not_recv {p : ProcState}
    (hs : ProcShape p) (hown : p.pc.isOwner = false) (hrecv : p.pc.isReceiver = false) :
    p.main = 0 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | rem | asleep | emitRem =>
      dsimp only [ProcShape] at hs
      exact hs.2.1
  | enter | execWork | buf | main =>
      dsimp only [ProcShape] at hs
      exact hs.2.1
  | execWaitStop =>
      dsimp only [ProcShape] at hs
      exact hs.2.1
  | restore m =>
      dsimp only [ProcShape] at hs
      exact hs.2.2.1
  | recvState =>
      simp only [PC.isReceiver] at hrecv
      cases hrecv
  | execOwnFree | emitCrit | inCrit | supCheck | supDrain
  | supWaitAckWake | supWaitAckMain | supWaitAckCrit | supSend | supWaitAckXfer =>
      simp only [PC.isOwner] at hown
      cases hown

private theorem cellMainCredit_eq_zero_of_isCountOrSleep {n : Nat} {cell : CellVal n}
    (h : cell.isCountOrSleep) : cellMainCredit cell = 0 := by
  cases cell with
  | idle => exact False.elim h
  | count _ => rfl
  | msg m =>
      cases m <;> first | rfl | exact False.elim h

/-- An idle shared cell is impossible whenever some process is in `.main`. -/
theorem cell_ne_idle_of_main {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hs : ∀ j : Fin n, ProcShape (s.proc j)) (hbal : MainBalance s)
    {i : Fin n} (hi : (s.proc i).pc = .main) :
    s.cell ≠ .idle := by
  intro hcell
  obtain ⟨hown, hrecv, hcar⟩ := Phase.of_cell_idle hp hcell
  have hge : 1 ≤ mainCount s.proc := by
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (PC.inMain_eq_true_iff _).mpr hi⟩⟩
  have hsup0 : Finset.univ.sum (fun j => procMainSupply (s.proc j)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    have hm0 : (s.proc j).main = 0 :=
      proc_main_eq_zero_of_not_owner_not_recv (hs j) (hown j) (hrecv j)
    have hcr0 : procMainMsgCredit (s.proc j) = 0 :=
      procMainMsgCredit_eq_zero_of_carrierTag_none (hs j) (hcar j)
    simp [procMainSupply, hm0, hcr0]
  have hc0 : cellMainCredit s.cell = 0 := by
    rw [hcell]; rfl
  unfold MainBalance at hbal
  omega

/-- Whenever a `.main` process exists, the sole owner in `.supCheck` carries strictly positive
`main` count (so `.supCheck` cannot initiate a `.buf → .main` drain). -/
theorem supCheck_main_pos_of_main {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hs : ∀ j : Fin n, ProcShape (s.proc j)) (hbal : MainBalance s)
    {i o : Fin n} (hi : (s.proc i).pc = .main) (ho : (s.proc o).pc = .supCheck) :
    0 < (s.proc o).main := by
  have ⟨hown, hshape⟩ := hp.of_owner (o := o) (by simp [ho, PC.isOwner])
  dsimp only [OwnerShape] at hshape
  rw [ho] at hshape
  dsimp only at hshape
  rcases hshape with ⟨⟨hcs, hcar⟩, hrecv⟩
  have hge : 1 ≤ mainCount s.proc := by
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (PC.inMain_eq_true_iff _).mpr hi⟩⟩
  have hsup : Finset.univ.sum (fun j => procMainSupply (s.proc j)) = (s.proc o).main := by
    have hsingle := sum_eq_single_univ (fun j => procMainSupply (s.proc j)) o (by
      intro j hjo
      have hm0 : (s.proc j).main = 0 :=
        proc_main_eq_zero_of_not_owner_not_recv (hs j) (hown.2 j hjo) (hrecv j)
      have hcr0 : procMainMsgCredit (s.proc j) = 0 :=
        procMainMsgCredit_eq_zero_of_carrierTag_none (hs j) (hcar j)
      simp [procMainSupply, hm0, hcr0])
    have hcro : procMainMsgCredit (s.proc o) = 0 :=
      procMainMsgCredit_eq_zero_of_carrierTag_none (hs o) (hcar o)
    simpa [procMainSupply, hcro] using hsingle
  have hc0 : cellMainCredit s.cell = 0 :=
    cellMainCredit_eq_zero_of_isCountOrSleep hcs
  unfold MainBalance at hbal
  omega

/-! ### Section 6: The No-New-Main-Drain Barrier (`MainBarrier`) -/

/-- No process is in `.supDrain`, `.supWaitAckMain`, or `.execOwnFree`.
Once established in the poststate of an anchor grant, this barrier persists across every
`LocalStep` as long as a `.main` process remains. -/
def MainBarrier {n : Nat} (s : LocalConfig n) : Prop :=
  ∀ j : Fin n,
    (s.proc j).pc ≠ .supDrain ∧
    (s.proc j).pc ≠ .supWaitAckMain ∧
    (s.proc j).pc ≠ .execOwnFree

/-- Any snapshot containing a process in `.inCrit` (e.g., the poststate of a grant) satisfies
`MainBarrier`, since the `.inCrit` process is the unique owner. -/
theorem mainBarrier_of_inCrit {n : Nat} {s : LocalConfig n}
    (hp : Phase s) {g : Fin n} (hg : (s.proc g).pc = .inCrit) :
    MainBarrier s := by
  have ⟨hown, _⟩ := hp.of_owner (o := g) (by simp [hg, PC.isOwner])
  intro j
  by_cases hjg : j = g
  · subst hjg
    rw [hg]
    exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  · have hno : (s.proc j).pc.isOwner = false := hown.2 j hjg
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h] at hno; cases hno
    · intro h; rw [h] at hno; cases hno
    · intro h; rw [h] at hno; cases hno

theorem mainBarrier_of_inCrit_localSteps {n : Nat} {s : LocalConfig n}
    (hsteps : LocalSteps (initLocalConfig n) s) {g : Fin n} (hg : (s.proc g).pc = .inCrit) :
    MainBarrier s :=
  mainBarrier_of_inCrit (phase_localSteps hsteps) hg

private theorem portStep_preserves_barrier_pc {d} {a} {p q : ProcState}
    (hbarP : p.pc ≠ .supDrain ∧ p.pc ≠ .supWaitAckMain ∧ p.pc ≠ .execOwnFree)
    (hport : portStep (d := d) a p q) :
    q.pc ≠ .supDrain ∧ q.pc ≠ .supWaitAckMain ∧ q.pc ≠ .execOwnFree := by
  cases d with
  | input =>
      cases a with
      | tryEntry =>
          dsimp only [portStep] at hport; subst hport
          by_cases hpc : p.pc = .rem
          · rw [ite_eq_left hpc]; exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          · rw [ite_eq_right hpc]; exact hbarP
      | release =>
          dsimp only [portStep] at hport; subst hport
          by_cases hpc : p.pc = .inCrit
          · rw [ite_eq_left hpc]; exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          · rw [ite_eq_right hpc]; exact hbarP
  | output =>
      cases a with
      | grant =>
          dsimp only [portStep] at hport; rcases hport with ⟨_, rfl⟩
          exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      | done =>
          dsimp only [portStep] at hport; rcases hport with ⟨_, rfl⟩
          exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

private theorem rmwStep_preserves_barrier_pc {n : Nat} {p q : ProcState} {cell cell' : CellVal n}
    (hnotIdle : cell ≠ .idle)
    (hbarP : p.pc ≠ .supDrain ∧ p.pc ≠ .supWaitAckMain ∧ p.pc ≠ .execOwnFree)
    (hsupCheck : p.pc = .supCheck → 0 < p.main)
    (hrmw : (q, cell') = rmwStep p cell) :
    q.pc ≠ .supDrain ∧ q.pc ≠ .supWaitAckMain ∧ q.pc ≠ .execOwnFree := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | supDrain => exact False.elim (hbarP.1 rfl)
  | supWaitAckMain => exact False.elim (hbarP.2.1 rfl)
  | execOwnFree => exact False.elim (hbarP.2.2 rfl)
  | rem | emitCrit | inCrit | emitRem =>
      dsimp only [rmwStep] at hrmw
      rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
      exact hbarP
  | enter =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          split at hrmw
          · rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          · split at hrmw
            · rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
            · rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact hbarP
      | msg m =>
          dsimp only [rmwStep] at hrmw
          by_cases hm : m = .sleep
          · rw [ite_eq_left hm] at hrmw
            by_cases hsl : sleepers = 0
            · rw [ite_eq_left hsl] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
            · rw [ite_eq_right hsl] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact hbarP
          · rw [ite_eq_right hm] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | execWork | execWaitStop =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          · rw [ite_eq_right hd] at hrmw
            cases held with
            | none =>
                dsimp only at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
            | some _ =>
                dsimp only at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      | msg m =>
          dsimp only [rmwStep] at hrmw
          by_cases hm : m = .sleep
          · rw [ite_eq_left hm] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact hbarP
          · rw [ite_eq_right hm] at hrmw
            cases held with
            | none =>
                dsimp only at hrmw
                by_cases hd : debt > 0
                · rw [ite_eq_left hd] at hrmw
                  rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                  exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
                · rw [ite_eq_right hd] at hrmw
                  rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                  exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
            | some _ =>
                dsimp only at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact hbarP
  | asleep =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact hbarP
      | msg m =>
          cases m <;> dsimp only [rmwStep] at hrmw <;> rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          all_goals exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | restore m0 =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val = 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact hbarP
      | msg m =>
          cases m with
          | sleep =>
              dsimp only [rmwStep] at hrmw
              by_cases hsl : sleepers = 0
              · rw [ite_eq_left hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
              · rw [ite_eq_right hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact hbarP
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact hbarP
  | buf =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact hbarP
      | msg m =>
          cases m with
          | enterMain =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          | sleep =>
              dsimp only [rmwStep] at hrmw
              by_cases hsl : sleepers = 0
              · rw [ite_eq_left hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
              · rw [ite_eq_right hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact hbarP
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact hbarP
  | main =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact hbarP
      | msg m =>
          cases m <;> dsimp only [rmwStep] at hrmw <;> rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          all_goals exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | recvState =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact hbarP
      | msg m =>
          cases m <;> dsimp only [rmwStep] at hrmw <;> rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          all_goals exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | supCheck =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | msg _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact hbarP
      | count c =>
          dsimp only [rmwStep] at hrmw
          have hpos : 0 < main := hsupCheck rfl
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
          · rw [ite_eq_right hc] at hrmw
            by_cases hsl : sleepers > 0
            · rw [ite_eq_left hsl] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
            · rw [ite_eq_right hsl] at hrmw
              have hma : main > 0 := hpos
              rw [ite_eq_left hma] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | supWaitAckWake | supWaitAckCrit | supWaitAckXfer =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact hbarP
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact hbarP
      | msg m =>
          cases m <;> dsimp only [rmwStep] at hrmw <;> rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          all_goals exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | supSend =>
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | msg _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact hbarP
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact hbarP
          · rw [ite_eq_right hc] at hrmw
            by_cases hma : main > 0
            · rw [ite_eq_left hma] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
            · rw [ite_eq_right hma] at hrmw
              by_cases hbu : buf > 0
              · rw [ite_eq_left hbu] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
              · rw [ite_eq_right hbu] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

/-- `MainBarrier` is preserved across every `LocalStep` from a snapshot containing a `.main`
process. -/
theorem mainBarrier_localStep {n : Nat} {s s' : LocalConfig n} {i : Fin n}
    (hp : Phase s)
    (hs : ∀ j : Fin n, ProcShape (s.proc j))
    (hbal : MainBalance s)
    (hi : (s.proc i).pc = .main)
    (hbar : MainBarrier s)
    (hstep : LocalStep s s') :
    MainBarrier s' := by
  cases hstep with
  | port k d a s q hport =>
      intro j
      by_cases hjk : j = k
      · subst hjk
        simpa [updateProc] using portStep_preserves_barrier_pc (hbar j) hport
      · simpa [updateProc, hjk] using hbar j
  | rmw k s q v hrmw =>
      have hnotIdle : s.cell ≠ .idle := cell_ne_idle_of_main hp hs hbal hi
      have hsupCheck : (s.proc k).pc = .supCheck → 0 < (s.proc k).main :=
        fun hk => supCheck_main_pos_of_main hp hs hbal hi hk
      intro j
      by_cases hjk : j = k
      · subst hjk
        simpa [updateProc] using rmwStep_preserves_barrier_pc hnotIdle (hbar j) hsupCheck hrmw.2
      · simpa [updateProc, hjk] using hbar j

/-! ### Section 7: Scalar Decreasing Potential Under `MainBarrier` -/

/-- Indicator for the main-to-grant cohort (`.main`, `.recvState`, `.emitCrit`). -/
def inMainCohort (pc : PC) : Bool :=
  match pc with
  | .main | .recvState | .emitCrit => true
  | _ => false

/-- Indicator for modes whose private `sleepers` count is tracked in the barrier potential. -/
def isFavoredSleeper (pc : PC) : Bool :=
  match pc with
  | .main | .recvState | .emitCrit | .inCrit | .supCheck | .supWaitAckWake => true
  | _ => false

/-- Number of processes in `.main`, `.recvState`, or `.emitCrit`. -/
def mainCohortCount {n : Nat} (s : LocalConfig n) : Nat :=
  Finset.univ.sum (fun j => if inMainCohort (s.proc j).pc then 1 else 0)

/-- Sum of private `sleepers` held by processes in favored modes. -/
def favoredSleeperSum {n : Nat} (s : LocalConfig n) : Nat :=
  Finset.univ.sum (fun j => if isFavoredSleeper (s.proc j).pc then (s.proc j).sleepers else 0)

/-- Local per-process contribution to `mainPotential`. -/
def procMainPot (p : ProcState) : Nat :=
  (if inMainCohort p.pc then 1 else 0)
  + (if isFavoredSleeper p.pc then p.sleepers else 0)
  + procWakeMsgCredit p

/-- Scalar potential under the main-cohort barrier:
`count(.main ∨ .recvState ∨ .emitCrit) + sum(favored sleepers) + liveWake`. -/
def mainPotential {n : Nat} (s : LocalConfig n) : Nat :=
  mainCohortCount s + favoredSleeperSum s + liveWake s

theorem mainPotential_eq_sum {n : Nat} (s : LocalConfig n) :
    mainPotential s =
      Finset.univ.sum (fun j => procMainPot (s.proc j)) + cellWakeCredit s.cell := by
  simp only [mainPotential, mainCohortCount, favoredSleeperSum, liveWake, procMainPot,
    Finset.sum_add_distrib]
  omega

private theorem restore_wakeCredit_eq {n : Nat} (m : Msg) (b ma d s : Nat) :
    procWakeMsgCredit ⟨.restore m, b, ma, d, s, none⟩ = cellWakeCredit (n := n) (.msg m) := by
  cases m <;> rfl

private theorem execWaitStop_wakeCredit_eq {n : Nat} (m : Msg) (b ma d s : Nat) :
    procWakeMsgCredit ⟨.execWaitStop, b, ma, d, s, some m⟩ = cellWakeCredit (n := n) (.msg m) := by
  cases m <;> rfl

/-- Local potential nonincrease for every port transition. -/
theorem portStep_mainPot_le {d} {a} {p q : ProcState}
    (hport : portStep (d := d) a p q) :
    procMainPot q ≤ procMainPot p := by
  cases d with
  | input =>
      cases a with
      | tryEntry =>
          dsimp only [portStep] at hport; subst hport
          by_cases hpc : p.pc = .rem
          · rw [ite_eq_left hpc]
            have h0 : procMainPot ⟨.enter, 0, 0, 0, 0, none⟩ = 0 := rfl
            rw [h0]
            exact Nat.zero_le _
          · rw [ite_eq_right hpc]
      | release =>
          dsimp only [portStep] at hport; subst hport
          by_cases hpc : p.pc = .inCrit
          · rw [ite_eq_left hpc]
            rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
            dsimp only at hpc; subst hpc
            have hcr :
                procWakeMsgCredit ⟨.supCheck, buf, main, debt, sleepers, held⟩ =
                  procWakeMsgCredit ⟨.inCrit, buf, main, debt, sleepers, held⟩ := by
              cases held with
              | none => rfl
              | some m => cases m <;> rfl
            simp [procMainPot, inMainCohort, isFavoredSleeper, hcr]
          · rw [ite_eq_right hpc]
  | output =>
      cases a with
      | grant =>
          dsimp only [portStep] at hport; rcases hport with ⟨hpc, rfl⟩
          rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
          dsimp only at hpc; subst hpc
          have hcr :
              procWakeMsgCredit ⟨.inCrit, buf, main, debt, sleepers, held⟩ =
                procWakeMsgCredit ⟨.emitCrit, buf, main, debt, sleepers, held⟩ := by
            cases held with
            | none => rfl
            | some m => cases m <;> rfl
          simp [procMainPot, inMainCohort, isFavoredSleeper, hcr]
      | done =>
          dsimp only [portStep] at hport; rcases hport with ⟨_, rfl⟩
          have h0 : procMainPot ⟨.rem, 0, 0, 0, 0, none⟩ = 0 := rfl
          rw [h0]
          exact Nat.zero_le _

/-- Local potential strict decrease by `1` at an output `grant`. -/
theorem portStep_grant_mainPot_eq {p q : ProcState}
    (hgrant : portStep (d := .output) .grant p q) :
    procMainPot q + 1 = procMainPot p := by
  dsimp only [portStep] at hgrant
  rcases hgrant with ⟨hpc, rfl⟩
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hpc; subst hpc
  have hcr :
      procWakeMsgCredit ⟨.inCrit, buf, main, debt, sleepers, held⟩ =
        procWakeMsgCredit ⟨.emitCrit, buf, main, debt, sleepers, held⟩ := by
    cases held with
    | none => rfl
    | some m => cases m <;> rfl
  simp [procMainPot, inMainCohort, isFavoredSleeper, hcr]
  omega

/-- Local actor-plus-cell potential nonincrease for every RMW transition under barrier guards. -/
theorem rmwStep_mainPot_le {n : Nat} {p q : ProcState} {cell cell' : CellVal n}
    (hs : ProcShape p)
    (hnotIdle : cell ≠ .idle)
    (hnotExecOwnFree : p.pc ≠ .execOwnFree)
    (hnotEnterMain : cell ≠ .msg .enterMain)
    (hrmw : (q, cell') = rmwStep p cell) :
    procMainPot q + cellWakeCredit cell' ≤ procMainPot p + cellWakeCredit cell := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | execOwnFree => exact False.elim (hnotExecOwnFree rfl)
  | rem | emitCrit | inCrit | emitRem =>
      dsimp only [rmwStep] at hrmw
      rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
      exact Nat.le_refl _
  | enter =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          split at hrmw
          · rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.buf, 0, 0, 0, sleepers, none⟩ = 0 := rfl
            simp [hq, cellWakeCredit]
          · split at hrmw
            · rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.execWork, 0, 0, c.val, sleepers, none⟩ = 0 := rfl
              simp [hq, cellWakeCredit]
            · rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
      | msg m =>
          dsimp only [rmwStep] at hrmw
          by_cases hm : m = .sleep
          · rw [ite_eq_left hm] at hrmw
            by_cases hsl : sleepers = 0
            · rw [ite_eq_left hsl] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.asleep, 0, 0, 0, sleepers, none⟩ = 0 := rfl
              simp [hq, cellWakeCredit]
            · rw [ite_eq_right hsl] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
          · rw [ite_eq_right hm] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have h1 : procWakeMsgCredit ⟨.enter, 0, 0, 0, sleepers, none⟩ = 0 := rfl
            have h2 := restore_wakeCredit_eq (n := n) m 0 0 0 sleepers
            have hc2 : cellWakeCredit (n := n) (.count (finOneSat n)) = 0 := rfl
            simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc2]
  | execWork =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.execWaitStop, 0, 0, debt + c.val - 1, 1, none⟩ = 0 := rfl
            have hc : cellWakeCredit (n := n) (.msg .sleep) = 0 := rfl
            simp [hq, hc]
          · rw [ite_eq_right hd] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.enter, 0, 0, 0, 0, none⟩ = 0 := rfl
            have hc : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [hq, hc]
      | msg m =>
          dsimp only [rmwStep] at hrmw
          by_cases hm : m = .sleep
          · rw [ite_eq_left hm] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Nat.le_refl _
          · rw [ite_eq_right hm] at hrmw
            by_cases hd : debt > 0
            · rw [ite_eq_left hd] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.execWork, 0, 0, debt, 0, none⟩ = 0 := rfl
              have h2 := execWaitStop_wakeCredit_eq (n := n) m 0 0 (debt - 1) 1
              have hc2 : cellWakeCredit (n := n) (.msg .sleep) = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc2]
            · rw [ite_eq_right hd] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.execWork, 0, 0, debt, 0, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.enter, 0, 0, 0, 0, none⟩ = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2]
  | execWaitStop =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, _⟩
      cases held with
      | none =>
          cases cell with
          | idle => exact False.elim (hnotIdle rfl)
          | count c =>
              dsimp only [rmwStep] at hrmw
              by_cases hd : debt + c.val > 0
              · rw [ite_eq_left hd] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have hq : procMainPot ⟨.execWaitStop, 0, 0, debt + c.val - 1, sleepers + 1, none⟩ = 0 := rfl
                have hc : cellWakeCredit (n := n) (.msg .sleep) = 0 := rfl
                simp [hq, hc]
              · rw [ite_eq_right hd] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have hq : procMainPot ⟨.enter, 0, 0, 0, sleepers, none⟩ = 0 := rfl
                have hc : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
                simp [hq, hc]
          | msg m =>
              dsimp only [rmwStep] at hrmw
              by_cases hm : m = .sleep
              · rw [ite_eq_left hm] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact Nat.le_refl _
              · rw [ite_eq_right hm] at hrmw
                by_cases hd : debt > 0
                · rw [ite_eq_left hd] at hrmw
                  rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                  have h1 : procWakeMsgCredit ⟨.execWaitStop, 0, 0, debt, sleepers, none⟩ = 0 := rfl
                  have h2 := execWaitStop_wakeCredit_eq (n := n) m 0 0 (debt - 1) (sleepers + 1)
                  have hc2 : cellWakeCredit (n := n) (.msg .sleep) = 0 := rfl
                  simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc2]
                · rw [ite_eq_right hd] at hrmw
                  rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                  have h1 : procWakeMsgCredit ⟨.execWaitStop, 0, 0, debt, sleepers, none⟩ = 0 := rfl
                  have h2 : procWakeMsgCredit ⟨.enter, 0, 0, 0, sleepers, none⟩ = 0 := rfl
                  simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2]
      | some m0 =>
          cases cell with
          | idle => exact False.elim (hnotIdle rfl)
          | count c =>
              dsimp only [rmwStep] at hrmw
              by_cases hd : debt + c.val > 0
              · rw [ite_eq_left hd] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have h1 := execWaitStop_wakeCredit_eq (n := n) m0 0 0 debt sleepers
                have h2 := execWaitStop_wakeCredit_eq (n := n) m0 0 0 (debt + c.val - 1) (sleepers + 1)
                have hc1 : cellWakeCredit (n := n) (.count c) = 0 := rfl
                have hc2 : cellWakeCredit (n := n) (.msg .sleep) = 0 := rfl
                simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
              · rw [ite_eq_right hd] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have h1 := execWaitStop_wakeCredit_eq (n := n) m0 0 0 debt sleepers
                have h2 : procWakeMsgCredit ⟨.enter, 0, 0, 0, sleepers, none⟩ = 0 := rfl
                have hc1 : cellWakeCredit (n := n) (.count c) = 0 := rfl
                simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1]
          | msg m =>
              dsimp only [rmwStep] at hrmw
              by_cases hm : m = .sleep
              · rw [ite_eq_left hm] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact Nat.le_refl _
              · rw [ite_eq_right hm] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact Nat.le_refl _
  | asleep =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | msg m =>
          cases m with
          | wake =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.asleep, 0, 0, 0, 0, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.main, 0, 0, 0, 0, none⟩ = 0 := rfl
              have hc1 : cellWakeCredit (n := n) (.msg .wake) = 1 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .ackWake) = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | restore m0 =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val = 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have h1 := restore_wakeCredit_eq (n := n) m0 0 0 0 sleepers
            have h2 : procWakeMsgCredit ⟨.buf, 0, 0, 0, sleepers, none⟩ = 0 := rfl
            have hc1 : cellWakeCredit (n := n) (.count c) = 0 := rfl
            simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1]
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Nat.le_refl _
      | msg m =>
          cases m with
          | sleep =>
              dsimp only [rmwStep] at hrmw
              by_cases hsl : sleepers = 0
              · rw [ite_eq_left hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have h1 := restore_wakeCredit_eq (n := n) m0 0 0 0 sleepers
                have h2 : procWakeMsgCredit ⟨.asleep, 0, 0, 0, sleepers, none⟩ = 0 := rfl
                have hc1 : cellWakeCredit (n := n) (.msg .sleep) = 0 := rfl
                simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1]
              · rw [ite_eq_right hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact Nat.le_refl _
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | buf =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | msg m =>
          cases m with
          | enterMain => exact False.elim (hnotEnterMain rfl)
          | sleep =>
              dsimp only [rmwStep] at hrmw
              by_cases hsl : sleepers = 0
              · rw [ite_eq_left hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have hq : procMainPot ⟨.asleep, 0, 0, 0, sleepers, none⟩ = 0 := rfl
                have hc : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
                simp [hq, hc]
              · rw [ite_eq_right hsl] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                exact Nat.le_refl _
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | main =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | msg m =>
          cases m with
          | enterCrit =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.main, 0, 0, 0, sleepers, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.recvState, 0, 0, 0, sleepers, none⟩ = 0 := rfl
              have hc1 : cellWakeCredit (n := n) (.msg .enterCrit) = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .ackCrit) = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | recvState =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have h1 : procWakeMsgCredit ⟨.recvState, buf, main, 0, sleepers, none⟩ = 0 := rfl
            have h2 : procWakeMsgCredit ⟨.recvState, buf + c.val, main, 0, sleepers, none⟩ = 0 := rfl
            have hc1 : cellWakeCredit (n := n) (.count c) = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Nat.le_refl _
      | msg m =>
          cases m with
          | incMain =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.recvState, buf, main, 0, sleepers, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.recvState, buf, main + 1, 0, sleepers, none⟩ = 0 := rfl
              have hc1 : cellWakeCredit (n := n) (.msg .incMain) = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .ackXfer) = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          | incBuf =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.recvState, buf, main, 0, sleepers, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.recvState, buf + 1, main, 0, sleepers, none⟩ = 0 := rfl
              have hc1 : cellWakeCredit (n := n) (.msg .incBuf) = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .ackXfer) = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          | handoffDone =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.recvState, buf, main, 0, sleepers, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.emitCrit, buf, main, 0, sleepers, none⟩ = 0 := rfl
              have hc1 : cellWakeCredit (n := n) (.msg .handoffDone) = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | supCheck =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | msg _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have h1 : procWakeMsgCredit ⟨.supCheck, buf, main, 0, sleepers, none⟩ = 0 := rfl
            have h2 : procWakeMsgCredit ⟨.supCheck, buf + c.val, main, 0, sleepers, none⟩ = 0 := rfl
            have hc1 : cellWakeCredit (n := n) (.count c) = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          · rw [ite_eq_right hc] at hrmw
            by_cases hsl : sleepers > 0
            · rw [ite_eq_left hsl] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.supCheck, buf, main, 0, sleepers, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.supWaitAckWake, buf, main, 0, sleepers - 1, none⟩ = 0 := rfl
              have hc1 : cellWakeCredit (n := n) (.count c) = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .wake) = 1 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
              omega
            · rw [ite_eq_right hsl] at hrmw
              by_cases hma : main > 0
              · rw [ite_eq_left hma] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have hq : procMainPot ⟨.supWaitAckCrit, buf, main - 1, 0, sleepers, none⟩ = 0 := rfl
                have hc2 : cellWakeCredit (n := n) (.msg .enterCrit) = 0 := rfl
                simp [hq, hc2]
              · rw [ite_eq_right hma] at hrmw
                by_cases hbu : buf > 0
                · rw [ite_eq_left hbu] at hrmw
                  rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                  have hq : procMainPot ⟨.supWaitAckMain, buf - 1, main, 0, sleepers, none⟩ = 0 := rfl
                  have hc2 : cellWakeCredit (n := n) (.msg .enterMain) = 0 := rfl
                  simp [hq, hc2]
                · rw [ite_eq_right hbu] at hrmw
                  rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                  have hq : procMainPot ⟨.emitRem, 0, 0, 0, sleepers, none⟩ = 0 := rfl
                  have hc2 : cellWakeCredit (n := n) .idle = 0 := rfl
                  simp [hq, hc2]
  | supDrain =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | msg _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.supDrain, buf + c.val, main, 0, 0, none⟩ = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [hq, hc2]
          · rw [ite_eq_right hc] at hrmw
            by_cases hbu : buf > 0
            · rw [ite_eq_left hbu] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.supWaitAckMain, buf - 1, main, 0, 0, none⟩ = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .enterMain) = 0 := rfl
              simp [hq, hc2]
            · rw [ite_eq_right hbu] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.supWaitAckCrit, 0, main - 1, 0, 0, none⟩ = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .enterCrit) = 0 := rfl
              simp [hq, hc2]
  | supWaitAckWake =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have h1 : procWakeMsgCredit ⟨.supWaitAckWake, buf, main, 0, sleepers, none⟩ = 0 := rfl
            have h2 : procWakeMsgCredit ⟨.supWaitAckWake, buf + c.val, main, 0, sleepers, none⟩ = 0 := rfl
            have hc1 : cellWakeCredit (n := n) (.count c) = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Nat.le_refl _
      | msg m =>
          cases m with
          | ackWake =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have h1 : procWakeMsgCredit ⟨.supWaitAckWake, buf, main, 0, sleepers, none⟩ = 0 := rfl
              have h2 : procWakeMsgCredit ⟨.supCheck, buf, main + 1, 0, sleepers, none⟩ = 0 := rfl
              have hc1 : cellWakeCredit (n := n) (.msg .ackWake) = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
              simp [procMainPot, inMainCohort, isFavoredSleeper, h1, h2, hc1, hc2]
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | supWaitAckMain =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.supWaitAckMain, buf + c.val, main, 0, 0, none⟩ = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [hq, hc2]
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Nat.le_refl _
      | msg m =>
          cases m with
          | ackMain =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.supDrain, buf, main + 1, 0, 0, none⟩ = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
              simp [hq, hc2]
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | supWaitAckCrit =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.supWaitAckCrit, buf + c.val, main, 0, 0, none⟩ = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [hq, hc2]
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Nat.le_refl _
      | msg m =>
          cases m with
          | ackCrit =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.supSend, buf, main, 0, 0, none⟩ = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
              simp [hq, hc2]
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _
  | supSend =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | msg _ =>
          dsimp only [rmwStep] at hrmw
          rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
          exact Nat.le_refl _
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.supSend, buf + c.val, main, 0, 0, none⟩ = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [hq, hc2]
          · rw [ite_eq_right hc] at hrmw
            by_cases hma : main > 0
            · rw [ite_eq_left hma] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.supWaitAckXfer, buf, main - 1, 0, 0, none⟩ = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.msg .incMain) = 0 := rfl
              simp [hq, hc2]
            · rw [ite_eq_right hma] at hrmw
              by_cases hbu : buf > 0
              · rw [ite_eq_left hbu] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have hq : procMainPot ⟨.supWaitAckXfer, buf - 1, main, 0, 0, none⟩ = 0 := rfl
                have hc2 : cellWakeCredit (n := n) (.msg .incBuf) = 0 := rfl
                simp [hq, hc2]
              · rw [ite_eq_right hbu] at hrmw
                rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
                have hq : procMainPot ⟨.emitRem, 0, 0, 0, 0, none⟩ = 0 := rfl
                have hc2 : cellWakeCredit (n := n) (.msg .handoffDone) = 0 := rfl
                simp [hq, hc2]
  | supWaitAckXfer =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      cases cell with
      | idle => exact False.elim (hnotIdle rfl)
      | count c =>
          dsimp only [rmwStep] at hrmw
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            have hq : procMainPot ⟨.supWaitAckXfer, buf + c.val, main, 0, 0, none⟩ = 0 := rfl
            have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
            simp [hq, hc2]
          · rw [ite_eq_right hc] at hrmw
            rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
            exact Nat.le_refl _
      | msg m =>
          cases m with
          | ackXfer =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              have hq : procMainPot ⟨.supSend, buf, main, 0, 0, none⟩ = 0 := rfl
              have hc2 : cellWakeCredit (n := n) (.count (finZero n)) = 0 := rfl
              simp [hq, hc2]
          | _ =>
              dsimp only [rmwStep] at hrmw
              rcases Prod.mk.inj hrmw with ⟨rfl, rfl⟩
              exact Nat.le_refl _

/-- Under `MainBarrier` and a persistent `.main` process, `mainPotential` never increases across
any `LocalStep`. -/
theorem mainPotential_localStep_le {n : Nat} {s s' : LocalConfig n} {i : Fin n}
    (hp : Phase s)
    (hs : ∀ j : Fin n, ProcShape (s.proc j))
    (hbal : MainBalance s)
    (hi : (s.proc i).pc = .main)
    (hbar : MainBarrier s)
    (hstep : LocalStep s s') :
    mainPotential s' ≤ mainPotential s := by
  cases hstep with
  | port k d a s q hport =>
      rw [mainPotential_eq_sum, mainPotential_eq_sum]
      have hsum := sum_updateProc procMainPot s.proc k q
      have hloc := portStep_mainPot_le hport
      dsimp only
      omega
  | rmw k s q v hrmw =>
      have hnotIdle : s.cell ≠ .idle := cell_ne_idle_of_main hp hs hbal hi
      have hnotExecOwnFree : (s.proc k).pc ≠ .execOwnFree := (hbar k).2.2
      have hnotEnterMain : s.cell ≠ .msg .enterMain := by
        intro hcell
        obtain ⟨o, _, hopc, _, _⟩ := Phase.of_cell_enterMain hp hcell
        exact (hbar o).2.1 hopc
      have hloc := rmwStep_mainPot_le (hs k) hnotIdle hnotExecOwnFree hnotEnterMain hrmw.2
      rw [mainPotential_eq_sum, mainPotential_eq_sum]
      have hsum := sum_updateProc procMainPot s.proc k q
      dsimp only
      omega

/-- Every actual output `grant` strictly decreases `mainPotential` by exactly `1`. -/
theorem mainPotential_grant_eq {n : Nat} {s : LocalConfig n} {g : Fin n} {q : ProcState}
    (hgrant : portStep (d := .output) .grant (s.proc g) q) :
    mainPotential ⟨updateProc s.proc g q, s.cell⟩ + 1 = mainPotential s := by
  rw [mainPotential_eq_sum, mainPotential_eq_sum]
  have hsum := sum_updateProc procMainPot s.proc g q
  have hloc := portStep_grant_mainPot_eq hgrant
  dsimp only
  omega

/-! ### Section 8: Local Progression from `.main` and Exclusion of Persistent `.main` -/

/-- An actual output `grant` step between snapshots. -/
def IsGrantStep {n : Nat} (s s' : LocalConfig n) : Prop :=
  ∃ (g : Fin n) (q : ProcState),
    portStep (d := .output) .grant (s.proc g) q ∧
    s' = ⟨updateProc s.proc g q, s.cell⟩

/-- A process in `.main` cannot sleep or regress; every `LocalStep` leaves it in `.main` or
advances it to `.recvState`. -/
theorem main_localStep_next {n : Nat} {s s' : LocalConfig n} {i : Fin n}
    (hi : (s.proc i).pc = .main) (hstep : LocalStep s s') :
    (s'.proc i).pc = .main ∨ (s'.proc i).pc = .recvState := by
  cases hstep with
  | port k d a s q hport =>
      by_cases hik : i = k
      · subst hik
        cases d with
        | input =>
            cases a with
            | tryEntry =>
                dsimp only [portStep] at hport; subst hport
                have hne : (s.proc i).pc ≠ .rem := by rw [hi]; intro h; cases h
                rw [ite_eq_right hne]
                exact Or.inl (by simpa [updateProc] using hi)
            | release =>
                dsimp only [portStep] at hport; subst hport
                have hne : (s.proc i).pc ≠ .inCrit := by rw [hi]; intro h; cases h
                rw [ite_eq_right hne]
                exact Or.inl (by simpa [updateProc] using hi)
        | output =>
            cases a with
            | grant =>
                dsimp only [portStep] at hport
                rw [hi] at hport; cases hport.1
            | done =>
                dsimp only [portStep] at hport
                rw [hi] at hport; cases hport.1
      · exact Or.inl (by simpa [updateProc, hik] using hi)
  | rmw k s q v hrmw =>
      by_cases hik : i = k
      · subst hik
        have h2 := hrmw.2
        rcases hpi : s.proc i with ⟨pc, buf, main, debt, sleepers, held⟩
        rw [hpi] at hi h2
        dsimp only at hi
        subst hi
        cases hcell : s.cell with
        | idle | count _ =>
            rw [hcell] at h2; dsimp only [rmwStep] at h2
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact Or.inl (by simp [updateProc])
        | msg m =>
            cases m with
            | enterCrit =>
                rw [hcell] at h2; dsimp only [rmwStep] at h2
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                exact Or.inr (by simp [updateProc])
            | _ =>
                rw [hcell] at h2; dsimp only [rmwStep] at h2
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                exact Or.inl (by simp [updateProc])
      · exact Or.inl (by simpa [updateProc, hik] using hi)

/-- A process in `.recvState` stays in `.recvState` or advances to `.emitCrit`. -/
theorem recvState_localStep_next {n : Nat} {s s' : LocalConfig n} {i : Fin n}
    (hi : (s.proc i).pc = .recvState) (hstep : LocalStep s s') :
    (s'.proc i).pc = .recvState ∨ (s'.proc i).pc = .emitCrit := by
  cases hstep with
  | port k d a s q hport =>
      by_cases hik : i = k
      · subst hik
        cases d with
        | input =>
            cases a with
            | tryEntry =>
                dsimp only [portStep] at hport; subst hport
                have hne : (s.proc i).pc ≠ .rem := by rw [hi]; intro h; cases h
                rw [ite_eq_right hne]
                exact Or.inl (by simpa [updateProc] using hi)
            | release =>
                dsimp only [portStep] at hport; subst hport
                have hne : (s.proc i).pc ≠ .inCrit := by rw [hi]; intro h; cases h
                rw [ite_eq_right hne]
                exact Or.inl (by simpa [updateProc] using hi)
        | output =>
            cases a with
            | grant =>
                dsimp only [portStep] at hport
                rw [hi] at hport; cases hport.1
            | done =>
                dsimp only [portStep] at hport
                rw [hi] at hport; cases hport.1
      · exact Or.inl (by simpa [updateProc, hik] using hi)
  | rmw k s q v hrmw =>
      by_cases hik : i = k
      · subst hik
        have h2 := hrmw.2
        rcases hpi : s.proc i with ⟨pc, buf, main, debt, sleepers, held⟩
        rw [hpi] at hi h2
        dsimp only at hi
        subst hi
        cases hcell : s.cell with
        | idle =>
            rw [hcell] at h2; dsimp only [rmwStep] at h2
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact Or.inl (by simp [updateProc])
        | count c =>
            rw [hcell] at h2; dsimp only [rmwStep] at h2
            by_cases hc : c.val > 0
            · rw [ite_eq_left hc] at h2
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact Or.inl (by simp [updateProc])
            · rw [ite_eq_right hc] at h2
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact Or.inl (by simp [updateProc])
        | msg m =>
            cases m with
            | handoffDone =>
                rw [hcell] at h2; dsimp only [rmwStep] at h2
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                exact Or.inr (by simp [updateProc])
            | _ =>
                rw [hcell] at h2; dsimp only [rmwStep] at h2
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                exact Or.inl (by simp [updateProc])
      · exact Or.inl (by simpa [updateProc, hik] using hi)

/-- A process in `.emitCrit` stays in `.emitCrit` until its own output `grant` step. -/
theorem emitCrit_localStep_next {n : Nat} {s s' : LocalConfig n} {i : Fin n}
    (hi : (s.proc i).pc = .emitCrit) (hstep : LocalStep s s') :
    (s'.proc i).pc = .emitCrit ∨
      ∃ q : ProcState, portStep (d := .output) .grant (s.proc i) q ∧
        s' = ⟨updateProc s.proc i q, s.cell⟩ := by
  cases hstep with
  | port k d a s q hport =>
      by_cases hik : i = k
      · subst hik
        cases d with
        | input =>
            cases a with
            | tryEntry =>
                dsimp only [portStep] at hport; subst hport
                have hne : (s.proc i).pc ≠ .rem := by rw [hi]; intro h; cases h
                rw [ite_eq_right hne]
                exact Or.inl (by simpa [updateProc] using hi)
            | release =>
                dsimp only [portStep] at hport; subst hport
                have hne : (s.proc i).pc ≠ .inCrit := by rw [hi]; intro h; cases h
                rw [ite_eq_right hne]
                exact Or.inl (by simpa [updateProc] using hi)
        | output =>
            cases a with
            | grant => exact Or.inr ⟨q, hport, rfl⟩
            | done =>
                dsimp only [portStep] at hport
                rw [hi] at hport; cases hport.1
      · exact Or.inl (by simpa [updateProc, hik] using hi)
  | rmw k s q v hrmw =>
      by_cases hik : i = k
      · subst hik
        have hready := hrmw.1
        rw [hi] at hready
        cases hready
      · exact Or.inl (by simpa [updateProc, hik] using hi)

/-- No process can remain in `.main` forever on a reachable local trace with infinitely many
grants: the first grant establishes `MainBarrier`, subsequent steps preserve `MainBarrier` and
never increase `mainPotential`, and each later grant strictly decreases `mainPotential`. -/
theorem no_persistent_main_of_infinitely_many_grants {n : Nat} (hn : 2 ≤ n)
    (seq : Nat → LocalConfig n) {k : Nat} {i : Fin n}
    (hreach : ∀ l ≥ k, LocalSteps (initLocalConfig n) (seq l))
    (hstep : ∀ l ≥ k, seq (l + 1) = seq l ∨ LocalStep (seq l) (seq (l + 1)))
    (hmain : ∀ l ≥ k, ((seq l).proc i).pc = .main)
    (hgrants : ∀ m ≥ k, ∃ l ≥ m, IsGrantStep (seq l) (seq (l + 1))) :
    False := by
  obtain ⟨l₀, hl₀k, g₀, q₀, hgrant₀, hpost₀⟩ := hgrants k (Nat.le_refl k)
  have hanchor_ge : k ≤ l₀ + 1 := Nat.le_trans hl₀k (Nat.le_succ l₀)
  have hg₀_inCrit : ((seq (l₀ + 1)).proc g₀).pc = .inCrit := by
    dsimp only [portStep] at hgrant₀
    rcases hgrant₀ with ⟨_, rfl⟩
    rw [hpost₀]
    simp [updateProc]
  have hbar_anchor : MainBarrier (seq (l₀ + 1)) :=
    mainBarrier_of_inCrit (phase_localSteps (hreach (l₀ + 1) hanchor_ge)) hg₀_inCrit
  have hbar_all : ∀ l ≥ l₀ + 1, MainBarrier (seq l) := by
    intro l hl
    induction hl with
    | refl => exact hbar_anchor
    | @step m hm ih =>
        have hmk : k ≤ m := Nat.le_trans hanchor_ge hm
        rcases hstep m hmk with heq | hloc
        · rw [heq]; exact ih
        · exact mainBarrier_localStep
            (phase_localSteps (hreach m hmk))
            (globalShape_localSteps (hreach m hmk))
            (mainBalance_localSteps hn (hreach m hmk))
            (hmain m hmk)
            ih
            hloc
  have hpot_le : ∀ m ≥ l₀ + 1, ∀ l ≥ m, mainPotential (seq l) ≤ mainPotential (seq m) := by
    intro m hm l hl
    induction hl with
    | refl => exact Nat.le_refl _
    | @step t ht ih =>
        have htk : k ≤ t := Nat.le_trans hanchor_ge (Nat.le_trans hm ht)
        have ht_anchor : l₀ + 1 ≤ t := Nat.le_trans hm ht
        rcases hstep t htk with heq | hloc
        · rw [heq]; exact ih
        · exact Nat.le_trans
            (mainPotential_localStep_le
              (phase_localSteps (hreach t htk))
              (globalShape_localSteps (hreach t htk))
              (mainBalance_localSteps hn (hreach t htk))
              (hmain t htk)
              (hbar_all t ht_anchor)
              hloc)
            ih
  have hdescent : ∀ d : Nat, ∀ m ≥ l₀ + 1, mainPotential (seq m) < d → False := by
    intro d
    induction d with
    | zero =>
        intro m _ hlt
        exact Nat.not_lt_zero _ hlt
    | succ d ih =>
        intro m hm hlt
        have hmk : k ≤ m := Nat.le_trans hanchor_ge hm
        obtain ⟨l, hlm, g, q, hgrant, hpost⟩ := hgrants m hmk
        have hle : mainPotential (seq l) ≤ mainPotential (seq m) := hpot_le m hm l hlm
        have hdec : mainPotential (seq (l + 1)) + 1 = mainPotential (seq l) := by
          rw [hpost]
          exact mainPotential_grant_eq hgrant
        have hlt' : mainPotential (seq (l + 1)) < d := by omega
        have hl1 : l₀ + 1 ≤ l + 1 := Nat.le_trans hm (Nat.le_trans hlm (Nat.le_succ l))
        exact ih (l + 1) hl1 hlt'
  exact hdescent (mainPotential (seq (l₀ + 1)) + 1) (l₀ + 1) (Nat.le_refl _) (Nat.lt_succ_self _)

/-- Consequently, on any reachable local trace with infinitely many grants, a process that
reaches `.main` eventually advances to `.recvState`. -/
theorem main_eventually_enters_recvState_of_infinitely_many_grants {n : Nat} (hn : 2 ≤ n)
    (seq : Nat → LocalConfig n) {k : Nat} {i : Fin n}
    (hreach : ∀ l ≥ k, LocalSteps (initLocalConfig n) (seq l))
    (hstep : ∀ l ≥ k, seq (l + 1) = seq l ∨ LocalStep (seq l) (seq (l + 1)))
    (hstart : ((seq k).proc i).pc = .main)
    (hgrants : ∀ m ≥ k, ∃ l ≥ m, IsGrantStep (seq l) (seq (l + 1))) :
    ∃ l ≥ k, ((seq l).proc i).pc = .recvState := by
  by_contra hno
  have hne : ∀ l ≥ k, ((seq l).proc i).pc ≠ .recvState :=
    fun l hl h => hno ⟨l, hl, h⟩
  have hmain : ∀ l ≥ k, ((seq l).proc i).pc = .main := by
    intro l hl
    induction hl with
    | refl => exact hstart
    | @step m hm ih =>
        rcases hstep m hm with heq | hloc
        · rw [heq]; exact ih
        · rcases main_localStep_next ih hloc with hstay | hrecv
          · exact hstay
          · exact False.elim (hne (m + 1) (Nat.le_trans hm (Nat.le_succ m)) hrecv)
  exact no_persistent_main_of_infinitely_many_grants hn seq hreach hstep hmain hgrants

/-- A pair of successive closed-run snapshots either stutters at the end
of the run or is related by the local transition. -/
theorem snapshot_next {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (l : Nat) :
    snapshot (r.stateAt (l+1)) = snapshot (r.stateAt l) ∨
      LocalStep (snapshot (r.stateAt l)) (snapshot (r.stateAt (l+1))) := by
  cases event : r.events.get? l with
  | none => exact .inl (by simp [Path.stateAt, event])
  | some e =>
    obtain ⟨a,t⟩ := e
    exact .inr (by simpa [Path.stateAt, event] using snapshot_step (run.2 l a t event))

/-- A visible grant projects to a grant transition between successive snapshots. -/
theorem snapshot_grant {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {l : Nat} (grant : Emits r l .grant) :
    IsGrantStep (snapshot (r.stateAt l)) (snapshot (r.stateAt (l+1))) := by
  obtain ⟨j,t,event⟩ := grant
  have step := run.2 l ⟨j,.port .output .grant⟩ t event
  refine ⟨j,procAt t j,step.1.1.1,?_⟩
  rw [show r.stateAt (l+1) = t by simp [Path.stateAt, event], snapshot_update step.1.2]
  rw [show t.1.heap .cell = (r.stateAt l).1.heap .cell from congrFun step.1.1.2 .cell]
  rfl

/-- With holders returning, a process in the main cohort gets its own grant. -/
theorem mainService {n : Nat} (hn : 2 ≤ n) {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)} (classes : ProcessTasks P)
    {r : ClosedRun U} (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    {k : Nat} {i : Fin n} (inMain : pcAt (r.stateAt k) i = .main) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  by_contra denied
  have trying : At r k i = .trying :=
    (regionAligned_reachable (fair.1.reachable_at k) i).trans (congrArg PC.region inMain)
  have stays := waiting_persists fair.1 trying (fun l le h => denied ⟨l,le,h⟩)
  let S (l : Nat) := snapshot (r.stateAt l)
  have trace : ∀ l ≥ k, S (l+1) = S l ∨ LocalStep (S l) (S (l+1)) :=
    fun l _ => snapshot_next fair.1 l
  have grants : ∀ m ≥ k, ∃ l ≥ m, IsGrantStep (S l) (S (l+1)) := by
    intro m le
    obtain ⟨l,ml,grant⟩ :=
      grants_during_persistent_try (executive_solves n) classes fair returns stays m le
    exact ⟨l,ml,snapshot_grant fair.1 grant⟩
  have reach : ∀ l ≥ k, LocalSteps (initLocalConfig n) (S l) :=
    fun l _ => snapshot_path fair.1 l
  obtain ⟨l, le, recv⟩ :=
    main_eventually_enters_recvState_of_infinitely_many_grants hn S reach trace inMain grants
  obtain ⟨q, lq, output⟩ := receiverService hn fair.1 (processFair_of_partition classes fair.2) recv
  exact denied ⟨q, le.trans lq, output⟩

end DistributedAlgorithms.MutualExclusion.ExecutiveME

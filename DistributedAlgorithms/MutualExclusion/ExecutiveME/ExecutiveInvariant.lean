import DistributedAlgorithms.MutualExclusion.ExecutiveME.Phase

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

/-!
# Executive Population and Protected-Mass Invariant (`ExecutiveME`)

Derives the executive population invariant for `ExecutiveME` (`2 ≤ n`):
1. **Core Disjointness and Arithmetic Bound**: at any non-idle count cell `.count c`
   with an entrant in `.enter`, `Phase` supplies a distinct owner or receiver, leaving
   at most `n - 2` slots for buffer/restore, main, and asleep processes. Combining the
   three compiled accounting projections with an active executive carrying at least
   `half n` protected mass forces `c.val < half n` (and for `n = 2`, forces
   `c.val < half 2` unconditionally).
2. **Protected-Mass Preservation**: every active executive (`.execWork`, `.execWaitStop`,
   `.execOwnFree`, `.supWaitAckWake`, or `0 < sleepers`) maintains at least `half n` of
   PC-conditional protected mass across all `LocalSteps` from `initLocalConfig n`.
3. **In-Flight `STOP` Poster**: whenever `s.cell = .msg .sleep`, some process is in
   `.execWaitStop` or `.execOwnFree` across all `LocalSteps` from `initLocalConfig n`.
4. **At-Most-One Active Executive**: combining (1) and (2) rules out any wrap while an
   executive is already active; since no other transition creates an active executive,
   at most one active executive exists along every reachable execution (`2 ≤ n`).
-/

/-! ### Private Arithmetic and Accounting Helpers -/

private theorem fin_single_le_sum {n : Nat} (g : Fin n → Nat) (i : Fin n) :
    g i ≤ ∑ j : Fin n, g j :=
  Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem globalBal_buf_zero {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : globalBal f cell = 0) : (globalBal f cell).buf = 0 := by
  rw [h]; rfl

private theorem globalBal_main_zero {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : globalBal f cell = 0) : (globalBal f cell).main = 0 := by
  rw [h]; rfl

private theorem globalBal_sleep_zero {n : Nat} {f : Fin n → ProcState} {cell : CellVal n}
    (h : globalBal f cell = 0) : (globalBal f cell).sleep = 0 := by
  rw [h]; rfl

private theorem cellStopCredit_le_cellBufCredit {n : Nat} (cell : CellVal n) :
    cellStopCredit cell ≤ cellBufCredit cell := by
  cases cell with
  | idle =>
      change 0 ≤ cellBufCredit (.idle : CellVal n)
      exact Nat.zero_le _
  | count c =>
      change 0 ≤ cellBufCredit (.count c)
      exact Nat.zero_le _
  | msg m =>
      by_cases hm : m = .sleep
      · subst hm
        have h1 : cellStopCredit (.msg .sleep : CellVal n) = 1 := rfl
        have h2 : cellBufCredit (.msg .sleep : CellVal n) = 1 := rfl
        omega
      · have hne : (CellVal.msg m : CellVal n) ≠ .msg .sleep := by
          intro h; injection h with h'; exact hm h'
        rw [cellStopCredit_eq_zero_of_ne_sleep hne]
        exact Nat.zero_le _

/-! ### General Disjoint-Mode Cardinality Lemma -/

/-- General cardinality bound for three pairwise disjoint Boolean modes on `Fin n`
that exclude two distinct process slots `i ≠ u`. -/
theorem disjoint_three_filters_add_two_le {n : Nat}
    (P Q R : Fin n → Bool) {i u : Fin n}
    (hPQ : ∀ j, P j = true → Q j = true → False)
    (hPR : ∀ j, P j = true → R j = true → False)
    (hQR : ∀ j, Q j = true → R j = true → False)
    (hiP : P i = false) (hiQ : Q i = false) (hiR : R i = false)
    (huP : P u = false) (huQ : Q u = false) (huR : R u = false)
    (hiu : i ≠ u) :
    (Finset.univ.filter (fun j => P j = true)).card
      + (Finset.univ.filter (fun j => Q j = true)).card
      + (Finset.univ.filter (fun j => R j = true)).card
      + 2 ≤ n := by
  let sP := Finset.univ.filter (fun j : Fin n => P j = true)
  let sQ := Finset.univ.filter (fun j : Fin n => Q j = true)
  let sR := Finset.univ.filter (fun j : Fin n => R j = true)
  let sE : Finset (Fin n) := {i, u}
  have hdPQ : Disjoint sP sQ := Finset.disjoint_left.mpr fun j hjP hjQ => by
    simp only [sP, sQ, Finset.mem_filter] at hjP hjQ
    exact hPQ j hjP.2 hjQ.2
  have hdPQR : Disjoint (sP ∪ sQ) sR := Finset.disjoint_left.mpr fun j hjPQ hjR => by
    simp only [sP, sQ, sR, Finset.mem_union, Finset.mem_filter] at hjPQ hjR
    rcases hjPQ with hjP | hjQ
    · exact hPR j hjP.2 hjR.2
    · exact hQR j hjQ.2 hjR.2
  have hdPQRE : Disjoint (sP ∪ sQ ∪ sR) sE := Finset.disjoint_left.mpr fun j hj1 hj2 => by
    simp only [sP, sQ, sR, sE, Finset.mem_union, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
    rcases hj2 with rfl | rfl
    · rcases hj1 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
      · rw [hiP] at h; cases h
      · rw [hiQ] at h; cases h
      · rw [hiR] at h; cases h
    · rcases hj1 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
      · rw [huP] at h; cases h
      · rw [huQ] at h; cases h
      · rw [huR] at h; cases h
  have hcardE : sE.card = 2 := Finset.card_pair hiu
  have hcardU : (sP ∪ sQ ∪ sR ∪ sE).card = sP.card + sQ.card + sR.card + 2 := by
    rw [Finset.card_union_of_disjoint hdPQRE,
        Finset.card_union_of_disjoint hdPQR,
        Finset.card_union_of_disjoint hdPQ,
        hcardE]
  have hle : (sP ∪ sQ ∪ sR ∪ sE).card ≤ n := by
    calc
      (sP ∪ sQ ∪ sR ∪ sE).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin n) := Finset.card_univ
      _ = n := Fintype.card_fin n
  change sP.card + sQ.card + sR.card + 2 ≤ n
  rw [← hcardU]
  exact hle

/-- The buffer/restore, main, and asleep sets are pairwise disjoint and disjoint from
both an entrant in `.enter` and an owner or receiver. -/
theorem protected_card_add_two_le {n : Nat} (f : Fin n → ProcState) {i u : Fin n}
    (hi : (f i).pc = .enter)
    (hu : (f u).pc.isOwner = true ∨ (f u).pc = .recvState) :
    bufProcCount f + mainProcCount f + asleepProcCount f + 2 ≤ n := by
  apply disjoint_three_filters_add_two_le
    (fun j => (f j).pc.inBuffer)
    (fun j => (f j).pc.inMain)
    (fun j => (f j).pc.inAsleep)
    (i := i) (u := u)
  · intro j h1 h2
    have hm := (PC.inMain_eq_true_iff _).mp h2
    rcases (PC.inBuffer_eq_true_iff _).mp h1 with hb | ⟨m, hb⟩
    · rw [hm] at hb; cases hb
    · rw [hm] at hb; cases hb
  · intro j h1 h2
    have ha := (PC.inAsleep_eq_true_iff _).mp h2
    rcases (PC.inBuffer_eq_true_iff _).mp h1 with hb | ⟨m, hb⟩
    · rw [ha] at hb; cases hb
    · rw [ha] at hb; cases hb
  · intro j h1 h2
    have hm := (PC.inMain_eq_true_iff _).mp h1
    have ha := (PC.inAsleep_eq_true_iff _).mp h2
    rw [hm] at ha; cases ha
  · cases h : (f i).pc.inBuffer with
    | false => rfl
    | true =>
        rcases (PC.inBuffer_eq_true_iff _).mp h with hb | ⟨m, hb⟩
        · rw [hi] at hb; cases hb
        · rw [hi] at hb; cases hb
  · cases h : (f i).pc.inMain with
    | false => rfl
    | true =>
        have hm := (PC.inMain_eq_true_iff _).mp h
        rw [hi] at hm; cases hm
  · cases h : (f i).pc.inAsleep with
    | false => rfl
    | true =>
        have ha := (PC.inAsleep_eq_true_iff _).mp h
        rw [hi] at ha; cases ha
  · cases h : (f u).pc.inBuffer with
    | false => rfl
    | true =>
        rcases (PC.inBuffer_eq_true_iff _).mp h with hb | ⟨m, hb⟩
        · rcases hu with ho | hr
          · rw [hb] at ho; cases ho
          · rw [hb] at hr; cases hr
        · rcases hu with ho | hr
          · rw [hb] at ho; cases ho
          · rw [hb] at hr; cases hr
  · cases h : (f u).pc.inMain with
    | false => rfl
    | true =>
        have hm := (PC.inMain_eq_true_iff _).mp h
        rcases hu with ho | hr
        · rw [hm] at ho; cases ho
        · rw [hm] at hr; cases hr
  · cases h : (f u).pc.inAsleep with
    | false => rfl
    | true =>
        have ha := (PC.inAsleep_eq_true_iff _).mp h
        rcases hu with ho | hr
        · rw [ha] at ho; cases ho
        · rw [ha] at hr; cases hr
  · intro heq
    subst heq
    rcases hu with ho | hr
    · rw [hi] at ho; cases ho
    · rw [hi] at hr; cases hr

/-- At any non-idle cell, `Phase` guarantees either a unique owner or a unique receiver. -/
theorem Phase.exists_owner_or_receiver_of_ne_idle {n : Nat} {s : LocalConfig n}
    (hp : Phase s) (hne : s.cell ≠ .idle) :
    ∃ u : Fin n, (s.proc u).pc.isOwner = true ∨ (s.proc u).pc = .recvState := by
  cases hp with
  | idle hcell _ _ _ => exact absurd hcell hne
  | owned o hown _ => exact ⟨o, Or.inl hown.1⟩
  | handoff r _ hrecv _ => exact ⟨r, Or.inr hrecv.1⟩

/-! ### Live Wake/AckWake Credit and Conservation Lower Bounds -/

/-- Live `.wake` credit present either in the shared cell or carried by a process. -/
def liveWake {n : Nat} (s : LocalConfig n) : Nat :=
  (∑ i : Fin n, procWakeMsgCredit (s.proc i)) + cellWakeCredit s.cell

/-- Live main-queue message credit (including `.ackWake`) present either in the
shared cell or carried by a process. -/
def liveAckWake {n : Nat} (s : LocalConfig n) : Nat :=
  (∑ i : Fin n, procMainMsgCredit (s.proc i)) + cellMainCredit s.cell

/-- Combined conservation lower bound on a count cell `.count c`:
`bufProcCount + mainProcCount + asleepProcCount` dominates `c.val`, total debt,
total sleepers, total main count, and live wake/ackWake credits. -/
theorem protected_count_ge_on_count {n : Nat} {s : LocalConfig n} {c : Fin (half n + 1)}
    (hbal : globalBal s.proc s.cell = 0)
    (hcell : s.cell = .count c) :
    c.val
      + (∑ i : Fin n, (s.proc i).debt)
      + (∑ i : Fin n, (s.proc i).sleepers)
      + (∑ i : Fin n, (s.proc i).main)
      + liveWake s
      + liveAckWake s
      ≤ bufProcCount s.proc + mainProcCount s.proc + asleepProcCount s.proc := by
  have hb := buf_card_eq_of_globalBal_zero (globalBal_buf_zero hbal)
  have hm := main_card_eq_of_globalBal_zero (globalBal_main_zero hbal)
  have ha := asleep_card_eq_of_globalBal_zero (globalBal_sleep_zero hbal)
  have hcbuf : cellBufCredit s.cell = c.val := by rw [hcell]; rfl
  have hcstop : cellStopCredit s.cell = 0 := by rw [hcell]; rfl
  unfold liveWake liveAckWake
  omega

/-- Combined conservation lower bound for any cell value (`STOP` credit cancels
against `cellBufCredit`). -/
theorem protected_count_ge_general {n : Nat} {s : LocalConfig n}
    (hbal : globalBal s.proc s.cell = 0) :
    (∑ i : Fin n, (s.proc i).debt)
      + (∑ i : Fin n, (s.proc i).sleepers)
      + (∑ i : Fin n, (s.proc i).main)
      + liveWake s
      + liveAckWake s
      ≤ bufProcCount s.proc + mainProcCount s.proc + asleepProcCount s.proc := by
  have hb := buf_card_eq_of_globalBal_zero (globalBal_buf_zero hbal)
  have hm := main_card_eq_of_globalBal_zero (globalBal_main_zero hbal)
  have ha := asleep_card_eq_of_globalBal_zero (globalBal_sleep_zero hbal)
  have hstop : cellStopCredit s.cell ≤ cellBufCredit s.cell :=
    cellStopCredit_le_cellBufCredit s.cell
  unfold liveWake liveAckWake
  omega

private theorem procWakeMsgCredit_of_carrierTag_wake {p : ProcState}
    (hs : ProcShape p) (hcar : p.carrierTag = some .wake) :
    procWakeMsgCredit p = 1 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | restore m =>
      simp only [ProcState.carrierTag] at hcar
      injection hcar with hm
      subst hm
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, _, hheld⟩
      subst hheld
      rfl
  | execWaitStop =>
      simp only [ProcState.carrierTag] at hcar
      subst hcar
      rfl
  | _ =>
      simp only [ProcState.carrierTag] at hcar
      cases hcar

private theorem procMainMsgCredit_of_carrierTag_ackWake {p : ProcState}
    (hs : ProcShape p) (hcar : p.carrierTag = some .ackWake) :
    procMainMsgCredit p = 1 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | restore m =>
      simp only [ProcState.carrierTag] at hcar
      injection hcar with hm
      subst hm
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, _, hheld⟩
      subst hheld
      rfl
  | execWaitStop =>
      simp only [ProcState.carrierTag] at hcar
      subst hcar
      rfl
  | _ =>
      simp only [ProcState.carrierTag] at hcar
      cases hcar

theorem liveWake_pos_of_activeTag_wake {n : Nat} {s : LocalConfig n}
    (hs : GlobalShape s.proc)
    (htag : ActiveTag s (some .wake)) :
    1 ≤ liveWake s := by
  rcases htag with ⟨_, ⟨hcell, _⟩ | ⟨_, k, hk, _⟩⟩
  · unfold liveWake
    rw [hcell]
    have hc : cellWakeCredit (.msg .wake : CellVal n) = 1 := rfl
    omega
  · unfold liveWake
    have hpk : procWakeMsgCredit (s.proc k) = 1 :=
      procWakeMsgCredit_of_carrierTag_wake (hs k) hk
    have hle := fin_single_le_sum (fun j : Fin n => procWakeMsgCredit (s.proc j)) k
    omega

theorem liveAckWake_pos_of_activeTag_ackWake {n : Nat} {s : LocalConfig n}
    (hs : GlobalShape s.proc)
    (htag : ActiveTag s (some .ackWake)) :
    1 ≤ liveAckWake s := by
  rcases htag with ⟨_, ⟨hcell, _⟩ | ⟨_, k, hk, _⟩⟩
  · unfold liveAckWake
    rw [hcell]
    have hc : cellMainCredit (.msg .ackWake : CellVal n) = 1 := rfl
    omega
  · unfold liveAckWake
    have hpk : procMainMsgCredit (s.proc k) = 1 :=
      procMainMsgCredit_of_carrierTag_ackWake (hs k) hk
    have hle := fin_single_le_sum (fun j : Fin n => procMainMsgCredit (s.proc j)) k
    omega

/-- Whenever process `e` is in `.supWaitAckWake`, `Phase` guarantees a live `.wake`
or `.ackWake` tag contributing at least `1` to `liveWake s + liveAckWake s`. -/
theorem liveWake_add_liveAckWake_pos_of_supWaitAckWake {n : Nat} {s : LocalConfig n}
    {e : Fin n}
    (hs : GlobalShape s.proc)
    (hp : Phase s)
    (he : (s.proc e).pc = .supWaitAckWake) :
    1 ≤ liveWake s + liveAckWake s := by
  cases hp with
  | idle _ hown _ _ =>
      have h := hown e
      rw [he] at h
      cases h
  | handoff _ hown _ _ =>
      have h := hown e
      rw [he] at h
      cases h
  | owned o hown hshape =>
      have heo : e = o := by
        by_contra hne
        have h := hown.2 e hne
        rw [he] at h
        cases h
      subst heo
      dsimp only [OwnerShape] at hshape
      rw [he] at hshape
      rcases hshape.1 with hw | ha
      · have h := liveWake_pos_of_activeTag_wake hs hw
        omega
      · have h := liveAckWake_pos_of_activeTag_ackWake hs ha
        omega

/-! ### Active Executive Predicate, Protected Mass, and Core Arithmetic Lemma -/

/-- A process is an active executive if it is in a sweep/free-claim mode
(`.execWork`, `.execWaitStop`, `.execOwnFree`), in the wake-ACK wait mode
(`.supWaitAckWake`), or owns positive private `sleepers`. -/
def isActiveExec (p : ProcState) : Prop :=
  p.pc = .execWork ∨ p.pc = .execWaitStop ∨ p.pc = .execOwnFree ∨
  p.pc = .supWaitAckWake ∨ 0 < p.sleepers

/-- PC-conditional protected mass carried by an active executive:
* sweep/free-claim modes: `debt + sleepers`;
* wake-ACK wait mode (`.supWaitAckWake`): `sleepers + main + 1`, where the `+ 1`
  is backed by the live `.wake`/`.ackWake` tag from `Phase`;
* exit-check mode (`.supCheck`): `sleepers + main`;
* ordinary registered/critical modes: `sleepers`. -/
def execLocalMass (p : ProcState) : Nat :=
  match p.pc with
  | .execWork | .execWaitStop | .execOwnFree => p.debt + p.sleepers
  | .supWaitAckWake => p.sleepers + p.main + 1
  | .supCheck => p.sleepers + p.main
  | _ => p.sleepers

theorem execLocalMass_le_global_credit {n : Nat} {s : LocalConfig n} {e : Fin n}
    (hs : GlobalShape s.proc) (hp : Phase s) :
    execLocalMass (s.proc e) ≤
      (∑ j : Fin n, (s.proc j).debt)
      + (∑ j : Fin n, (s.proc j).sleepers)
      + (∑ j : Fin n, (s.proc j).main)
      + liveWake s
      + liveAckWake s := by
  have hdebt := fin_single_le_sum (fun j : Fin n => (s.proc j).debt) e
  have hsleep := fin_single_le_sum (fun j : Fin n => (s.proc j).sleepers) e
  have hmain := fin_single_le_sum (fun j : Fin n => (s.proc j).main) e
  unfold execLocalMass
  cases he : (s.proc e).pc with
  | supWaitAckWake =>
      dsimp only
      have hlive := liveWake_add_liveAckWake_pos_of_supWaitAckWake hs hp he
      omega
  | _ =>
      dsimp only
      omega

/-- **Core Arithmetic Lemma**: if `s.cell = .count c`, some entrant `i` is at `.enter`,
and some process `e` carries at least `half n` of protected mass, then `c.val < half n`.
In particular, no process (not even `e` itself) can wrap at `.count c`. -/
theorem count_lt_half_of_activeExec {n : Nat} {s : LocalConfig n}
    {c : Fin (half n + 1)} {i e : Fin n}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (hcell : s.cell = .count c)
    (hi : (s.proc i).pc = .enter)
    (hmass : half n ≤ execLocalMass (s.proc e)) :
    c.val < half n := by
  have hne : s.cell ≠ .idle := by rw [hcell]; intro h; cases h
  obtain ⟨u, hu⟩ := hp.exists_owner_or_receiver_of_ne_idle hne
  have hcard : bufProcCount s.proc + mainProcCount s.proc + asleepProcCount s.proc + 2 ≤ n :=
    protected_card_add_two_le s.proc hi hu
  have hprot := protected_count_ge_on_count hbal hcell
  have hle := execLocalMass_le_global_credit (e := e) hs hp
  unfold half at hmass ⊢
  omega

/-- For `n = 2`, the same cardinality bound rules out any full count at `.enter`
without assuming an active executive. -/
theorem count_lt_half_of_n_eq_two {s : LocalConfig 2}
    {c : Fin (half 2 + 1)} {i : Fin 2}
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (hcell : s.cell = .count c)
    (hi : (s.proc i).pc = .enter) :
    c.val < half 2 := by
  have hne : s.cell ≠ .idle := by rw [hcell]; intro h; cases h
  obtain ⟨u, hu⟩ := hp.exists_owner_or_receiver_of_ne_idle hne
  have hcard : bufProcCount s.proc + mainProcCount s.proc + asleepProcCount s.proc + 2 ≤ 2 :=
    protected_card_add_two_le s.proc hi hu
  have hprot := protected_count_ge_on_count hbal hcell
  unfold half
  omega

/-! ### Protected-Mass Invariant (Local Preservation) -/

/-- Every active executive holds at least `half n` of protected mass. -/
def ExecMassInv {n : Nat} (f : Fin n → ProcState) : Prop :=
  ∀ i : Fin n, isActiveExec (f i) → half n ≤ execLocalMass (f i)

theorem execMassInv_initLocalConfig (n : Nat) :
    ExecMassInv (initLocalConfig n).proc := by
  intro i hi
  simp [initLocalConfig, initProc, isActiveExec] at hi

theorem execMass_portStep {n : Nat} {d : Direction}
    {a : match d with | .input => Request | .output => Reply}
    {p q : ProcState}
    (hmass : isActiveExec p → half n ≤ execLocalMass p)
    (hport : portStep (d := d) a p q)
    (hq : isActiveExec q) :
    half n ≤ execLocalMass q := by
  cases d with
  | input =>
      cases a with
      | tryEntry =>
          dsimp only [portStep] at hport
          rw [hport] at hq ⊢
          by_cases hrem : p.pc = .rem
          · rw [ite_eq_left hrem] at hq
            simp [isActiveExec] at hq
          · rw [ite_eq_right hrem] at hq ⊢
            exact hmass hq
      | release =>
          dsimp only [portStep] at hport
          rw [hport] at hq ⊢
          by_cases hic : p.pc = .inCrit
          · rw [ite_eq_left hic] at hq ⊢
            simp [isActiveExec] at hq
            have hp : half n ≤ execLocalMass p :=
              hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
            dsimp only [execLocalMass] at hp ⊢
            rw [hic] at hp
            dsimp only at hp
            omega
          · rw [ite_eq_right hic] at hq ⊢
            exact hmass hq
  | output =>
      cases a with
      | grant =>
          rcases hport with ⟨hpc, rfl⟩
          simp [isActiveExec] at hq
          have hp : half n ≤ execLocalMass p :=
            hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          dsimp only [execLocalMass] at hp ⊢
          rw [hpc] at hp
          dsimp only at hp
          exact hp
      | done =>
          rcases hport with ⟨_, rfl⟩
          simp [isActiveExec] at hq

theorem execMass_rmwStep {n : Nat} {p : ProcState} {cell : CellVal n}
    (hs : ProcShape p)
    (hmass : isActiveExec p → half n ≤ execLocalMass p)
    (hq : isActiveExec (rmwStep p cell).1) :
    half n ≤ execLocalMass (rmwStep p cell).1 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | rem | emitCrit | inCrit | emitRem =>
      exact hmass hq
  | enter =>
      cases cell with
      | idle =>
          dsimp only [rmwStep] at hq ⊢
          simp [isActiveExec] at hq
          exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hlt : c.val + 1 < half n + 1
          · rw [dite_eq_left hlt] at hq ⊢
            simp [isActiveExec] at hq
            exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          · rw [dite_eq_right hlt] at hq ⊢
            by_cases hwrap : sleepers = 0 ∧ 0 < half n
            · rw [ite_eq_left hwrap]
              dsimp only [execLocalMass]
              have hc := c.isLt
              omega
            · rw [ite_eq_right hwrap] at hq ⊢
              exact hmass hq
      | msg m =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hms : m = .sleep
          · rw [ite_eq_left hms] at hq ⊢
            by_cases hs0 : sleepers = 0
            · rw [ite_eq_left hs0] at hq
              simp [isActiveExec, hs0] at hq
            · rw [ite_eq_right hs0] at hq ⊢
              exact hmass hq
          · rw [ite_eq_right hms] at hq ⊢
            simp [isActiveExec] at hq
            exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
  | execWork =>
      have hp : half n ≤ debt + sleepers := hmass (Or.inl rfl)
      cases cell with
      | idle =>
          dsimp only [rmwStep] at hq ⊢
          cases held with
          | none =>
              dsimp only
              by_cases hd : debt > 0
              · rw [ite_eq_left hd]; dsimp only [execLocalMass]; omega
              · rw [ite_eq_right hd]; dsimp only [execLocalMass]; omega
          | some _ =>
              exact hp
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd]; dsimp only [execLocalMass]; omega
          · rw [ite_eq_right hd]
            cases held with
            | some _ => dsimp only [execLocalMass]; omega
            | none => dsimp only [execLocalMass]; omega
      | msg m =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hms : m = .sleep
          · rw [ite_eq_left hms]; exact hp
          · rw [ite_eq_right hms]
            cases held with
            | none =>
                dsimp only
                by_cases hd : debt > 0
                · rw [ite_eq_left hd]; dsimp only [execLocalMass]; omega
                · rw [ite_eq_right hd]; dsimp only [execLocalMass]; omega
            | some _ =>
                exact hp
  | execWaitStop =>
      have hp : half n ≤ debt + sleepers := hmass (Or.inr (Or.inl rfl))
      cases cell with
      | idle =>
          dsimp only [rmwStep] at hq ⊢
          cases held with
          | none =>
              dsimp only
              by_cases hd : debt > 0
              · rw [ite_eq_left hd]; dsimp only [execLocalMass]; omega
              · rw [ite_eq_right hd]; dsimp only [execLocalMass]; omega
          | some _ =>
              exact hp
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd]; dsimp only [execLocalMass]; omega
          · rw [ite_eq_right hd]
            cases held with
            | some _ => dsimp only [execLocalMass]; omega
            | none => dsimp only [execLocalMass]; omega
      | msg m =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hms : m = .sleep
          · rw [ite_eq_left hms]; exact hp
          · rw [ite_eq_right hms]
            cases held with
            | none =>
                dsimp only
                by_cases hd : debt > 0
                · rw [ite_eq_left hd]; dsimp only [execLocalMass]; omega
                · rw [ite_eq_right hd]; dsimp only [execLocalMass]; omega
            | some _ =>
                exact hp
  | execOwnFree =>
      have hp : half n ≤ debt + sleepers := hmass (Or.inr (Or.inr (Or.inl rfl)))
      cases cell with
      | idle => exact hp
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          cases held with
          | none =>
              dsimp only
              by_cases hd : debt + c.val > 0
              · rw [ite_eq_left hd]; dsimp only [execLocalMass]; omega
              · rw [ite_eq_right hd]; dsimp only [execLocalMass]; omega
          | some _ =>
              exact hp
      | msg _ => exact hp
  | asleep =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, hs0, _⟩
      cases cell with
      | msg mg =>
          cases mg with
          | wake => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact hmass hq
      | _ => exact hmass hq
  | restore m =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hc : c.val = 0
          · rw [ite_eq_left hc] at hq ⊢
            simp [isActiveExec] at hq
            exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          · rw [ite_eq_right hc] at hq ⊢
            exact hmass hq
      | msg mg =>
          cases mg with
          | sleep =>
              dsimp only [rmwStep] at hq ⊢
              by_cases hs0 : sleepers = 0
              · rw [ite_eq_left hs0] at hq
                simp [isActiveExec, hs0] at hq
              · rw [ite_eq_right hs0] at hq ⊢
                exact hmass hq
          | _ => exact hmass hq
      | idle => exact hmass hq
  | buf =>
      cases cell with
      | msg mg =>
          cases mg with
          | enterMain =>
              dsimp only [rmwStep] at hq ⊢
              simp [isActiveExec] at hq
              exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          | sleep =>
              dsimp only [rmwStep] at hq ⊢
              by_cases hs0 : sleepers = 0
              · rw [ite_eq_left hs0] at hq
                simp [isActiveExec, hs0] at hq
              · rw [ite_eq_right hs0] at hq ⊢
                exact hmass hq
          | _ => exact hmass hq
      | _ => exact hmass hq
  | main =>
      cases cell with
      | msg mg =>
          cases mg with
          | enterCrit =>
              dsimp only [rmwStep] at hq ⊢
              simp [isActiveExec] at hq
              exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          | _ => exact hmass hq
      | _ => exact hmass hq
  | recvState =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq ⊢
            simp [isActiveExec] at hq
            exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          · rw [ite_eq_right hc] at hq ⊢
            exact hmass hq
      | msg mg =>
          cases mg with
          | incMain | incBuf | handoffDone =>
              dsimp only [rmwStep] at hq ⊢
              simp [isActiveExec] at hq
              exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          | _ => exact hmass hq
      | idle => exact hmass hq
  | supCheck =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq ⊢
            simp [isActiveExec] at hq
            exact hmass (Or.inr (Or.inr (Or.inr (Or.inr hq))))
          · rw [ite_eq_right hc] at hq ⊢
            by_cases hsl : sleepers > 0
            · rw [ite_eq_left hsl]
              have hp : half n ≤ sleepers + main :=
                hmass (Or.inr (Or.inr (Or.inr (Or.inr hsl))))
              dsimp only [execLocalMass]
              omega
            · rw [ite_eq_right hsl] at hq
              have hs0 : sleepers = 0 := by omega
              by_cases hm : main > 0
              · rw [ite_eq_left hm] at hq
                simp [isActiveExec, hs0] at hq
              · rw [ite_eq_right hm] at hq
                by_cases hb : buf > 0
                · rw [ite_eq_left hb] at hq
                  simp [isActiveExec, hs0] at hq
                · rw [ite_eq_right hb] at hq
                  simp [isActiveExec, hs0] at hq
      | _ => exact hmass hq
  | supDrain =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, hs0, _⟩
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq
            by_cases hb : buf > 0
            · rw [ite_eq_left hb] at hq; simp [isActiveExec, hs0] at hq
            · rw [ite_eq_right hb] at hq; simp [isActiveExec, hs0] at hq
      | _ => exact hmass hq
  | supWaitAckWake =>
      have hp : half n ≤ sleepers + main + 1 :=
        hmass (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq ⊢
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc]; exact hp
          · rw [ite_eq_right hc]; exact hp
      | msg mg =>
          cases mg with
          | ackWake =>
              dsimp only [rmwStep, execLocalMass]
              omega
          | _ => exact hp
      | idle => exact hp
  | supWaitAckMain =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, hs0, _⟩
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; simp [isActiveExec, hs0] at hq
      | msg mg =>
          cases mg with
          | ackMain => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact hmass hq
      | idle => exact hmass hq
  | supWaitAckCrit =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, hs0, _⟩
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; simp [isActiveExec, hs0] at hq
      | msg mg =>
          cases mg with
          | ackCrit => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact hmass hq
      | idle => exact hmass hq
  | supSend =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, hs0, _⟩
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq
            by_cases hm : main > 0
            · rw [ite_eq_left hm] at hq; simp [isActiveExec, hs0] at hq
            · rw [ite_eq_right hm] at hq
              by_cases hb : buf > 0
              · rw [ite_eq_left hb] at hq; simp [isActiveExec, hs0] at hq
              · rw [ite_eq_right hb] at hq; simp [isActiveExec, hs0] at hq
      | _ => exact hmass hq
  | supWaitAckXfer =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, hs0, _⟩
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; simp [isActiveExec, hs0] at hq
      | msg mg =>
          cases mg with
          | ackXfer => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact hmass hq
      | idle => exact hmass hq

theorem execMassInv_localStep {n : Nat} {s t : LocalConfig n}
    (hs : GlobalShape s.proc)
    (hmass : ExecMassInv s.proc)
    (hstep : LocalStep s t) :
    ExecMassInv t.proc := by
  cases hstep with
  | port k d a s q hport =>
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [updateProc, ite_true] at hi ⊢
        exact execMass_portStep (hmass i) hport hi
      · simp only [updateProc, hik, ite_false] at hi ⊢
        exact hmass i hi
  | rmw k s q v hacc =>
      rcases hacc with ⟨_, hstepEq⟩
      have hqeq : q = (rmwStep (s.proc k) s.cell).1 := congrArg Prod.fst hstepEq
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [updateProc, ite_true, hqeq] at hi ⊢
        exact execMass_rmwStep (hs i) (hmass i) hi
      · simp only [updateProc, hik, ite_false] at hi ⊢
        exact hmass i hi

/-- Unconditional reachability of the executive protected-mass invariant. -/
theorem execMassInv_localSteps {n : Nat} {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) :
    ExecMassInv s.proc := by
  induction h with
  | refl => exact execMassInv_initLocalConfig n
  | tail hpre hstep ih =>
      exact execMassInv_localStep (globalShape_localSteps hpre) ih hstep

/-! ### In-Flight `STOP` Poster Invariant -/

/-- Any in-flight `STOP` (`.msg .sleep`) in the shared cell is backed by an active
sweep poster in `.execWaitStop` or `.execOwnFree`. -/
def StopHasPoster {n : Nat} (s : LocalConfig n) : Prop :=
  s.cell = .msg .sleep →
    ∃ e : Fin n, (s.proc e).pc = .execWaitStop ∨ (s.proc e).pc = .execOwnFree

theorem stopHasPoster_initLocalConfig (n : Nat) :
    StopHasPoster (initLocalConfig n) := by
  intro h
  cases h

theorem rmwStep_eq_sleep_poster {n : Nat} {p : ProcState} {cell : CellVal n}
    (hs : ProcShape p)
    (hns : cell ≠ .msg .sleep)
    (hv : (rmwStep p cell).2 = .msg .sleep) :
    (rmwStep p cell).1.pc = .execWaitStop ∨ (rmwStep p cell).1.pc = .execOwnFree := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | rem | emitCrit | inCrit | emitRem =>
      exact absurd hv hns
  | enter =>
      cases cell with
      | idle => simp [rmwStep] at hv
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hlt : c.val + 1 < half n + 1
          · rw [dite_eq_left hlt] at hv; simp at hv
          · rw [dite_eq_right hlt] at hv
            by_cases hwrap : sleepers = 0 ∧ 0 < half n
            · rw [ite_eq_left hwrap] at hv; simp at hv
            · rw [ite_eq_right hwrap] at hv; simp at hv
      | msg m =>
          have hm : m ≠ .sleep := fun h => hns (congrArg CellVal.msg h)
          dsimp only [rmwStep] at hv
          rw [ite_eq_right hm] at hv
          simp at hv
  | execWork =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, _, hheld⟩
      subst hheld
      cases cell with
      | idle =>
          dsimp only [rmwStep] at hv ⊢
          by_cases hd : debt > 0
          · rw [ite_eq_left hd]; exact Or.inr rfl
          · rw [ite_eq_right hd] at hv; simp at hv
      | count c =>
          dsimp only [rmwStep] at hv ⊢
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd]; exact Or.inl rfl
          · rw [ite_eq_right hd] at hv; simp at hv
      | msg m =>
          have hm : m ≠ .sleep := fun h => hns (congrArg CellVal.msg h)
          dsimp only [rmwStep] at hv ⊢
          rw [ite_eq_right hm] at hv ⊢
          by_cases hd : debt > 0
          · rw [ite_eq_left hd]; exact Or.inl rfl
          · rw [ite_eq_right hd] at hv; exact absurd hv hns
  | execWaitStop =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, hheld⟩
      cases cell with
      | idle =>
          dsimp only [rmwStep] at hv ⊢
          cases held with
          | none =>
              dsimp only at hv ⊢
              by_cases hd : debt > 0
              · rw [ite_eq_left hd]; exact Or.inr rfl
              · rw [ite_eq_right hd] at hv; simp at hv
          | some _ => simp at hv
      | count c =>
          dsimp only [rmwStep] at hv ⊢
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd]; exact Or.inl rfl
          · rw [ite_eq_right hd] at hv
            cases held with
            | none => simp at hv
            | some m =>
                dsimp only at hv
                injection hv with hm
                exact absurd (congrArg Option.some hm) hheld
      | msg m =>
          have hm : m ≠ .sleep := fun h => hns (congrArg CellVal.msg h)
          dsimp only [rmwStep] at hv ⊢
          rw [ite_eq_right hm] at hv ⊢
          cases held with
          | none =>
              dsimp only at hv ⊢
              by_cases hd : debt > 0
              · rw [ite_eq_left hd]; exact Or.inl rfl
              · rw [ite_eq_right hd] at hv; exact absurd hv hns
          | some _ => exact absurd hv hns
  | execOwnFree =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨_, _, hheld⟩
      subst hheld
      cases cell with
      | idle => simp [rmwStep] at hv
      | count c =>
          dsimp only [rmwStep] at hv ⊢
          by_cases hd : debt + c.val > 0
          · rw [ite_eq_left hd]; exact Or.inr rfl
          · rw [ite_eq_right hd] at hv; simp at hv
      | msg _ => exact absurd hv hns
  | asleep =>
      cases cell with
      | msg mg =>
          cases mg with
          | wake => simp [rmwStep] at hv
          | _ => exact absurd hv hns
      | _ => exact absurd hv hns
  | restore m =>
      dsimp only [ProcShape] at hs
      rcases hs with ⟨hm, _, _, _, _⟩
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val = 0
          · rw [ite_eq_left hc] at hv
            dsimp only at hv
            injection hv with h
            exact absurd h hm
          · rw [ite_eq_right hc] at hv; simp at hv
      | msg mg =>
          cases mg with
          | sleep => exact absurd rfl hns
          | _ => exact absurd hv hns
      | idle => simp [rmwStep] at hv
  | buf =>
      cases cell with
      | msg mg =>
          cases mg with
          | enterMain => simp [rmwStep] at hv
          | sleep => exact absurd rfl hns
          | _ => exact absurd hv hns
      | _ => exact absurd hv hns
  | main =>
      cases cell with
      | msg mg =>
          cases mg with
          | enterCrit => simp [rmwStep] at hv
          | _ => exact absurd hv hns
      | _ => exact absurd hv hns
  | recvState =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv; simp at hv
      | msg mg =>
          cases mg with
          | incMain | incBuf | handoffDone => simp [rmwStep] at hv
          | _ => exact absurd hv hns
      | idle => simp [rmwStep] at hv
  | supCheck =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv
            by_cases hsl : sleepers > 0
            · rw [ite_eq_left hsl] at hv; simp at hv
            · rw [ite_eq_right hsl] at hv
              by_cases hm : main > 0
              · rw [ite_eq_left hm] at hv; simp at hv
              · rw [ite_eq_right hm] at hv
                by_cases hb : buf > 0
                · rw [ite_eq_left hb] at hv; simp at hv
                · rw [ite_eq_right hb] at hv; simp at hv
      | _ => exact absurd hv hns
  | supDrain =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv
            by_cases hb : buf > 0
            · rw [ite_eq_left hb] at hv; simp at hv
            · rw [ite_eq_right hb] at hv; simp at hv
      | _ => exact absurd hv hns
  | supWaitAckWake =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv; simp at hv
      | msg mg =>
          cases mg with
          | ackWake => simp [rmwStep] at hv
          | _ => exact absurd hv hns
      | idle => simp [rmwStep] at hv
  | supWaitAckMain =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv; simp at hv
      | msg mg =>
          cases mg with
          | ackMain => simp [rmwStep] at hv
          | _ => exact absurd hv hns
      | idle => simp [rmwStep] at hv
  | supWaitAckCrit =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv; simp at hv
      | msg mg =>
          cases mg with
          | ackCrit => simp [rmwStep] at hv
          | _ => exact absurd hv hns
      | idle => simp [rmwStep] at hv
  | supSend =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv
            by_cases hm : main > 0
            · rw [ite_eq_left hm] at hv; simp at hv
            · rw [ite_eq_right hm] at hv
              by_cases hb : buf > 0
              · rw [ite_eq_left hb] at hv; simp at hv
              · rw [ite_eq_right hb] at hv; simp at hv
      | _ => exact absurd hv hns
  | supWaitAckXfer =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hv
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hv; simp at hv
          · rw [ite_eq_right hc] at hv; simp at hv
      | msg mg =>
          cases mg with
          | ackXfer => simp [rmwStep] at hv
          | _ => exact absurd hv hns
      | idle => simp [rmwStep] at hv

theorem stopHasPoster_localStep {n : Nat} {s t : LocalConfig n}
    (hs : GlobalShape s.proc)
    (hstop : StopHasPoster s)
    (hstep : LocalStep s t) :
    StopHasPoster t := by
  cases hstep with
  | port k d a s q hport =>
      intro hcell
      obtain ⟨e, he⟩ := hstop hcell
      refine ⟨e, ?_⟩
      by_cases hek : e = k
      · subst hek
        simp only [updateProc, ite_true]
        cases d with
        | input =>
            cases a with
            | tryEntry =>
                dsimp only [portStep] at hport
                rw [hport]
                have hne : (s.proc e).pc ≠ .rem := by
                  rcases he with h | h <;> rw [h] <;> intro hc <;> cases hc
                rw [ite_eq_right hne]
                exact he
            | release =>
                dsimp only [portStep] at hport
                rw [hport]
                have hne : (s.proc e).pc ≠ .inCrit := by
                  rcases he with h | h <;> rw [h] <;> intro hc <;> cases hc
                rw [ite_eq_right hne]
                exact he
        | output =>
            cases a with
            | grant =>
                rcases hport with ⟨hpc, _⟩
                rcases he with h | h <;> rw [h] at hpc <;> cases hpc
            | done =>
                rcases hport with ⟨hpc, _⟩
                rcases he with h | h <;> rw [h] at hpc <;> cases hpc
      · simp only [updateProc, hek, ite_false]
        exact he
  | rmw k s q v hacc =>
      rcases hacc with ⟨_, hstepEq⟩
      have hqeq : q = (rmwStep (s.proc k) s.cell).1 := congrArg Prod.fst hstepEq
      have hveq : v = (rmwStep (s.proc k) s.cell).2 := congrArg Prod.snd hstepEq
      intro hv
      by_cases hcell : s.cell = .msg .sleep
      · obtain ⟨e, he⟩ := hstop hcell
        refine ⟨e, ?_⟩
        by_cases hek : e = k
        · subst hek
          simp only [updateProc, ite_true, hqeq, hcell]
          rcases hpe : s.proc e with ⟨pc, buf, main, debt, sleepers, held⟩
          rw [hpe] at he
          dsimp only at he
          rcases he with rfl | rfl
          · simp only [rmwStep, ite_true]
            exact Or.inl trivial
          · exact Or.inr rfl
        · simp only [updateProc, hek, ite_false]
          exact he
      · rw [hveq] at hv
        refine ⟨k, ?_⟩
        simp only [updateProc, ite_true, hqeq]
        exact rmwStep_eq_sleep_poster (hs k) hcell hv

/-- Unconditional reachability of the in-flight `STOP` poster invariant. -/
theorem stopHasPoster_localSteps {n : Nat} {s : LocalConfig n}
    (h : LocalSteps (initLocalConfig n) s) :
    StopHasPoster s := by
  induction h with
  | refl => exact stopHasPoster_initLocalConfig n
  | tail hpre hstep ih =>
      exact stopHasPoster_localStep (globalShape_localSteps hpre) ih hstep

/-! ### Executive Population Uniqueness (`AtMostOneActiveExec`) -/

private theorem sleepers_eq_zero_of_not_isActiveExec {p : ProcState}
    (h : ¬ isActiveExec p) : p.sleepers = 0 := by
  by_contra hne
  exact h (Or.inr (Or.inr (Or.inr (Or.inr (Nat.pos_of_ne_zero hne)))))

/-- No port transition can mint a new active executive. -/
theorem not_isActiveExec_portStep {d : Direction}
    {a : match d with | .input => Request | .output => Reply}
    {p q : ProcState}
    (hnp : ¬ isActiveExec p)
    (hport : portStep (d := d) a p q) :
    ¬ isActiveExec q := by
  have hs0 : p.sleepers = 0 := sleepers_eq_zero_of_not_isActiveExec hnp
  cases d with
  | input =>
      cases a with
      | tryEntry =>
          dsimp only [portStep] at hport
          rw [hport]
          by_cases hrem : p.pc = .rem
          · rw [ite_eq_left hrem]; simp [isActiveExec]
          · rw [ite_eq_right hrem]; exact hnp
      | release =>
          dsimp only [portStep] at hport
          rw [hport]
          by_cases hic : p.pc = .inCrit
          · rw [ite_eq_left hic]; simp [isActiveExec, hs0]
          · rw [ite_eq_right hic]; exact hnp
  | output =>
      cases a with
      | grant =>
          rcases hport with ⟨_, rfl⟩
          simp [isActiveExec, hs0]
      | done =>
          rcases hport with ⟨_, rfl⟩
          simp [isActiveExec]

/-- The only RMW transition that turns a non-active process into an active executive
is a full-count wrap from `.enter` on `.count c` with `c.val = half n`. -/
theorem isActiveExec_rmwStep_of_not {n : Nat} {p : ProcState} {cell : CellVal n}
    (hnp : ¬ isActiveExec p)
    (hq : isActiveExec (rmwStep p cell).1) :
    p.pc = .enter ∧ ∃ c : Fin (half n + 1), cell = .count c ∧ c.val = half n := by
  have hs0 : p.sleepers = 0 := sleepers_eq_zero_of_not_isActiveExec hnp
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hs0
  cases pc with
  | execWork => exact absurd (Or.inl rfl) hnp
  | execWaitStop => exact absurd (Or.inr (Or.inl rfl)) hnp
  | execOwnFree => exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnp
  | supWaitAckWake => exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hnp
  | rem | emitCrit | inCrit | emitRem => exact absurd hq hnp
  | enter =>
      cases cell with
      | idle => simp [rmwStep, isActiveExec, hs0] at hq
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hlt : c.val + 1 < half n + 1
          · rw [dite_eq_left hlt] at hq; simp [isActiveExec, hs0] at hq
          · rw [dite_eq_right hlt] at hq
            by_cases hwrap : sleepers = 0 ∧ 0 < half n
            · exact ⟨rfl, c, rfl, by have := c.isLt; omega⟩
            · rw [ite_eq_right hwrap] at hq; exact absurd hq hnp
      | msg m =>
          dsimp only [rmwStep] at hq
          by_cases hms : m = .sleep
          · rw [ite_eq_left hms, ite_eq_left hs0] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hms] at hq; simp [isActiveExec, hs0] at hq
  | asleep =>
      cases cell with
      | msg mg =>
          cases mg with
          | wake => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | _ => exact absurd hq hnp
  | restore m =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val = 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; exact absurd hq hnp
      | msg mg =>
          cases mg with
          | sleep =>
              dsimp only [rmwStep] at hq
              rw [ite_eq_left hs0] at hq
              simp [isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | idle => exact absurd hq hnp
  | buf =>
      cases cell with
      | msg mg =>
          cases mg with
          | enterMain => simp [rmwStep, isActiveExec, hs0] at hq
          | sleep =>
              dsimp only [rmwStep] at hq
              rw [ite_eq_left hs0] at hq
              simp [isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | _ => exact absurd hq hnp
  | main =>
      cases cell with
      | msg mg =>
          cases mg with
          | enterCrit => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | _ => exact absurd hq hnp
  | recvState =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; exact absurd hq hnp
      | msg mg =>
          cases mg with
          | incMain | incBuf | handoffDone => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | idle => exact absurd hq hnp
  | supCheck =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq
            have hnsl : ¬ sleepers > 0 := by omega
            rw [ite_eq_right hnsl] at hq
            by_cases hm : main > 0
            · rw [ite_eq_left hm] at hq; simp [isActiveExec, hs0] at hq
            · rw [ite_eq_right hm] at hq
              by_cases hb : buf > 0
              · rw [ite_eq_left hb] at hq; simp [isActiveExec, hs0] at hq
              · rw [ite_eq_right hb] at hq; simp [isActiveExec, hs0] at hq
      | _ => exact absurd hq hnp
  | supDrain =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq
            by_cases hb : buf > 0
            · rw [ite_eq_left hb] at hq; simp [isActiveExec, hs0] at hq
            · rw [ite_eq_right hb] at hq; simp [isActiveExec, hs0] at hq
      | _ => exact absurd hq hnp
  | supWaitAckMain =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; exact absurd hq hnp
      | msg mg =>
          cases mg with
          | ackMain => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | idle => exact absurd hq hnp
  | supWaitAckCrit =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; exact absurd hq hnp
      | msg mg =>
          cases mg with
          | ackCrit => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | idle => exact absurd hq hnp
  | supSend =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq
            by_cases hm : main > 0
            · rw [ite_eq_left hm] at hq; simp [isActiveExec, hs0] at hq
            · rw [ite_eq_right hm] at hq
              by_cases hb : buf > 0
              · rw [ite_eq_left hb] at hq; simp [isActiveExec, hs0] at hq
              · rw [ite_eq_right hb] at hq; simp [isActiveExec, hs0] at hq
      | _ => exact absurd hq hnp
  | supWaitAckXfer =>
      cases cell with
      | count c =>
          dsimp only [rmwStep] at hq
          by_cases hc : c.val > 0
          · rw [ite_eq_left hc] at hq; simp [isActiveExec, hs0] at hq
          · rw [ite_eq_right hc] at hq; exact absurd hq hnp
      | msg mg =>
          cases mg with
          | ackXfer => simp [rmwStep, isActiveExec, hs0] at hq
          | _ => exact absurd hq hnp
      | idle => exact absurd hq hnp

/-- At most one process is an active executive in configuration `f`. -/
def AtMostOneActiveExec {n : Nat} (f : Fin n → ProcState) : Prop :=
  ∀ i j : Fin n, isActiveExec (f i) → isActiveExec (f j) → i = j

theorem atMostOneActiveExec_initLocalConfig (n : Nat) :
    AtMostOneActiveExec (initLocalConfig n).proc := by
  intro i _ hi _
  simp [initLocalConfig, initProc, isActiveExec] at hi

theorem atMostOneActiveExec_localStep {n : Nat} {s t : LocalConfig n}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (hmass : ExecMassInv s.proc)
    (huniq : AtMostOneActiveExec s.proc)
    (hstep : LocalStep s t) :
    AtMostOneActiveExec t.proc := by
  cases hstep with
  | port k d a s q hport =>
      intro i j hi hj
      have hi' : isActiveExec (s.proc i) := by
        by_cases hik : i = k
        · subst hik
          simp only [updateProc, ite_true] at hi
          by_contra hnp
          exact not_isActiveExec_portStep hnp hport hi
        · simp only [updateProc, hik, ite_false] at hi
          exact hi
      have hj' : isActiveExec (s.proc j) := by
        by_cases hjk : j = k
        · subst hjk
          simp only [updateProc, ite_true] at hj
          by_contra hnp
          exact not_isActiveExec_portStep hnp hport hj
        · simp only [updateProc, hjk, ite_false] at hj
          exact hj
      exact huniq i j hi' hj'
  | rmw k s q v hacc =>
      rcases hacc with ⟨_, hstepEq⟩
      have hqeq : q = (rmwStep (s.proc k) s.cell).1 := congrArg Prod.fst hstepEq
      intro i j hi hj
      by_cases hk : isActiveExec (s.proc k)
      · have hi' : isActiveExec (s.proc i) := by
          by_cases hik : i = k
          · subst hik; exact hk
          · simp only [updateProc, hik, ite_false] at hi
            exact hi
        have hj' : isActiveExec (s.proc j) := by
          by_cases hjk : j = k
          · subst hjk; exact hk
          · simp only [updateProc, hjk, ite_false] at hj
            exact hj
        exact huniq i j hi' hj'
      · by_cases hk' : isActiveExec q
        · rw [hqeq] at hk'
          obtain ⟨henter, c, hcell, hcval⟩ := isActiveExec_rmwStep_of_not hk hk'
          have hno : ∀ e : Fin n, ¬ isActiveExec (s.proc e) := by
            intro e he
            have hlt := count_lt_half_of_activeExec hs hbal hp hcell henter (hmass e he)
            omega
          have hik : i = k := by
            by_contra hne
            simp only [updateProc, hne, ite_false] at hi
            exact hno i hi
          have hjk : j = k := by
            by_contra hne
            simp only [updateProc, hne, ite_false] at hj
            exact hno j hj
          exact hik.trans hjk.symm
        · have hik : i ≠ k := by
            intro heq; subst heq
            simp only [updateProc, ite_true] at hi
            exact hk' hi
          have hjk : j ≠ k := by
            intro heq; subst heq
            simp only [updateProc, ite_true] at hj
            exact hk' hj
          simp only [updateProc, hik, ite_false] at hi
          simp only [updateProc, hjk, ite_false] at hj
          exact huniq i j hi hj

/-! ### Combined Executive Population Invariant and Reachability -/

/-- Complete executive population invariant for `ExecutiveME`:
* every active executive carries at least `half n` of protected mass;
* at most one active executive exists globally;
* any in-flight `STOP` (`.msg .sleep`) has a sweep poster in `.execWaitStop` or
  `.execOwnFree`. -/
structure ExecInv {n : Nat} (s : LocalConfig n) : Prop where
  mass : ExecMassInv s.proc
  unique : AtMostOneActiveExec s.proc
  stopPoster : StopHasPoster s

theorem execInv_initLocalConfig (n : Nat) :
    ExecInv (initLocalConfig n) where
  mass := execMassInv_initLocalConfig n
  unique := atMostOneActiveExec_initLocalConfig n
  stopPoster := stopHasPoster_initLocalConfig n

theorem execInv_localStep {n : Nat} {s t : LocalConfig n}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (he : ExecInv s)
    (hstep : LocalStep s t) :
    ExecInv t where
  mass := execMassInv_localStep hs he.mass hstep
  unique := atMostOneActiveExec_localStep hs hbal hp he.mass he.unique hstep
  stopPoster := stopHasPoster_localStep hs he.stopPoster hstep

/-- Reachability of `ExecInv` for `2 ≤ n` from any `Phase` reachability theorem. -/
theorem execInv_localSteps_of_phase {n : Nat} (hn : 2 ≤ n)
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    {s : LocalConfig n} (h : LocalSteps (initLocalConfig n) s) :
    ExecInv s := by
  induction h with
  | refl => exact execInv_initLocalConfig n
  | tail hpre hstep ih =>
      exact execInv_localStep
        (globalShape_localSteps hpre)
        (globalBal_localSteps hn hpre)
        (hphase _ hpre)
        ih
        hstep

/-! ### Population and No-Wrap Corollaries -/

theorem ExecInv.no_wrap_while_active {n : Nat} {s : LocalConfig n}
    {c : Fin (half n + 1)} {i e : Fin n}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (heInv : ExecInv s)
    (hcell : s.cell = .count c)
    (hi : (s.proc i).pc = .enter)
    (he : isActiveExec (s.proc e)) :
    c.val < half n :=
  count_lt_half_of_activeExec hs hbal hp hcell hi (heInv.mass e he)

theorem ExecInv.activeExec_mass_pos {n : Nat} (hn : 2 ≤ n) {s : LocalConfig n}
    {e : Fin n} (heInv : ExecInv s) (he : isActiveExec (s.proc e)) :
    0 < execLocalMass (s.proc e) := by
  have hpos := half_pos_of_two_le hn
  have hge := heInv.mass e he
  omega

theorem ExecInv.stop_poster_unique_active {n : Nat} {s : LocalConfig n}
    (heInv : ExecInv s) (hcell : s.cell = .msg .sleep) :
    ∃ e : Fin n,
      ((s.proc e).pc = .execWaitStop ∨ (s.proc e).pc = .execOwnFree) ∧
      ∀ j : Fin n, isActiveExec (s.proc j) → j = e := by
  obtain ⟨e, he⟩ := heInv.stopPoster hcell
  have hact : isActiveExec (s.proc e) := by
    rcases he with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  exact ⟨e, he, fun j hj => heInv.unique j e hj hact⟩

/-- For `n = 2`, no process can ever become an active executive. -/
theorem no_activeExec_localStep_n_eq_two {s t : LocalConfig 2}
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (hno : ∀ i : Fin 2, ¬ isActiveExec (s.proc i))
    (hstep : LocalStep s t) :
    ∀ i : Fin 2, ¬ isActiveExec (t.proc i) := by
  cases hstep with
  | port k d a s q hport =>
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [updateProc, ite_true] at hi
        exact not_isActiveExec_portStep (hno i) hport hi
      · simp only [updateProc, hik, ite_false] at hi
        exact hno i hi
  | rmw k s q v hacc =>
      rcases hacc with ⟨_, hstepEq⟩
      have hqeq : q = (rmwStep (s.proc k) s.cell).1 := congrArg Prod.fst hstepEq
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [updateProc, ite_true, hqeq] at hi
        obtain ⟨henter, c, hcell, hcval⟩ := isActiveExec_rmwStep_of_not (hno i) hi
        have hlt := count_lt_half_of_n_eq_two hbal hp hcell henter
        omega
      · simp only [updateProc, hik, ite_false] at hi
        exact hno i hi

theorem no_activeExec_localSteps_of_phase_n_eq_two
    (hphase : ∀ u : LocalConfig 2, LocalSteps (initLocalConfig 2) u → Phase u)
    {s : LocalConfig 2} (h : LocalSteps (initLocalConfig 2) s) :
    ∀ i : Fin 2, ¬ isActiveExec (s.proc i) := by
  induction h with
  | refl =>
      intro i hi
      simp [initLocalConfig, initProc, isActiveExec] at hi
  | tail hpre hstep ih =>
      exact no_activeExec_localStep_n_eq_two
        (globalBal_localSteps (by decide) hpre)
        (hphase _ hpre)
        ih
        hstep

end DistributedAlgorithms.MutualExclusion.ExecutiveME

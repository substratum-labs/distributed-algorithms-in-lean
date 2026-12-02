import DistributedAlgorithms.MutualExclusion.ExecutiveME.Quiet
import DistributedAlgorithms.MutualExclusion.ExecutiveME.PortSuffix

/-!
# Controlled Progress Move on Critical-Free `ExecutiveME` Snapshots

This module proves that every reachable local snapshot of `ExecutiveME` (with `2 ≤ n`)
that has at least one trying or exiting process and no process in `.inCrit` admits a
controlled progress move: either some process is ready to emit a port output
(`.emitCrit` / `.emitRem`), or some RMW-ready process executes a nontrivial atomic RMW
transition (`rmwStep st cell ≠ (st, cell)`).
-/

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

/-- A local configuration admits a controlled progress move if some process is ready
to emit `grant` (`.emitCrit`) or `done` (`.emitRem`), or some RMW-ready process
performs a state- or cell-changing atomic RMW step. -/
def HasControlledMove {n : Nat} (s : LocalConfig n) : Prop :=
  (∃ i : Fin n, (s.proc i).pc = .emitCrit ∨ (s.proc i).pc = .emitRem) ∨
  (∃ i : Fin n, (s.proc i).pc.rmwReady = true ∧
    rmwStep (s.proc i) s.cell ≠ (s.proc i, s.cell))

/-! ### Constructors for `HasControlledMove` -/

private theorem HasControlledMove.of_emitCrit {n : Nat} {s : LocalConfig n} (i : Fin n)
    (hi : (s.proc i).pc = .emitCrit) : HasControlledMove s :=
  Or.inl ⟨i, Or.inl hi⟩

private theorem HasControlledMove.of_emitRem {n : Nat} {s : LocalConfig n} (i : Fin n)
    (hi : (s.proc i).pc = .emitRem) : HasControlledMove s :=
  Or.inl ⟨i, Or.inr hi⟩

private theorem HasControlledMove.of_rmw_pc {n : Nat} {s : LocalConfig n} (i : Fin n)
    (hready : (s.proc i).pc.rmwReady = true)
    (hne : (rmwStep (s.proc i) s.cell).1.pc ≠ (s.proc i).pc) :
    HasControlledMove s :=
  Or.inr ⟨i, hready, fun h => hne (congrArg (fun x => x.1.pc) h)⟩

private theorem HasControlledMove.of_rmw_cell {n : Nat} {s : LocalConfig n} (i : Fin n)
    (hready : (s.proc i).pc.rmwReady = true)
    (hne : (rmwStep (s.proc i) s.cell).2 ≠ s.cell) :
    HasControlledMove s :=
  Or.inr ⟨i, hready, fun h => hne (congrArg Prod.snd h)⟩

private theorem HasControlledMove.of_rmw_buf_add {n : Nat} {s : LocalConfig n} (i : Fin n)
    (hready : (s.proc i).pc.rmwReady = true) {k : Nat} (hk : 0 < k)
    (hbuf : (rmwStep (s.proc i) s.cell).1.buf = (s.proc i).buf + k) :
    HasControlledMove s :=
  Or.inr ⟨i, hready, fun h => by
    have heq : (rmwStep (s.proc i) s.cell).1.buf = (s.proc i).buf :=
      congrArg (fun x => x.1.buf) h
    omega⟩

/-! ### Carrier-Tag, Count-Positivity, and Idle-Shape Helpers -/

private theorem carrierTag_ne_none_of_restore {p : ProcState} {m : Msg}
    (hshape : ProcShape p) (hpc : p.pc = .restore m) :
    p.carrierTag ≠ none := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hpc
  subst hpc
  dsimp only [ProcShape] at hshape
  rcases hshape with ⟨hm, hbuf, hmain, hdebt, hheld⟩
  subst hbuf; subst hmain; subst hdebt; subst hheld
  intro h
  simp [ProcState.carrierTag, hm] at h

private theorem held_eq_none_of_execWaitStop_carrierTag_none {p : ProcState}
    (hshape : ProcShape p) (hpc : p.pc = .execWaitStop)
    (hcar : p.carrierTag = none) :
    p.held = none := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hpc
  subst hpc
  dsimp only [ProcShape] at hshape
  rcases hshape with ⟨hbuf, hmain, hns⟩
  subst hbuf; subst hmain
  cases held with
  | none => rfl
  | some m =>
      have hm : m ≠ .sleep := fun h => hns (congrArg some h)
      simp [ProcState.carrierTag, hm] at hcar

private theorem carrier_pc_cases {p : ProcState} {m : Msg}
    (hshape : ProcShape p) (hcar : p.carrierTag = some m) :
    p.pc = .restore m ∨ (p.pc = .execWaitStop ∧ p.held = some m) := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  cases pc with
  | restore m' =>
      dsimp only [ProcShape] at hshape
      rcases hshape with ⟨hm', hbuf, hmain, hdebt, hheld⟩
      subst hbuf; subst hmain; subst hdebt; subst hheld
      simp [ProcState.carrierTag, hm'] at hcar
      subst hcar
      exact Or.inl rfl
  | execWaitStop =>
      dsimp only [ProcShape] at hshape
      rcases hshape with ⟨hbuf, hmain, hns⟩
      subst hbuf; subst hmain
      cases held with
      | none =>
          simp [ProcState.carrierTag] at hcar
      | some m' =>
          have hm' : m' ≠ .sleep := fun h => hns (congrArg some h)
          simp [ProcState.carrierTag, hm'] at hcar
          subst hcar
          exact Or.inr ⟨rfl, rfl⟩
  | rem | asleep | emitRem =>
      dsimp only [ProcShape] at hshape
      have hheld : held = none := hshape.2.2.2.2
      subst hheld
      simp [ProcState.carrierTag] at hcar
  | enter | execWork | buf | main | supDrain =>
      dsimp only [ProcShape] at hshape
      have hheld : held = none := hshape.2.2.2
      subst hheld
      simp [ProcState.carrierTag] at hcar
  | execOwnFree | supWaitAckMain | supWaitAckCrit | supSend | supWaitAckXfer =>
      dsimp only [ProcShape] at hshape
      have hheld : held = none := hshape.2.2
      subst hheld
      simp [ProcState.carrierTag] at hcar
  | recvState | emitCrit | inCrit | supCheck | supWaitAckWake =>
      dsimp only [ProcShape] at hshape
      have hheld : held = none := hshape.2
      subst hheld
      simp [ProcState.carrierTag] at hcar

private theorem bufProcCount_pos_of_buf {n : Nat} {f : Fin n → ProcState} {j : Fin n}
    (hj : (f j).pc = .buf) : 0 < bufProcCount f := by
  unfold bufProcCount
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (PC.inBuffer_eq_true_iff _).mpr (Or.inl hj)⟩⟩

private theorem mainProcCount_pos_of_main {n : Nat} {f : Fin n → ProcState} {j : Fin n}
    (hj : (f j).pc = .main) : 0 < mainProcCount f := by
  unfold mainProcCount
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (PC.inMain_eq_true_iff _).mpr hj⟩⟩

private theorem asleepProcCount_pos_of_asleep {n : Nat} {f : Fin n → ProcState} {j : Fin n}
    (hj : (f j).pc = .asleep) : 0 < asleepProcCount f := by
  unfold asleepProcCount
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (PC.inAsleep_eq_true_iff _).mpr hj⟩⟩

private theorem idle_ord_fields_zero {p : ProcState}
    (hsh : ProcShape p)
    (hpc : p.pc = .rem ∨ p.pc = .buf ∨ p.pc = .main ∨ p.pc = .asleep) :
    p.buf = 0 ∧ p.main = 0 ∧ p.debt = 0 ∧
    procBufMsgCredit p = 0 ∧ procMainMsgCredit p = 0 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hpc
  rcases hpc with rfl | rfl | rfl | rfl
  · dsimp only [ProcShape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, _, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [ProcShape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [ProcShape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [ProcShape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, _, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem idle_sleep_fields_zero {p : ProcState}
    (hsh : ProcShape p)
    (hpc : p.pc = .rem ∨ p.pc = .asleep) :
    p.sleepers = 0 ∧ procWakeMsgCredit p = 0 := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hpc
  rcases hpc with rfl | rfl
  · dsimp only [ProcShape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · dsimp only [ProcShape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-! ### Case 1: Physical `.idle` -/

private theorem hasControlledMove_of_idle {n : Nat} {s : LocalConfig n}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (hcell : s.cell = .idle)
    (hact : ∃ i : Fin n, (s.proc i).pc.region = .trying ∨ (s.proc i).pc.region = .exit) :
    HasControlledMove s := by
  obtain ⟨hnoOwn, hnoRecv, hnoCar⟩ := hp.of_cell_idle hcell
  by_cases hrem : ∃ j : Fin n, (s.proc j).pc = .emitRem
  · obtain ⟨j, hj⟩ := hrem
    exact HasControlledMove.of_emitRem j hj
  by_cases hent : ∃ j : Fin n, (s.proc j).pc = .enter
  · obtain ⟨j, hj⟩ := hent
    exact HasControlledMove.of_rmw_cell j (by simp [hj, PC.rmwReady])
      (by simp [rmwStep, hj, hcell])
  by_cases hwork : ∃ j : Fin n, (s.proc j).pc = .execWork
  · obtain ⟨j, hj⟩ := hwork
    have hsh : ProcShape (s.proc j) := hs j
    dsimp only [ProcShape] at hsh
    rw [hj] at hsh
    dsimp only at hsh
    have hheld : (s.proc j).held = none := hsh.2.2.2
    by_cases hd : (s.proc j).debt > 0
    · exact HasControlledMove.of_rmw_cell j (by simp [hj, PC.rmwReady])
        (by simp [rmwStep, hj, hcell, hheld, hd])
    · exact HasControlledMove.of_rmw_cell j (by simp [hj, PC.rmwReady])
        (by simp [rmwStep, hj, hcell, hheld, hd])
  by_cases hwait : ∃ j : Fin n, (s.proc j).pc = .execWaitStop
  · obtain ⟨j, hj⟩ := hwait
    have hheld : (s.proc j).held = none :=
      held_eq_none_of_execWaitStop_carrierTag_none (hs j) hj (hnoCar j)
    by_cases hd : (s.proc j).debt > 0
    · exact HasControlledMove.of_rmw_cell j (by simp [hj, PC.rmwReady])
        (by simp [rmwStep, hj, hcell, hheld, hd])
    · exact HasControlledMove.of_rmw_cell j (by simp [hj, PC.rmwReady])
        (by simp [rmwStep, hj, hcell, hheld, hd])
  have hpc4 : ∀ j : Fin n,
      (s.proc j).pc = .rem ∨ (s.proc j).pc = .buf ∨
      (s.proc j).pc = .main ∨ (s.proc j).pc = .asleep := by
    intro j
    cases hj : (s.proc j).pc with
    | rem => exact Or.inl rfl
    | buf => exact Or.inr (Or.inl rfl)
    | main => exact Or.inr (Or.inr (Or.inl rfl))
    | asleep => exact Or.inr (Or.inr (Or.inr rfl))
    | enter => exact False.elim (hent ⟨j, hj⟩)
    | execWork => exact False.elim (hwork ⟨j, hj⟩)
    | execWaitStop => exact False.elim (hwait ⟨j, hj⟩)
    | emitRem => exact False.elim (hrem ⟨j, hj⟩)
    | recvState =>
        have h := hnoRecv j
        rw [hj] at h
        cases h
    | restore m =>
        exact False.elim (carrierTag_ne_none_of_restore (hs j) hj (hnoCar j))
    | execOwnFree | emitCrit | inCrit | supCheck | supDrain
    | supWaitAckWake | supWaitAckMain | supWaitAckCrit
    | supSend | supWaitAckXfer =>
        have h := hnoOwn j
        simp [hj, PC.isOwner] at h
  have hbuf_eq : bufProcCount s.proc = 0 := by
    have hcard := buf_card_eq_of_globalBal_zero
      (by rw [hbal]; rfl : (globalBal s.proc s.cell).buf = 0)
    have h1 : Finset.sum Finset.univ (fun i : Fin n => (s.proc i).buf) = 0 :=
      Finset.sum_eq_zero (fun i _ => (idle_ord_fields_zero (hs i) (hpc4 i)).1)
    have h2 : Finset.sum Finset.univ (fun i : Fin n => (s.proc i).debt) = 0 :=
      Finset.sum_eq_zero (fun i _ => (idle_ord_fields_zero (hs i) (hpc4 i)).2.2.1)
    have h3 : Finset.sum Finset.univ (fun i : Fin n => procBufMsgCredit (s.proc i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => (idle_ord_fields_zero (hs i) (hpc4 i)).2.2.2.1)
    have h4 : cellBufCredit s.cell = 0 := by rw [hcell]; rfl
    omega
  have hmain_eq : mainProcCount s.proc = 0 := by
    have hcard := main_card_eq_of_globalBal_zero
      (by rw [hbal]; rfl : (globalBal s.proc s.cell).main = 0)
    have h1 : Finset.sum Finset.univ (fun i : Fin n => (s.proc i).main) = 0 :=
      Finset.sum_eq_zero (fun i _ => (idle_ord_fields_zero (hs i) (hpc4 i)).2.1)
    have h2 : Finset.sum Finset.univ (fun i : Fin n => procMainMsgCredit (s.proc i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => (idle_ord_fields_zero (hs i) (hpc4 i)).2.2.2.2)
    have h3 : cellMainCredit s.cell = 0 := by rw [hcell]; rfl
    omega
  have hpc2 : ∀ j : Fin n, (s.proc j).pc = .rem ∨ (s.proc j).pc = .asleep := by
    intro j
    rcases hpc4 j with hj | hj | hj | hj
    · exact Or.inl hj
    · have hpos := bufProcCount_pos_of_buf hj
      omega
    · have hpos := mainProcCount_pos_of_main hj
      omega
    · exact Or.inr hj
  have hasleep_eq : asleepProcCount s.proc = 0 := by
    have hcard := asleep_card_eq_of_globalBal_zero
      (by rw [hbal]; rfl : (globalBal s.proc s.cell).sleep = 0)
    have h1 : Finset.sum Finset.univ (fun i : Fin n => (s.proc i).sleepers) = 0 :=
      Finset.sum_eq_zero (fun i _ => (idle_sleep_fields_zero (hs i) (hpc2 i)).1)
    have h2 : Finset.sum Finset.univ (fun i : Fin n => procWakeMsgCredit (s.proc i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => (idle_sleep_fields_zero (hs i) (hpc2 i)).2)
    have h3 : cellStopCredit s.cell = 0 := by rw [hcell]; rfl
    have h4 : cellWakeCredit s.cell = 0 := by rw [hcell]; rfl
    omega
  obtain ⟨i, hi⟩ := hact
  rcases hpc2 i with hirem | hiasleep
  · rw [hirem] at hi
    rcases hi with h | h <;> cases h
  · have hpos := asleepProcCount_pos_of_asleep hiasleep
    omega

/-! ### Case 2: Physical `.count c` -/

private theorem hasControlledMove_of_count_zero_of_activeTag_some {n : Nat} {s : LocalConfig n}
    {c : Fin (half n + 1)} {m : Msg}
    (hs : GlobalShape s.proc)
    (hcell : s.cell = .count c) (hc : c.val = 0)
    (htag : ActiveTag s (some m)) :
    HasControlledMove s := by
  rcases htag.2 with ⟨hmsg, _⟩ | ⟨_, k, hk, _⟩
  · rw [hcell] at hmsg
    cases hmsg
  · rcases carrier_pc_cases (hs k) hk with hrest | ⟨hwait, hheld⟩
    · exact HasControlledMove.of_rmw_cell k (by simp [hrest, PC.rmwReady])
        (by simp [rmwStep, hrest, hcell, hc])
    · by_cases hd : (s.proc k).debt + c.val > 0
      · exact HasControlledMove.of_rmw_cell k (by simp [hwait, PC.rmwReady])
          (by simp [rmwStep, hwait, hcell, hd])
      · exact HasControlledMove.of_rmw_cell k (by simp [hwait, PC.rmwReady])
          (by simp [rmwStep, hwait, hcell, hd, hheld])

private theorem hasControlledMove_of_count {n : Nat} {s : LocalConfig n}
    {c : Fin (half n + 1)}
    (hs : GlobalShape s.proc)
    (hp : Phase s)
    (hcell : s.cell = .count c)
    (hnocrit : ∀ i : Fin n, (s.proc i).pc ≠ .inCrit) :
    HasControlledMove s := by
  cases hp with
  | idle hidle _ _ _ =>
      rw [hcell] at hidle
      cases hidle
  | handoff r _ hrecv htag =>
      by_cases hc : c.val > 0
      · exact HasControlledMove.of_rmw_buf_add r (by simp [hrecv.1, PC.rmwReady]) hc
          (by simp [rmwStep, hrecv.1, hcell, hc])
      · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) htag
  | owned o _ hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc with
      | rem | enter | execWork | execWaitStop | asleep
      | restore _ | buf | main | recvState | emitRem =>
          rw [hopc] at hshape
          exact False.elim hshape
      | emitCrit =>
          exact HasControlledMove.of_emitCrit o hopc
      | inCrit =>
          exact absurd hopc (hnocrit o)
      | execOwnFree =>
          have hsh : ProcShape (s.proc o) := hs o
          dsimp only [ProcShape] at hsh
          rw [hopc] at hsh
          dsimp only at hsh
          have hheld : (s.proc o).held = none := hsh.2.2
          by_cases hd : (s.proc o).debt + c.val > 0
          · exact HasControlledMove.of_rmw_cell o (by simp [hopc, PC.rmwReady])
              (by simp [rmwStep, hopc, hcell, hheld, hd])
          · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
              (by simp [rmwStep, hopc, hcell, hheld, hd])
      | supCheck =>
          by_cases hc : c.val > 0
          · exact HasControlledMove.of_rmw_buf_add o (by simp [hopc, PC.rmwReady]) hc
              (by simp [rmwStep, hopc, hcell, hc])
          · by_cases hsl : (s.proc o).sleepers > 0
            · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                (by simp [rmwStep, hopc, hcell, hc, hsl])
            · by_cases hmn : (s.proc o).main > 0
              · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                  (by simp [rmwStep, hopc, hcell, hc, hsl, hmn])
              · by_cases hbf : (s.proc o).buf > 0
                · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                    (by simp [rmwStep, hopc, hcell, hc, hsl, hmn, hbf])
                · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                    (by simp [rmwStep, hopc, hcell, hc, hsl, hmn, hbf])
      | supDrain =>
          by_cases hc : c.val > 0
          · exact HasControlledMove.of_rmw_buf_add o (by simp [hopc, PC.rmwReady]) hc
              (by simp [rmwStep, hopc, hcell, hc])
          · by_cases hbf : (s.proc o).buf > 0
            · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                (by simp [rmwStep, hopc, hcell, hc, hbf])
            · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                (by simp [rmwStep, hopc, hcell, hc, hbf])
      | supSend =>
          by_cases hc : c.val > 0
          · exact HasControlledMove.of_rmw_buf_add o (by simp [hopc, PC.rmwReady]) hc
              (by simp [rmwStep, hopc, hcell, hc])
          · by_cases hmn : (s.proc o).main > 0
            · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                (by simp [rmwStep, hopc, hcell, hc, hmn])
            · by_cases hbf : (s.proc o).buf > 0
              · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                  (by simp [rmwStep, hopc, hcell, hc, hmn, hbf])
              · exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
                  (by simp [rmwStep, hopc, hcell, hc, hmn, hbf])
      | supWaitAckWake =>
          rw [hopc] at hshape
          dsimp only at hshape
          by_cases hc : c.val > 0
          · exact HasControlledMove.of_rmw_buf_add o (by simp [hopc, PC.rmwReady]) hc
              (by simp [rmwStep, hopc, hcell, hc])
          · rcases hshape.1 with ht | ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
      | supWaitAckMain =>
          rw [hopc] at hshape
          dsimp only at hshape
          by_cases hc : c.val > 0
          · exact HasControlledMove.of_rmw_buf_add o (by simp [hopc, PC.rmwReady]) hc
              (by simp [rmwStep, hopc, hcell, hc])
          · rcases hshape.1 with ht | ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
      | supWaitAckCrit =>
          rw [hopc] at hshape
          dsimp only at hshape
          by_cases hc : c.val > 0
          · exact HasControlledMove.of_rmw_buf_add o (by simp [hopc, PC.rmwReady]) hc
              (by simp [rmwStep, hopc, hcell, hc])
          · rcases hshape with ⟨ht, _⟩ | ⟨ht, _⟩
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
      | supWaitAckXfer =>
          rw [hopc] at hshape
          dsimp only at hshape
          by_cases hc : c.val > 0
          · exact HasControlledMove.of_rmw_buf_add o (by simp [hopc, PC.rmwReady]) hc
              (by simp [rmwStep, hopc, hcell, hc])
          · rcases hshape.1 with ht | ht | ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht
            · exact hasControlledMove_of_count_zero_of_activeTag_some hs hcell (by omega) ht

/-! ### Case 3: Physical `.msg .sleep` (`STOP`) -/

private theorem hasControlledMove_of_sleep {n : Nat} {s : LocalConfig n}
    (hbal : globalBal s.proc s.cell = 0)
    (he : ExecInv s)
    (hcell : s.cell = .msg .sleep) :
    HasControlledMove s := by
  obtain ⟨e, hepc, heuniq⟩ := he.stop_poster_unique_active hcell
  have hbuf : (globalBal s.proc s.cell).buf = 0 := by rw [hbal]; rfl
  rw [hcell] at hbuf
  obtain ⟨j, hj⟩ := exists_inBuffer_of_cell_sleep hbuf
  have hjne : j ≠ e := by
    intro hje
    subst hje
    rcases hepc with he1 | he2 <;> rcases hj with hj1 | ⟨m, hj2⟩
    · rw [he1] at hj1; cases hj1
    · rw [he1] at hj2; cases hj2
    · rw [he2] at hj1; cases hj1
    · rw [he2] at hj2; cases hj2
  have hsl : (s.proc j).sleepers = 0 := by
    by_contra hnz
    have hpos : 0 < (s.proc j).sleepers := Nat.pos_of_ne_zero hnz
    have hact : isActiveExec (s.proc j) := Or.inr (Or.inr (Or.inr (Or.inr hpos)))
    exact hjne (heuniq j hact)
  rcases hj with hjb | ⟨m, hjr⟩
  · exact HasControlledMove.of_rmw_pc j (by simp [hjb, PC.rmwReady])
      (by simp [rmwStep, hjb, hcell, hsl])
  · exact HasControlledMove.of_rmw_pc j (by simp [hjr, PC.rmwReady])
      (by simp [rmwStep, hjr, hcell, hsl])

/-! ### Case 4: Physical Ordinary Messages (`.msg m`, `m ≠ .sleep`) -/

private theorem hasControlledMove_of_ord_msg {n : Nat} {s : LocalConfig n} {m : Msg}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (hcell : s.cell = .msg m)
    (hm : m ≠ .sleep) :
    HasControlledMove s := by
  cases hp with
  | idle hidle _ _ _ =>
      rw [hcell] at hidle
      cases hidle
  | handoff r _ hrecv htag =>
      have heq := (ActiveTag.cell_msg_eq htag hcell hm).1
      injection heq with hmeq
      subst hmeq
      exact HasControlledMove.of_rmw_pc r (by simp [hrecv.1, PC.rmwReady])
        (by simp [rmwStep, hrecv.1, hcell])
  | owned o _ hshape =>
      dsimp only [OwnerShape] at hshape
      cases hopc : (s.proc o).pc with
      | rem | enter | execWork | execWaitStop | asleep
      | restore _ | buf | main | recvState | emitRem =>
          rw [hopc] at hshape
          exact False.elim hshape
      | execOwnFree | emitCrit | inCrit | supCheck | supDrain | supSend =>
          rw [hopc] at hshape
          dsimp only at hshape
          have h := (ActiveTag.cell_msg_eq hshape.1 hcell hm).1
          cases h
      | supWaitAckWake =>
          rw [hopc] at hshape
          dsimp only at hshape
          rcases hshape.1 with ht | ht
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            have hsleep : (globalBal s.proc s.cell).sleep = 0 := by rw [hbal]; rfl
            rw [hcell] at hsleep
            obtain ⟨j, hj⟩ := exists_inAsleep_of_cell_wake hsleep
            exact HasControlledMove.of_rmw_pc j (by simp [hj, PC.rmwReady])
              (by simp [rmwStep, hj, hcell])
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
              (by simp [rmwStep, hopc, hcell])
      | supWaitAckMain =>
          rw [hopc] at hshape
          dsimp only at hshape
          rcases hshape.1 with ht | ht
          · obtain ⟨heq, hnoCar⟩ := ActiveTag.cell_msg_eq ht hcell hm
            injection heq with hmeq
            subst hmeq
            have hbuf : (globalBal s.proc s.cell).buf = 0 := by rw [hbal]; rfl
            rw [hcell] at hbuf
            obtain ⟨j, hj⟩ := exists_inBuffer_of_cell_enterMain hbuf
            rcases hj with hjb | ⟨m', hjr⟩
            · exact HasControlledMove.of_rmw_pc j (by simp [hjb, PC.rmwReady])
                (by simp [rmwStep, hjb, hcell])
            · exact False.elim (carrierTag_ne_none_of_restore (hs j) hjr (hnoCar j))
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
              (by simp [rmwStep, hopc, hcell])
      | supWaitAckCrit =>
          rw [hopc] at hshape
          dsimp only at hshape
          rcases hshape with ⟨ht, _⟩ | ⟨ht, _⟩
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            have hmain : (globalBal s.proc s.cell).main = 0 := by rw [hbal]; rfl
            rw [hcell] at hmain
            obtain ⟨j, hj⟩ := exists_inMain_of_cell_enterCrit hmain
            exact HasControlledMove.of_rmw_pc j (by simp [hj, PC.rmwReady])
              (by simp [rmwStep, hj, hcell])
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
              (by simp [rmwStep, hopc, hcell])
      | supWaitAckXfer =>
          rw [hopc] at hshape
          dsimp only at hshape
          obtain ⟨r, hrecv⟩ := hshape.2
          rcases hshape.1 with ht | ht | ht
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            exact HasControlledMove.of_rmw_cell r (by simp [hrecv.1, PC.rmwReady])
              (by simp [rmwStep, hrecv.1, hcell])
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            exact HasControlledMove.of_rmw_cell r (by simp [hrecv.1, PC.rmwReady])
              (by simp [rmwStep, hrecv.1, hcell])
          · have heq := (ActiveTag.cell_msg_eq ht hcell hm).1
            injection heq with hmeq
            subst hmeq
            exact HasControlledMove.of_rmw_pc o (by simp [hopc, PC.rmwReady])
              (by simp [rmwStep, hopc, hcell])

/-! ### Main Controlled-Move Theorems -/

/-- Abstract controlled-move theorem: under `GlobalShape`, exact `globalBal = 0`, `Phase`,
and `ExecInv`, any configuration with at least one trying or exiting process and no
critical holder admits a controlled progress move. -/
theorem hasControlledMove_of_invariants {n : Nat} {s : LocalConfig n}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (he : ExecInv s)
    (hact : ∃ i : Fin n, (s.proc i).pc.region = .trying ∨ (s.proc i).pc.region = .exit)
    (hnocrit : ∀ i : Fin n, (s.proc i).pc ≠ .inCrit) :
    HasControlledMove s := by
  cases hcell : s.cell with
  | idle =>
      exact hasControlledMove_of_idle hs hbal hp hcell hact
  | count c =>
      exact hasControlledMove_of_count hs hp hcell hnocrit
  | msg m =>
      by_cases hm : m = .sleep
      · subst hm
        exact hasControlledMove_of_sleep hbal he hcell
      · exact hasControlledMove_of_ord_msg hs hbal hp hcell hm

/-- Initialized reachability wrapper: any local snapshot reachable from
`initLocalConfig n` (`2 ≤ n`) with at least one trying/exiting process and no
critical holder admits a controlled progress move (parameterized by `Phase`
reachability, matching `execInv_localSteps_of_phase` and `closedRun_snapshot_stabilizes`). -/
theorem hasControlledMove_localSteps_of_phase {n : Nat} (hn : 2 ≤ n)
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    {s : LocalConfig n} (hreach : LocalSteps (initLocalConfig n) s)
    (hact : ∃ i : Fin n, (s.proc i).pc.region = .trying ∨ (s.proc i).pc.region = .exit)
    (hnocrit : ∀ i : Fin n, (s.proc i).pc ≠ .inCrit) :
    HasControlledMove s :=
  hasControlledMove_of_invariants
    (globalShape_localSteps hreach)
    (globalBal_localSteps hn hreach)
    (hphase s hreach)
    (execInv_localSteps_of_phase hn hphase hreach)
    hact hnocrit

/-- Closed-run snapshot wrapper: any snapshot along a closed execution of `machine n`
(`2 ≤ n`) with an active trying/exiting process and no `.inCrit` admits a controlled
progress move. -/
theorem hasControlledMove_closedRun_snapshot {n : Nat} (hn : 2 ≤ n)
    {U : Collection (signature n)} {r : ClosedRun U}
    (execution : r.IsExecution (closed (machine n) U))
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    (l : Nat)
    (hact : ∃ i : Fin n,
      ((snapshot (r.stateAt l)).proc i).pc.region = .trying ∨
      ((snapshot (r.stateAt l)).proc i).pc.region = .exit)
    (hnocrit : ∀ i : Fin n, ((snapshot (r.stateAt l)).proc i).pc ≠ .inCrit) :
    HasControlledMove (snapshot (r.stateAt l)) :=
  hasControlledMove_localSteps_of_phase hn hphase (snapshot_path execution l) hact hnocrit

/-- Combination with `closedRun_snapshot_stabilizes`: on a no-port suffix whose
snapshots remain critical-free with an active trying/exiting process, the local
snapshot stabilizes at a configuration that still admits a controlled progress move. -/
theorem exists_const_snapshot_hasControlledMove_of_noPortSuffix {n : Nat} (hn : 2 ≤ n)
    {U : Collection (signature n)} {r : ClosedRun U} {k : Nat}
    (execution : r.IsExecution (closed (machine n) U))
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    (hstep : ∀ m ≥ k, ∀ a t, r.events.get? m = some (a, t) →
      (closed (machine n) U).step (r.stateAt m) a t)
    (hnoport : NoPortSuffix r k)
    (hact : ∀ l ≥ k, ∃ i : Fin n,
      ((snapshot (r.stateAt l)).proc i).pc.region = .trying ∨
      ((snapshot (r.stateAt l)).proc i).pc.region = .exit)
    (hnocrit : ∀ l ≥ k, ∀ i : Fin n, ((snapshot (r.stateAt l)).proc i).pc ≠ .inCrit) :
    ∃ k₂ ≥ k,
      (∀ l ≥ k₂, snapshot (r.stateAt l) = snapshot (r.stateAt k₂)) ∧
      HasControlledMove (snapshot (r.stateAt k₂)) := by
  obtain ⟨k₂, hk₂, hconst⟩ := closedRun_snapshot_stabilizes hn execution hphase hstep hnoport
  exact ⟨k₂, hk₂, hconst,
    hasControlledMove_closedRun_snapshot hn execution hphase k₂ (hact k₂ hk₂) (hnocrit k₂ hk₂)⟩

end DistributedAlgorithms.MutualExclusion.ExecutiveME

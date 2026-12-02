import DistributedAlgorithms.MutualExclusion.ExecutiveME.ServiceStages
import DistributedAlgorithms.MutualExclusion.ExecutiveME.ExecutiveInvariant

namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

/-!
# Executive `STOP`-Sweep Termination

This module proves that an active executive currently in one of the sweeping control
modes (`.execWork`, `.execWaitStop`, or `.execOwnFree`) eventually leaves the sweep in
any weakly process-fair closed run for `2 ≤ n`, without requiring `HoldersReturn`.

At the first exit boundary, the executive either re-registers in `.enter` or directly
claims the critical section in `.emitCrit` (after owning an idle cell), with at least
`half n` committed sleepers. When it claims `.emitCrit` directly, the poststate has
physical count `0`, unique ownership by the executive, no receiver, no active/stored tag
(hence no `.restore` waiter), and zero local `buf`, `debt`, and `held` across all
processes.
-/

/-! ### Sweeping Modes and Structural Bundles -/

/-- Control modes in which an executive is actively performing its `STOP` sweep. -/
def PC.isSweeping (pc : PC) : Prop :=
  pc = .execWork ∨ pc = .execWaitStop ∨ pc = .execOwnFree

/-- Reachability invariants at a closed configuration `s` needed for sweep liveness. -/
structure SweepInv {n : Nat} {U : Collection (signature n)} (s : Config U) : Prop where
  shape : GlobalShape (snapshot s).proc
  bal   : globalBal (snapshot s).proc (snapshot s).cell = 0
  phase : Phase (snapshot s)
  exec  : ExecInv (snapshot s)

/-- Construct `SweepInv` from local-step reachability and a `Phase` reachability theorem. -/
theorem sweepInv_of_localSteps {n : Nat} {U : Collection (signature n)} (hn : 2 ≤ n)
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    {s : Config U} (h : LocalSteps (initLocalConfig n) (snapshot s)) :
    SweepInv s where
  shape := globalShape_localSteps h
  bal   := globalBal_localSteps hn h
  phase := hphase _ h
  exec  := execInv_localSteps_of_phase hn hphase h

/-- Step soundness of a `ClosedRun`: every recorded event is a closed-machine transition
advancing `r.stateAt`, and `r.stateAt` stutters past the end of a finite event stream. -/
structure ClosedRunSteps {n : Nat} {U : Collection (signature n)} (r : ClosedRun U) : Prop where
  step    : ∀ l a t, r.events.get? l = some (a, t) →
              (closed (machine n) U).step (r.stateAt l) a t ∧ r.stateAt (l + 1) = t
  stutter : ∀ l, r.events.get? l = none → r.stateAt (l + 1) = r.stateAt l

/-! ### Elementary Mode and Invariant Helpers -/

theorem PC.isSweeping.region_trying {pc : PC} (h : pc.isSweeping) :
    pc.region = .trying := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem PC.isSweeping.ne_emitCrit {pc : PC} (h : pc.isSweeping) :
    pc ≠ .emitCrit := by
  rcases h with rfl | rfl | rfl <;> intro hc <;> cases hc

theorem PC.isSweeping.rmwReady {pc : PC} (h : pc.isSweeping) :
    pc.rmwReady = true := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem PC.isSweeping.isActiveExec {p : ProcState} (h : p.pc.isSweeping) :
    isActiveExec p := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private theorem not_isSweeping_of_exit {pc : PC} (h : pc = .enter ∨ pc = .emitCrit) :
    ¬ pc.isSweeping := by
  rcases h with rfl | rfl <;> rintro (h | h | h) <;> cases h

private def PC.inBufOrRestore (pc : PC) : Prop :=
  pc = .buf ∨ ∃ m : Msg, pc = .restore m

private theorem PC.inBufOrRestore.region_trying {pc : PC} (h : pc.inBufOrRestore) :
    pc.region = .trying := by
  rcases h with rfl | ⟨_, rfl⟩ <;> rfl

private theorem PC.inBufOrRestore.ne_emitCrit {pc : PC} (h : pc.inBufOrRestore) :
    pc ≠ .emitCrit := by
  rcases h with rfl | ⟨_, rfl⟩ <;> intro hc <;> cases hc

private theorem PC.inBufOrRestore.rmwReady {pc : PC} (h : pc.inBufOrRestore) :
    pc.rmwReady = true := by
  rcases h with rfl | ⟨_, rfl⟩ <;> rfl

private theorem enabled_of_rmwReady {n : Nat} {U : Collection (signature n)}
    {s : Config U} {i : Fin n} (hr : (pcAt s i).rmwReady = true) :
    Enabled (machine n) U s i := by
  rw [enabled_iff_local]
  exact ⟨.access .cell .step, hr⟩

private theorem carrierTag_of_execWaitStop_held {p : ProcState} {m : Msg}
    (hpc : p.pc = .execWaitStop) (hheld : p.held = some m) (hns : m ≠ .sleep) :
    p.carrierTag = some m := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hpc hheld
  subst hpc
  subst hheld
  first
  | simp [ProcState.carrierTag]
  | simp [ProcState.carrierTag, hns]

private theorem carrierTag_of_restore {p : ProcState} {m : Msg}
    (hsh : ProcShape p) (hpc : p.pc = .restore m) :
    p.carrierTag = some m := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hpc
  subst hpc
  dsimp only [ProcShape] at hsh
  obtain ⟨hns, _, _, _, hheld⟩ := hsh
  subst hheld
  first
  | simp [ProcState.carrierTag]
  | simp [ProcState.carrierTag, hns]

private theorem not_isCountOrSleep_of_msg_ne_sleep {n : Nat} {m : Msg} (hm : m ≠ .sleep) :
    ¬ (CellVal.msg m : CellVal n).isCountOrSleep := by
  cases m <;> first
    | exact absurd rfl hm
    | (intro h; simp [CellVal.isCountOrSleep] at h)

private theorem closed_step_cell_or_rmw {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {a : Label (signature n)}
    (st : (closed (machine n) U).step s a t) :
    (snapshot t).cell = (snapshot s).cell ∨
      ∃ j : Fin n,
        (procAt t j, (snapshot t).cell) = rmwStep (procAt s j) (snapshot s).cell := by
  obtain ⟨j, op⟩ := a
  cases op with
  | port d b =>
      left
      first
      | exact st.1.1.2 .cell
      | exact congrFun st.1.1.2 .cell
      | exact st.1.1.2
      | exact (st.1.1.2 .cell).symm
      | exact (congrFun st.1.1.2 .cell).symm
      | exact st.1.1.2.symm
  | access x op' =>
      cases x
      cases op'
      exact Or.inr ⟨j, st.1.1.2.1.2⟩
  | internal op' => exact nomatch op'
  | user op' => exact nomatch op'

private theorem processOp_try_step_rmw {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (htry : (pcAt s i).region = .trying)
    (hne : pcAt s i ≠ .emitCrit)
    (hop : processOp op = true)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    (procAt t i, (snapshot t).cell) = rmwStep (procAt s i) (snapshot s).cell := by
  cases op with
  | port d b =>
      cases d with
      | input => simp [processOp] at hop
      | output =>
          have effect := st.1.1.1
          have notDone : pcAt s i ≠ .emitRem := fun h => by rw [h] at htry; cases htry
          change portStep (d := .output) b (procAt s i) (procAt t i) at effect
          cases b <;> simp [portStep, hne, notDone] at effect
  | access x op' =>
      cases x
      cases op'
      exact st.1.1.2.1.2
  | internal op' => exact nomatch op'
  | user op' => exact nomatch op'

/-! ### Single-Step Classification of a Sweeping Executive -/

/-- Exact RMW trichotomy for a sweeping executive `e`:
1. polling an in-flight `STOP` (`.msg .sleep`) is a no-op;
2. any non-final step posts `.msg .sleep`, stays in `isSweeping`, and increments `sleepers`;
3. any final step exits to `.enter` or directly to `.emitCrit` (writing `.count (finZero n)`),
   with `half n ≤ sleepers` and zero `buf`, `main`, `debt`, and `held`. -/
theorem sweep_rmw_trichotomy {n : Nat} {s : LocalConfig n} {e : Fin n}
    (hs : GlobalShape s.proc)
    (hp : Phase s)
    (he : ExecInv s)
    (hsweep : (s.proc e).pc.isSweeping) :
    let res := rmwStep (s.proc e) s.cell
    (s.cell = .msg .sleep ∧ res.1 = s.proc e ∧ res.2 = .msg .sleep) ∨
    (res.1.pc.isSweeping ∧ res.1.sleepers = (s.proc e).sleepers + 1 ∧ res.2 = .msg .sleep) ∨
    ((res.1.pc = .enter ∨ (res.1.pc = .emitCrit ∧ res.2 = .count (finZero n))) ∧
      half n ≤ res.1.sleepers ∧
      res.1.sleepers = (s.proc e).sleepers ∧
      res.1.buf = 0 ∧ res.1.main = 0 ∧ res.1.debt = 0 ∧ res.1.held = none) := by
  have hact : isActiveExec (s.proc e) := hsweep.isActiveExec
  have hmass : half n ≤ execLocalMass (s.proc e) := he.mass e hact
  have hsh : ProcShape (s.proc e) := hs e
  rcases hsweep with hpc | hpc | hpc
  · have hds : half n ≤ (s.proc e).debt + (s.proc e).sleepers := by
      simpa [execLocalMass, hpc] using hmass
    dsimp only [ProcShape] at hsh
    rw [hpc] at hsh
    obtain ⟨hbuf, hmain, _, hheld⟩ := hsh
    dsimp only
    cases hcell : s.cell with
    | idle =>
        by_cases hd : (s.proc e).debt > 0
        · have hrmw : rmwStep (n := n) (s.proc e) .idle =
              ({ s.proc e with pc := .execOwnFree, debt := (s.proc e).debt - 1,
                               sleepers := (s.proc e).sleepers + 1 }, .msg .sleep) := by
            simp only [rmwStep, hpc, hheld, ite_eq_left hd]
          rw [hrmw]
          exact Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), rfl, rfl⟩)
        · have hrmw : rmwStep (n := n) (s.proc e) .idle =
              ({ s.proc e with pc := .emitCrit, buf := 0, main := 0,
                               debt := 0, held := none }, .count (finZero n)) := by
            simp only [rmwStep, hpc, hheld, ite_eq_right hd]
          rw [hrmw]
          exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩)
    | count c =>
        by_cases hd : (s.proc e).debt + c.val > 0
        · have hrmw : rmwStep (n := n) (s.proc e) (.count c) =
              ({ s.proc e with pc := .execWaitStop, debt := (s.proc e).debt + c.val - 1,
                               sleepers := (s.proc e).sleepers + 1 }, .msg .sleep) := by
            simp only [rmwStep, hpc, ite_eq_left hd]
          rw [hrmw]
          exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl⟩)
        · have hrmw : rmwStep (n := n) (s.proc e) (.count c) =
              ({ s.proc e with pc := .enter, debt := 0, held := none },
               .count (finZero n)) := by
            simp only [rmwStep, hpc, ite_eq_right hd, hheld]
          rw [hrmw]
          exact Or.inr (Or.inr ⟨Or.inl rfl, by dsimp only; omega, rfl, hbuf, hmain, rfl, rfl⟩)
    | msg m =>
        by_cases hm : m = .sleep
        · subst hm
          have hrmw : rmwStep (n := n) (s.proc e) (.msg .sleep) = (s.proc e, .msg .sleep) := by
            simp [rmwStep, hpc]
          rw [hrmw]
          exact Or.inl ⟨rfl, rfl, rfl⟩
        · by_cases hd : (s.proc e).debt > 0
          · have hrmw : rmwStep (n := n) (s.proc e) (.msg m) =
                ({ s.proc e with pc := .execWaitStop, debt := (s.proc e).debt - 1,
                                 sleepers := (s.proc e).sleepers + 1, held := some m },
                 .msg .sleep) := by
              simp [rmwStep, hpc, ite_eq_right hm, hheld, ite_eq_left hd]
            rw [hrmw]
            exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl⟩)
          · have hrmw : rmwStep (n := n) (s.proc e) (.msg m) =
                ({ s.proc e with pc := .enter, debt := 0, held := none }, .msg m) := by
              simp [rmwStep, hpc, ite_eq_right hm, hheld, ite_eq_right hd]
            rw [hrmw]
            exact Or.inr (Or.inr ⟨Or.inl rfl, by dsimp only; omega, rfl, hbuf, hmain, rfl, rfl⟩)
  · have hds : half n ≤ (s.proc e).debt + (s.proc e).sleepers := by
      simpa [execLocalMass, hpc] using hmass
    dsimp only [ProcShape] at hsh
    rw [hpc] at hsh
    obtain ⟨hbuf, hmain, hheld_ns⟩ := hsh
    dsimp only
    cases hcell : s.cell with
    | idle =>
        have hheld : (s.proc e).held = none := by
          cases hh : (s.proc e).held with
          | none => rfl
          | some m =>
              have hns : m ≠ .sleep := fun hm => hheld_ns (by rw [hh, hm])
              have hcar := carrierTag_of_execWaitStop_held hpc hh hns
              have hnone := (hp.of_cell_idle hcell).2.2 e
              rw [hcar] at hnone
              cases hnone
        by_cases hd : (s.proc e).debt > 0
        · have hrmw : rmwStep (n := n) (s.proc e) .idle =
              ({ s.proc e with pc := .execOwnFree, debt := (s.proc e).debt - 1,
                               sleepers := (s.proc e).sleepers + 1 }, .msg .sleep) := by
            simp only [rmwStep, hpc, hheld, ite_eq_left hd]
          rw [hrmw]
          exact Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), rfl, rfl⟩)
        · have hrmw : rmwStep (n := n) (s.proc e) .idle =
              ({ s.proc e with pc := .emitCrit, buf := 0, main := 0,
                               debt := 0, held := none }, .count (finZero n)) := by
            simp only [rmwStep, hpc, hheld, ite_eq_right hd]
          rw [hrmw]
          exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩)
    | count c =>
        by_cases hd : (s.proc e).debt + c.val > 0
        · have hrmw : rmwStep (n := n) (s.proc e) (.count c) =
              ({ s.proc e with pc := .execWaitStop, debt := (s.proc e).debt + c.val - 1,
                               sleepers := (s.proc e).sleepers + 1 }, .msg .sleep) := by
            simp only [rmwStep, hpc, ite_eq_left hd]
          rw [hrmw]
          exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl⟩)
        · cases hh : (s.proc e).held with
          | none =>
              have hrmw : rmwStep (n := n) (s.proc e) (.count c) =
                  ({ s.proc e with pc := .enter, debt := 0, held := none },
                   .count (finZero n)) := by
                simp only [rmwStep, hpc, ite_eq_right hd, hh]
              rw [hrmw]
              exact Or.inr (Or.inr ⟨Or.inl rfl, by dsimp only; omega, rfl, hbuf, hmain, rfl, rfl⟩)
          | some m =>
              have hrmw : rmwStep (n := n) (s.proc e) (.count c) =
                  ({ s.proc e with pc := .enter, debt := 0, held := none }, .msg m) := by
                simp only [rmwStep, hpc, ite_eq_right hd, hh]
              rw [hrmw]
              exact Or.inr (Or.inr ⟨Or.inl rfl, by dsimp only; omega, rfl, hbuf, hmain, rfl, rfl⟩)
    | msg m =>
        by_cases hm : m = .sleep
        · subst hm
          have hrmw : rmwStep (n := n) (s.proc e) (.msg .sleep) = (s.proc e, .msg .sleep) := by
            simp [rmwStep, hpc]
          rw [hrmw]
          exact Or.inl ⟨rfl, rfl, rfl⟩
        · have hheld : (s.proc e).held = none := by
            cases hh : (s.proc e).held with
            | none => rfl
            | some m' =>
                have hns : m' ≠ .sleep := fun hm' => hheld_ns (by rw [hh, hm'])
                have hcar := carrierTag_of_execWaitStop_held hpc hh hns
                have hcs := (hp.carrier_no_cell_ord hcar).1
                rw [hcell] at hcs
                exact absurd hcs (not_isCountOrSleep_of_msg_ne_sleep hm)
          by_cases hd : (s.proc e).debt > 0
          · have hrmw : rmwStep (n := n) (s.proc e) (.msg m) =
                ({ s.proc e with pc := .execWaitStop, debt := (s.proc e).debt - 1,
                                 sleepers := (s.proc e).sleepers + 1, held := some m },
                 .msg .sleep) := by
              simp [rmwStep, hpc, ite_eq_right hm, hheld, ite_eq_left hd]
            rw [hrmw]
            exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl⟩)
          · have hrmw : rmwStep (n := n) (s.proc e) (.msg m) =
                ({ s.proc e with pc := .enter, debt := 0, held := none }, .msg m) := by
              simp [rmwStep, hpc, ite_eq_right hm, hheld, ite_eq_right hd]
            rw [hrmw]
            exact Or.inr (Or.inr ⟨Or.inl rfl, by dsimp only; omega, rfl, hbuf, hmain, rfl, rfl⟩)
  · have hds : half n ≤ (s.proc e).debt + (s.proc e).sleepers := by
      simpa [execLocalMass, hpc] using hmass
    dsimp only [ProcShape] at hsh
    rw [hpc] at hsh
    obtain ⟨_, _, hheld⟩ := hsh
    have hown_e : (s.proc e).pc.isOwner = true := by simp [hpc, PC.isOwner]
    have hcs : s.cell.isCountOrSleep := by
      cases hp with
      | idle _ hnoOwn _ _ =>
          have h := hnoOwn e
          rw [hown_e] at h
          cases h
      | handoff _ hnoOwn _ _ =>
          have h := hnoOwn e
          rw [hown_e] at h
          cases h
      | owned o hown hshape =>
          have hoe : o = e := by
            by_contra hne
            have h := hown.2 e (Ne.symm hne)
            rw [hown_e] at h
            cases h
          subst hoe
          dsimp only [OwnerShape] at hshape
          rw [hpc] at hshape
          exact hshape.1.1
    dsimp only
    cases hcell : s.cell with
    | idle =>
        have h := (hp.of_cell_idle hcell).1 e
        rw [hown_e] at h
        cases h
    | count c =>
        by_cases hd : (s.proc e).debt + c.val > 0
        · have hrmw : rmwStep (n := n) (s.proc e) (.count c) =
              ({ s.proc e with pc := .execOwnFree, debt := (s.proc e).debt + c.val - 1,
                               sleepers := (s.proc e).sleepers + 1 }, .msg .sleep) := by
            simp only [rmwStep, hpc, hheld, ite_eq_left hd]
          rw [hrmw]
          exact Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), rfl, rfl⟩)
        · have hrmw : rmwStep (n := n) (s.proc e) (.count c) =
              ({ s.proc e with pc := .emitCrit, buf := 0, main := 0,
                               debt := 0, held := none }, .count (finZero n)) := by
            simp only [rmwStep, hpc, hheld, ite_eq_right hd]
          rw [hrmw]
          exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩)
    | msg m =>
        by_cases hm : m = .sleep
        · subst hm
          have hrmw : rmwStep (n := n) (s.proc e) (.msg .sleep) = (s.proc e, .msg .sleep) := by
            simp [rmwStep, hpc]
          rw [hrmw]
          exact Or.inl ⟨rfl, rfl, rfl⟩
        · rw [hcell] at hcs
          exact absurd hcs (not_isCountOrSleep_of_msg_ne_sleep hm)

/-- Projection of `sweep_rmw_trichotomy` across an arbitrary closed step `s → t`. -/
theorem sweep_closed_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {a : Label (signature n)} {e : Fin n}
    (hs : SweepInv s)
    (hsweep : (pcAt s e).isSweeping)
    (st : (closed (machine n) U).step s a t) :
    procAt t e = procAt s e ∨
    ((pcAt t e).isSweeping ∧ (procAt t e).sleepers = (procAt s e).sleepers + 1 ∧
      (snapshot t).cell = .msg .sleep) ∨
    ((pcAt t e = .enter ∨ (pcAt t e = .emitCrit ∧ (snapshot t).cell = .count (finZero n))) ∧
      half n ≤ (procAt t e).sleepers ∧
      (procAt t e).buf = 0 ∧ (procAt t e).main = 0 ∧
      (procAt t e).debt = 0 ∧ (procAt t e).held = none) := by
  rcases pending_try_step hsweep.region_trying hsweep.ne_emitCrit st with hsame | hrmw
  · exact Or.inl hsame
  · have h1 : procAt t e = (rmwStep (procAt s e) (snapshot s).cell).1 :=
      congrArg Prod.fst hrmw
    have h2 : (snapshot t).cell = (rmwStep (procAt s e) (snapshot s).cell).2 :=
      congrArg Prod.snd hrmw
    rcases sweep_rmw_trichotomy hs.shape hs.phase hs.exec hsweep with
        ⟨_, hpe, _⟩ | ⟨hsw', hinc, hcell'⟩ | ⟨hexit, hhalf, _, hbuf, hmain, hdebt, hheld⟩
    · exact Or.inl (h1.trans hpe)
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · change (procAt t e).pc.isSweeping; rw [h1]; exact hsw'
      · rw [h1]; exact hinc
      · rw [h2]; exact hcell'
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)
      · rcases hexit with h | ⟨h, hc⟩
        · exact Or.inl (by change (procAt t e).pc = .enter; rw [h1]; exact h)
        · exact Or.inr ⟨by change (procAt t e).pc = .emitCrit; rw [h1]; exact h, h2.trans hc⟩
      · rw [h1]; exact hhalf
      · rw [h1]; exact hbuf
      · rw [h1]; exact hmain
      · rw [h1]; exact hdebt
      · rw [h1]; exact hheld

/-! ### Sleeper Bound and Bounded Monotone Stabilization -/

/-- Under sleep balance, any process's private `sleepers` count is bounded by `n + 1`. -/
theorem sleepers_le_succ_n {n : Nat} {s : LocalConfig n} {e : Fin n}
    (hbal : globalBal s.proc s.cell = 0) :
    (s.proc e).sleepers ≤ n + 1 := by
  have hsleep : (globalBal s.proc s.cell).sleep = 0 := by
    rw [hbal]
    rfl
  have hEq := asleep_card_eq_of_globalBal_zero hsleep
  have hle_sum : (s.proc e).sleepers ≤ ∑ i : Fin n, (s.proc i).sleepers :=
    Finset.single_le_sum (f := fun i : Fin n => (s.proc i).sleepers)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have ha : asleepProcCount s.proc ≤ n := by
    unfold asleepProcCount
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hc : cellStopCredit s.cell ≤ 1 := by
    cases s.cell with
    | idle => simp [cellStopCredit]
    | count _ => simp [cellStopCredit]
    | msg m => cases m <;> simp [cellStopCredit]
  omega

/-- Any bounded non-decreasing `Nat`-valued sequence from `k` onward eventually stabilizes. -/
private theorem nat_mono_bounded_stabilizes {f : Nat → Nat} {k B : Nat}
    (hmono : ∀ l ≥ k, f l ≤ f (l + 1))
    (hbound : ∀ l ≥ k, f l ≤ B) :
    ∃ k₀ ≥ k, ∀ l ≥ k₀, f l = f k₀ := by
  have hle : ∀ {a b}, k ≤ a → a ≤ b → f a ≤ f b := by
    intro a b hka hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m hm ih => exact Nat.le_trans ih (hmono m (Nat.le_trans hka hm))
  suffices h : ∀ d k', k ≤ k' → B - f k' ≤ d → ∃ k₀ ≥ k', ∀ l ≥ k₀, f l = f k₀ from
    h (B - f k) k (Nat.le_refl k) (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro k' hkk' hd
      refine ⟨k', Nat.le_refl k', ?_⟩
      intro l hk'l
      have h1 : f k' ≤ f l := hle hkk' hk'l
      have h2 : f l ≤ B := hbound l (Nat.le_trans hkk' hk'l)
      omega
  | succ d ih =>
      intro k' hkk' hd
      by_cases hstab : ∀ l ≥ k', f l = f k'
      · exact ⟨k', Nat.le_refl k', hstab⟩
      · have hex : ∃ l ≥ k', f l ≠ f k' := by
          by_contra hno
          apply hstab
          intro l hk'l
          by_contra hne
          exact hno ⟨l, hk'l, hne⟩
        obtain ⟨l, hk'l, hne⟩ := hex
        have hlt : f k' < f l := Nat.lt_of_le_of_ne (hle hkk' hk'l) (Ne.symm hne)
        have hb : f l ≤ B := hbound l (Nat.le_trans hkk' hk'l)
        obtain ⟨k₀, hlk₀, hconst⟩ := ih l (Nat.le_trans hkk' hk'l) (by omega)
        exact ⟨k₀, Nat.le_trans hk'l hlk₀, hconst⟩

/-- If `P` holds at `k` and fails at some `l ≥ k`, there is a first index `m ≥ k` where `P`
holds throughout `[k, m]` and fails at `m + 1`. -/
private theorem exists_first_exit {P : Nat → Prop} {k l : Nat}
    (hkl : k ≤ l) (hk : P k) (hl : ¬ P l) :
    ∃ m, k ≤ m ∧ m < l ∧ (∀ j, k ≤ j → j ≤ m → P j) ∧ ¬ P (m + 1) := by
  suffices ∀ d, ∀ l, l - k = d → k ≤ l → ¬ P l →
      ∃ m, k ≤ m ∧ m < l ∧ (∀ j, k ≤ j → j ≤ m → P j) ∧ ¬ P (m + 1) from
    this (l - k) l rfl hkl hl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro l hd hkl hl
      by_cases hlt : ∃ l', k ≤ l' ∧ l' < l ∧ ¬ P l'
      · obtain ⟨l', hkl', hl'l, hnl'⟩ := hlt
        obtain ⟨m, hkm, hml', hall, hnm⟩ := ih (l' - k) (by omega) l' rfl hkl' hnl'
        exact ⟨m, hkm, Nat.lt_trans hml' hl'l, hall, hnm⟩
      · have hpos : k < l := by
          rcases Nat.eq_or_lt_of_le hkl with rfl | h
          · exact absurd hk hl
          · exact h
        refine ⟨l - 1, by omega, by omega, ?_, ?_⟩
        · intro j hkj hjl
          by_contra hnj
          exact hlt ⟨j, hkj, by omega, hnj⟩
        · have heq : l - 1 + 1 = l := by omega
          rwa [heq]

/-! ### `STOP` Consumption and No Re-Publication on a Stable-Sleeper Tail -/

private theorem sleepers_zero_of_inBufOrRestore_at_stop {n : Nat} {s : LocalConfig n} {w : Fin n}
    (he : ExecInv s)
    (hcell : s.cell = .msg .sleep)
    (hw : (s.proc w).pc.inBufOrRestore) :
    (s.proc w).sleepers = 0 := by
  obtain ⟨e', he', huniq⟩ := he.stop_poster_unique_active hcell
  have hne : w ≠ e' := by
    intro hwe
    subst hwe
    rcases hw with hb | ⟨_, hr⟩ <;> rcases he' with h1 | h2
    · rw [hb] at h1; cases h1
    · rw [hb] at h2; cases h2
    · rw [hr] at h1; cases h1
    · rw [hr] at h2; cases h2
  by_contra hpos
  have hact : isActiveExec (s.proc w) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Nat.pos_of_ne_zero hpos))))
  exact hne (huniq w hact)

private theorem rmwStep_inBufOrRestore_sleep_ne {n : Nat} {p : ProcState}
    (hsh : ProcShape p) (hb : p.pc.inBufOrRestore) (hsleep : p.sleepers = 0) :
    (rmwStep p (.msg .sleep : CellVal n)).2 ≠ .msg .sleep := by
  rcases p with ⟨pc, buf, main, debt, sleepers, held⟩
  dsimp only at hb hsleep
  subst hsleep
  rcases hb with hpc | ⟨m, hpc⟩
  · subst hpc
    dsimp only [ProcShape] at hsh
    obtain ⟨hbuf, hmain, hdebt, hheld⟩ := hsh
    subst hbuf; subst hmain; subst hdebt; subst hheld
    simp [rmwStep]
  · subst hpc
    dsimp only [ProcShape] at hsh
    obtain ⟨hns, hbuf, hmain, hdebt, hheld⟩ := hsh
    subst hbuf; subst hmain; subst hdebt; subst hheld
    simp [rmwStep, hns]

/-- A physical `STOP` (`.msg .sleep`) cannot remain in the shared cell forever under
weak process fairness: buffer conservation supplies a `.buf`/`.restore` responder with
zero sleepers, which persists while `STOP` remains and must eventually consume it. -/
theorem stop_cannot_persist {n : Nat} {U : Collection (signature n)}
    {r : ClosedRun U} {k₀ : Nat}
    (hsteps : ClosedRunSteps r)
    (hinv : ∀ l, SweepInv (r.stateAt l))
    (fair : ProcessFair r)
    (hstop : ∀ l ≥ k₀, (snapshot (r.stateAt l)).cell = .msg .sleep) :
    False := by
  have hcell₀ : (snapshot (r.stateAt k₀)).cell = .msg .sleep := hstop k₀ (Nat.le_refl k₀)
  have hbuf₀ : (globalBal (snapshot (r.stateAt k₀)).proc (.msg .sleep)).buf = 0 := by
    rw [← hcell₀, (hinv k₀).bal]
    rfl
  obtain ⟨w, hw₀⟩ := exists_inBuffer_of_cell_sleep hbuf₀
  have hw_all : ∀ l ≥ k₀, (pcAt (r.stateAt l) w).inBufOrRestore := by
    intro l hl
    induction hl with
    | refl => exact hw₀
    | @step l' hl' ih =>
        cases hev : r.events.get? l' with
        | none =>
            rw [hsteps.stutter l' hev]
            exact ih
        | some ev =>
            rcases ev with ⟨a, t⟩
            obtain ⟨st, hnext⟩ := hsteps.step l' a t hev
            rw [hnext]
            rcases pending_try_step ih.region_trying ih.ne_emitCrit st with hsame | hrmw
            · have hpc_eq : pcAt t w = pcAt (r.stateAt l') w := congrArg ProcState.pc hsame
              rwa [hpc_eq]
            · have hcell_l' : (snapshot (r.stateAt l')).cell = .msg .sleep := hstop l' hl'
              have hsleep0 := sleepers_zero_of_inBufOrRestore_at_stop (hinv l').exec hcell_l' ih
              have hne := rmwStep_inBufOrRestore_sleep_ne (n := n) ((hinv l').shape w) ih hsleep0
              have hcell_t : (snapshot t).cell = .msg .sleep := by
                rw [← hnext]
                exact hstop (l' + 1) (Nat.le_step hl')
              have hcell_eq :
                  (snapshot t).cell = (rmwStep (procAt (r.stateAt l') w) (.msg .sleep)).2 := by
                rw [← hcell_l']
                exact congrArg Prod.snd hrmw
              exact absurd (hcell_eq.symm.trans hcell_t) hne
  have hen : ∀ l ≥ k₀, Enabled (machine n) U (r.stateAt l) w := fun l hl =>
    enabled_of_rmwReady (hw_all l hl).rmwReady
  obtain ⟨l, hl, op, t, hop, hev⟩ := fair w k₀ hen
  obtain ⟨st, hnext⟩ := hsteps.step l ⟨w, op⟩ t hev
  have hw_l := hw_all l hl
  have hrmw := processOp_try_step_rmw hw_l.region_trying hw_l.ne_emitCrit hop st
  have hcell_l : (snapshot (r.stateAt l)).cell = .msg .sleep := hstop l hl
  have hsleep0 := sleepers_zero_of_inBufOrRestore_at_stop (hinv l).exec hcell_l hw_l
  have hne := rmwStep_inBufOrRestore_sleep_ne (n := n) ((hinv l).shape w) hw_l hsleep0
  have hcell_t : (snapshot t).cell = .msg .sleep := by
    rw [← hnext]
    exact hstop (l + 1) (Nat.le_step hl)
  have hcell_eq :
      (snapshot t).cell = (rmwStep (procAt (r.stateAt l) w) (.msg .sleep)).2 := by
    rw [← hcell_l]
    exact congrArg Prod.snd hrmw
  exact hne (hcell_eq.symm.trans hcell_t)

/-- On a step where the sweeping executive `e` stays sweeping without increasing `sleepers`,
no process can publish a fresh `STOP` (`.msg .sleep`) into a non-`STOP` cell. -/
private theorem no_new_stop_on_stable_step {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {a : Label (signature n)} {e : Fin n}
    (hs : SweepInv s)
    (ht : SweepInv t)
    (hs_sw : (pcAt s e).isSweeping)
    (ht_sw : (pcAt t e).isSweeping)
    (hconst : (procAt t e).sleepers = (procAt s e).sleepers)
    (hns : (snapshot s).cell ≠ .msg .sleep)
    (st : (closed (machine n) U).step s a t) :
    (snapshot t).cell ≠ .msg .sleep := by
  intro hstop
  rcases closed_step_cell_or_rmw st with hcell_eq | ⟨j, hrmw⟩
  · exact hns (hcell_eq.symm.trans hstop)
  · have hrmw_cell : (rmwStep (procAt s j) (snapshot s).cell).2 = .msg .sleep := by
      rw [← hrmw]
      exact hstop
    have hpost_j := rmwStep_eq_sleep_poster (hs.shape j) hns hrmw_cell
    have h1 : procAt t j = (rmwStep (procAt s j) (snapshot s).cell).1 :=
      congrArg Prod.fst hrmw
    have hpc_j : pcAt t j = .execWaitStop ∨ pcAt t j = .execOwnFree := by
      change (procAt t j).pc = .execWaitStop ∨ (procAt t j).pc = .execOwnFree
      rw [h1]
      exact hpost_j
    have hact_j : isActiveExec (procAt t j) := by
      rcases hpc_j with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have hact_e : isActiveExec (procAt t e) := ht_sw.isActiveExec
    obtain ⟨e', _, huniq⟩ := ht.exec.stop_poster_unique_active hstop
    have hje : j = e := (huniq j hact_j).trans (huniq e hact_e).symm
    subst hje
    rcases sweep_rmw_trichotomy hs.shape hs.phase hs.exec hs_sw with
        ⟨hstop_s, _, _⟩ | ⟨_, hinc, _⟩ | ⟨hexit, _, _, _, _, _, _⟩
    · exact hns hstop_s
    · have hinc' : (procAt t j).sleepers = (procAt s j).sleepers + 1 := by
        rw [h1]
        exact hinc
      omega
    · have hpc_exit : pcAt t j = .enter ∨ pcAt t j = .emitCrit := by
        change (procAt t j).pc = .enter ∨ (procAt t j).pc = .emitCrit
        rw [h1]
        rcases hexit with h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      exact not_isSweeping_of_exit hpc_exit ht_sw

/-! ### Main Sweep Termination Theorems -/

/-- A sweeping executive cannot remain in sweeping modes forever in a weakly process-fair run. -/
theorem eventually_leaves_sweep {n : Nat} {U : Collection (signature n)}
    {r : ClosedRun U} {e : Fin n} {k : Nat}
    (hsteps : ClosedRunSteps r)
    (hinv : ∀ l, SweepInv (r.stateAt l))
    (fair : ProcessFair r) :
    ∃ l ≥ k, ¬ (pcAt (r.stateAt l) e).isSweeping := by
  by_contra hno
  have hall : ∀ l ≥ k, (pcAt (r.stateAt l) e).isSweeping := by
    intro l hl
    by_contra hne
    exact hno ⟨l, hl, hne⟩
  have hmono : ∀ l ≥ k,
      (procAt (r.stateAt l) e).sleepers ≤ (procAt (r.stateAt (l + 1)) e).sleepers := by
    intro l hl
    cases hev : r.events.get? l with
    | none =>
        rw [hsteps.stutter l hev]
    | some ev =>
        rcases ev with ⟨a, t⟩
        obtain ⟨st, hnext⟩ := hsteps.step l a t hev
        rw [hnext]
        rcases sweep_closed_step (hinv l) (hall l hl) st with hsame | ⟨_, hinc, _⟩ | ⟨hexit, _⟩
        · rw [hsame]
        · omega
        · have hsw_t : (pcAt t e).isSweeping := by
            rw [← hnext]
            exact hall (l + 1) (Nat.le_step hl)
          have hpc_exit : pcAt t e = .enter ∨ pcAt t e = .emitCrit := by
            rcases hexit with h | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
          exact False.elim (not_isSweeping_of_exit hpc_exit hsw_t)
  have hbound : ∀ l ≥ k, (procAt (r.stateAt l) e).sleepers ≤ n + 1 := fun l _ =>
    sleepers_le_succ_n (hinv l).bal
  obtain ⟨k₀, hkk₀, hstab⟩ := nat_mono_bounded_stabilizes hmono hbound
  have hex_nonstop : ∃ k₁ ≥ k₀, (snapshot (r.stateAt k₁)).cell ≠ .msg .sleep := by
    by_contra hno_ns
    apply stop_cannot_persist hsteps hinv fair (k₀ := k₀)
    intro l hl
    by_contra hne
    exact hno_ns ⟨l, hl, hne⟩
  obtain ⟨k₁, hk₀k₁, hns₁⟩ := hex_nonstop
  have hns_all : ∀ l ≥ k₁, (snapshot (r.stateAt l)).cell ≠ .msg .sleep := by
    intro l hl
    induction hl with
    | refl => exact hns₁
    | @step l' hl' ih =>
        have hk₀l' : k₀ ≤ l' := Nat.le_trans hk₀k₁ hl'
        have hkl' : k ≤ l' := Nat.le_trans hkk₀ hk₀l'
        cases hev : r.events.get? l' with
        | none =>
            rw [hsteps.stutter l' hev]
            exact ih
        | some ev =>
            rcases ev with ⟨a, t⟩
            obtain ⟨st, hnext⟩ := hsteps.step l' a t hev
            rw [hnext]
            have hconst : (procAt t e).sleepers = (procAt (r.stateAt l') e).sleepers := by
              rw [← hnext, hstab (l' + 1) (Nat.le_step hk₀l'), hstab l' hk₀l']
            have ht_sw : (pcAt t e).isSweeping := by
              rw [← hnext]
              exact hall (l' + 1) (Nat.le_step hkl')
            have ht_inv : SweepInv t := by
              rw [← hnext]
              exact hinv (l' + 1)
            exact no_new_stop_on_stable_step (hinv l') ht_inv (hall l' hkl') ht_sw hconst ih st
  have hen : ∀ l ≥ k₁, Enabled (machine n) U (r.stateAt l) e := fun l hl =>
    enabled_of_rmwReady (hall l (Nat.le_trans hkk₀ (Nat.le_trans hk₀k₁ hl))).rmwReady
  obtain ⟨l, hl, op, t, hop, hev⟩ := fair e k₁ hen
  obtain ⟨st, hnext⟩ := hsteps.step l ⟨e, op⟩ t hev
  have hk₀l : k₀ ≤ l := Nat.le_trans hk₀k₁ hl
  have hkl : k ≤ l := Nat.le_trans hkk₀ hk₀l
  have hsw_l : (pcAt (r.stateAt l) e).isSweeping := hall l hkl
  have hrmw := processOp_try_step_rmw hsw_l.region_trying hsw_l.ne_emitCrit hop st
  have h1 : procAt t e = (rmwStep (procAt (r.stateAt l) e) (snapshot (r.stateAt l)).cell).1 :=
    congrArg Prod.fst hrmw
  rcases sweep_rmw_trichotomy (hinv l).shape (hinv l).phase (hinv l).exec hsw_l with
      ⟨hstop_l, _, _⟩ | ⟨_, hinc, _⟩ | ⟨hexit, _, _, _, _, _, _⟩
  · exact hns_all l hl hstop_l
  · have hconst : (procAt t e).sleepers = (procAt (r.stateAt l) e).sleepers := by
      rw [← hnext, hstab (l + 1) (Nat.le_step hk₀l), hstab l hk₀l]
    have hinc' : (procAt t e).sleepers = (procAt (r.stateAt l) e).sleepers + 1 := by
      rw [h1]
      exact hinc
    omega
  · have ht_sw : (pcAt t e).isSweeping := by
      rw [← hnext]
      exact hall (l + 1) (Nat.le_step hkl)
    have hpc_exit : pcAt t e = .enter ∨ pcAt t e = .emitCrit := by
      change (procAt t e).pc = .enter ∨ (procAt t e).pc = .emitCrit
      rw [h1]
      rcases hexit with h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    exact not_isSweeping_of_exit hpc_exit ht_sw

/-- **Sweep Termination**: Any sweeping executive `e` in a weakly process-fair closed run
for `2 ≤ n` reaches a first exit step `m ≥ k` where it leaves sweeping modes into either
`.enter` or `.emitCrit` (with physical cell `.count (finZero n)`), carrying at least
`half n` (hence positive) sleepers and zero `buf`, `main`, `debt`, and `held`. -/
theorem sweep_terminates {n : Nat} {U : Collection (signature n)}
    (hn : 2 ≤ n)
    {r : ClosedRun U} {e : Fin n} {k : Nat}
    (hsteps : ClosedRunSteps r)
    (hinv : ∀ l, SweepInv (r.stateAt l))
    (fair : ProcessFair r)
    (hk : (pcAt (r.stateAt k) e).isSweeping) :
    ∃ m ≥ k,
      (∀ j, k ≤ j → j ≤ m → (pcAt (r.stateAt j) e).isSweeping) ∧
      ¬ (pcAt (r.stateAt (m + 1)) e).isSweeping ∧
      (pcAt (r.stateAt (m + 1)) e = .enter ∨
        (pcAt (r.stateAt (m + 1)) e = .emitCrit ∧
          (snapshot (r.stateAt (m + 1))).cell = .count (finZero n))) ∧
      half n ≤ (procAt (r.stateAt (m + 1)) e).sleepers ∧
      0 < (procAt (r.stateAt (m + 1)) e).sleepers ∧
      (procAt (r.stateAt (m + 1)) e).buf = 0 ∧
      (procAt (r.stateAt (m + 1)) e).main = 0 ∧
      (procAt (r.stateAt (m + 1)) e).debt = 0 ∧
      (procAt (r.stateAt (m + 1)) e).held = none := by
  obtain ⟨l, hkl, hnl⟩ := eventually_leaves_sweep (k := k) (e := e) hsteps hinv fair
  obtain ⟨m, hkm, _, hall, hnm⟩ :=
    exists_first_exit (P := fun j => (pcAt (r.stateAt j) e).isSweeping) hkl hk hnl
  have hm_sw : (pcAt (r.stateAt m) e).isSweeping := hall m hkm (Nat.le_refl m)
  cases hev : r.events.get? m with
  | none =>
      rw [hsteps.stutter m hev] at hnm
      exact absurd hm_sw hnm
  | some ev =>
      rcases ev with ⟨a, t⟩
      obtain ⟨st, hnext⟩ := hsteps.step m a t hev
      have hnt : ¬ (pcAt t e).isSweeping := by
        rw [← hnext]
        exact hnm
      rcases sweep_closed_step (hinv m) hm_sw st with
          hsame | ⟨hsw_t, _, _⟩ | ⟨hexit, hhalf, hbuf, hmain, hdebt, hheld⟩
      · have hpc_eq : pcAt t e = pcAt (r.stateAt m) e := congrArg ProcState.pc hsame
        exact absurd (hpc_eq.symm ▸ hm_sw) hnt
      · exact absurd hsw_t hnt
      · have hpos : 0 < (procAt t e).sleepers :=
          Nat.lt_of_lt_of_le (half_pos_of_two_le hn) hhalf
        refine ⟨m, hkm, hall, hnm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hnext]; exact hexit
        · rw [hnext]; exact hhalf
        · rw [hnext]; exact hpos
        · rw [hnext]; exact hbuf
        · rw [hnext]; exact hmain
        · rw [hnext]; exact hdebt
        · rw [hnext]; exact hheld

/-- Corollary deriving `sweep_terminates` directly from local-step reachability and `Phase`. -/
theorem sweep_terminates_of_localSteps {n : Nat} {U : Collection (signature n)}
    (hn : 2 ≤ n)
    (hphase : ∀ u : LocalConfig n, LocalSteps (initLocalConfig n) u → Phase u)
    {r : ClosedRun U} {e : Fin n} {k : Nat}
    (hsteps : ClosedRunSteps r)
    (hreach : ∀ l, LocalSteps (initLocalConfig n) (snapshot (r.stateAt l)))
    (fair : ProcessFair r)
    (hk : (pcAt (r.stateAt k) e).isSweeping) :
    ∃ m ≥ k,
      (∀ j, k ≤ j → j ≤ m → (pcAt (r.stateAt j) e).isSweeping) ∧
      ¬ (pcAt (r.stateAt (m + 1)) e).isSweeping ∧
      (pcAt (r.stateAt (m + 1)) e = .enter ∨
        (pcAt (r.stateAt (m + 1)) e = .emitCrit ∧
          (snapshot (r.stateAt (m + 1))).cell = .count (finZero n))) ∧
      half n ≤ (procAt (r.stateAt (m + 1)) e).sleepers ∧
      0 < (procAt (r.stateAt (m + 1)) e).sleepers ∧
      (procAt (r.stateAt (m + 1)) e).buf = 0 ∧
      (procAt (r.stateAt (m + 1)) e).main = 0 ∧
      (procAt (r.stateAt (m + 1)) e).debt = 0 ∧
      (procAt (r.stateAt (m + 1)) e).held = none :=
  sweep_terminates hn hsteps (fun l => sweepInv_of_localSteps hn hphase (hreach l)) fair hk

end DistributedAlgorithms.MutualExclusion.ExecutiveME

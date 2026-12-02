import DistributedAlgorithms.MutualExclusion.BufferMainME.Machine

/-!
# `BufferMainME` Registration (`enter` / `restore`) RMW Deltas

Bounded checkpoint for the `enter` and `restore` atomic RMW branch families of
Lynch §10.9.2 `BufferMainME` (Theorem 10.42): typed per-family outcome summaries,
exact count-increment and saturated count branches, and message capture/restore
carrier-movement lemmas under explicit local restorer-occupancy premises.
-/

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

/-! ### Projection and Saturating-Counter Helpers -/

private theorem proj_rmw_eq {n : Nat} {U : Collection (signature n)}
    {t : Config U} {i : Fin n} {pc' : PC} {buf' main' : Nat} {cell' : CellVal n}
    (h : (procAt t i, cellAt t) = (⟨pc', buf', main'⟩, cell')) :
    pcAt t i = pc' ∧ bufAt t i = buf' ∧ mainAt t i = main' ∧ cellAt t = cell' :=
  ⟨congrArg (fun p : ProcState × CellVal n => p.1.pc) h,
   congrArg (fun p : ProcState × CellVal n => p.1.buf) h,
   congrArg (fun p : ProcState × CellVal n => p.1.main) h,
   congrArg Prod.snd h⟩

private theorem proj_rmw_spin {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {pc' : PC} {cell' : CellVal n}
    (localPC : (procAt s i).pc = pc')
    (h : (procAt t i, cellAt t) = (procAt s i, cell')) :
    pcAt t i = pc' ∧ bufAt t i = bufAt s i ∧ mainAt t i = mainAt s i ∧ cellAt t = cell' :=
  ⟨(congrArg (fun p : ProcState × CellVal n => p.1.pc) h).trans localPC,
   congrArg (fun p : ProcState × CellVal n => p.1.buf) h,
   congrArg (fun p : ProcState × CellVal n => p.1.main) h,
   congrArg Prod.snd h⟩

/-- Below capacity `n`, `incSat` strictly increments the count by `1`. -/
theorem incSat_eq_succ {n : Nat} {c : Fin (n + 1)} (hlt : c.val < n) :
    incSat c = ⟨c.val + 1, Nat.succ_lt_succ hlt⟩ := by
  unfold incSat
  exact dite_eq_left (Nat.succ_lt_succ hlt)

/-- At saturation (`¬ c.val < n`, i.e., `c.val = n`), `incSat` is the identity. -/
theorem incSat_eq_self {n : Nat} {c : Fin (n + 1)} (hsat : ¬ c.val < n) :
    incSat c = c := by
  have hnot : ¬ (c.val + 1 < n + 1) := by omega
  unfold incSat
  exact dite_eq_right hnot

/-- A non-incrementable count in `Fin (n + 1)` equals `n`. -/
theorem fin_val_eq_of_not_lt {n : Nat} {c : Fin (n + 1)} (hsat : ¬ c.val < n) :
    c.val = n := by
  have hlt := c.isLt
  omega

/-- Any acting process `i : Fin n` witnesses `0 < n`, so `finOneSat n` has exact value `1`. -/
theorem finOneSat_val_of_actor {n : Nat} (i : Fin n) : (finOneSat n).val = 1 :=
  finOneSat_val (by have := i.isLt; omega)

/-! ### `enter` RMW Branch Family -/

/-- Typed RMW outcome classification for the `enter` branch family. -/
inductive EnterDelta {n : Nat} {U : Collection (signature n)}
    (s t : Config U) (i : Fin n) : Prop where
  | idle :
      cellAt s = .idle →
      pcAt t i = .emitCrit →
      bufAt t i = 0 →
      mainAt t i = 0 →
      cellAt t = .count (finZero n) →
      EnterDelta s t i
  | count (c : Fin (n + 1)) :
      cellAt s = .count c →
      pcAt t i = .buf →
      bufAt t i = 0 →
      mainAt t i = 0 →
      cellAt t = .count (incSat c) →
      EnterDelta s t i
  | msg (m : Msg) :
      cellAt s = .msg m →
      pcAt t i = .restore m →
      bufAt t i = 0 →
      mainAt t i = 0 →
      cellAt t = .count (finOneSat n) →
      EnterDelta s t i

/-- An `enter` RMW seeing `idle` moves directly to `emitCrit` and writes `count 0`. -/
theorem enter_idle_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .enter) (cell : cellAt s = .idle)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .emitCrit ∧ bufAt t i = 0 ∧ mainAt t i = 0 ∧
    cellAt t = .count (finZero n) := by
  have localPC : (procAt s i).pc = .enter := pc
  have changeState : (procAt t i, cellAt t) = (⟨.emitCrit, 0, 0⟩, .count (finZero n)) := by
    simpa only [cell, rmwStep, localPC] using effect
  exact proj_rmw_eq changeState

/-- An `enter` RMW seeing `count c` enters `buf` with zeroed fields and writes `count (incSat c)`. -/
theorem enter_count_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {c : Fin (n + 1)}
    (pc : pcAt s i = .enter) (cell : cellAt s = .count c)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .buf ∧ bufAt t i = 0 ∧ mainAt t i = 0 ∧
    cellAt t = .count (incSat c) := by
  have localPC : (procAt s i).pc = .enter := pc
  have changeState : (procAt t i, cellAt t) = (⟨.buf, 0, 0⟩, .count (incSat c)) := by
    simpa only [cell, rmwStep, localPC] using effect
  exact proj_rmw_eq changeState

/-- Under `c.val < n`, an `enter` RMW seeing `count c` strictly increments the cell count by `1`. -/
theorem enter_count_inc_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {c : Fin (n + 1)}
    (pc : pcAt s i = .enter) (cell : cellAt s = .count c) (hlt : c.val < n)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .buf ∧ bufAt t i = 0 ∧ mainAt t i = 0 ∧
    cellAt t = .count ⟨c.val + 1, Nat.succ_lt_succ hlt⟩ := by
  rcases enter_count_delta pc cell effect with ⟨hpc, hbuf, hmain, hcell⟩
  exact ⟨hpc, hbuf, hmain, hcell.trans (congrArg CellVal.count (incSat_eq_succ hlt))⟩

/-- At saturation (`¬ c.val < n`), an `enter` RMW seeing `count c` keeps the cell at `count c`
with `c.val = n` while moving the actor to `buf`. -/
theorem enter_count_sat_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {c : Fin (n + 1)}
    (pc : pcAt s i = .enter) (cell : cellAt s = .count c) (hsat : ¬ c.val < n)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .buf ∧ bufAt t i = 0 ∧ mainAt t i = 0 ∧
    cellAt t = .count c ∧ c.val = n := by
  rcases enter_count_delta pc cell effect with ⟨hpc, hbuf, hmain, hcell⟩
  exact ⟨hpc, hbuf, hmain,
    hcell.trans (congrArg CellVal.count (incSat_eq_self hsat)),
    fin_val_eq_of_not_lt hsat⟩

/-- An `enter` RMW seeing `msg m` captures `m` into `restore m` and writes `count (finOneSat n)`. -/
theorem enter_msg_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (pc : pcAt s i = .enter) (cell : cellAt s = .msg m)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .restore m ∧ bufAt t i = 0 ∧ mainAt t i = 0 ∧
    cellAt t = .count (finOneSat n) := by
  have localPC : (procAt s i).pc = .enter := pc
  have changeState : (procAt t i, cellAt t) = (⟨.restore m, 0, 0⟩, .count (finOneSat n)) := by
    simpa only [cell, rmwStep, localPC] using effect
  exact proj_rmw_eq changeState

/-- Classify any `enter` RMW step by the pre-step shared cell value. -/
theorem enter_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .enter)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    EnterDelta s t i := by
  cases hcell : cellAt s with
  | idle =>
    rcases enter_idle_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .idle hcell hpc hbuf hmain hcell'
  | count c =>
    rcases enter_count_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .count c hcell hpc hbuf hmain hcell'
  | msg m =>
    rcases enter_msg_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .msg m hcell hpc hbuf hmain hcell'

/-! ### `restore` RMW Branch Family -/

/-- Typed RMW outcome classification for the `restore` branch family. -/
inductive RestoreDelta {n : Nat} {U : Collection (signature n)}
    (s t : Config U) (i : Fin n) (m : Msg) : Prop where
  | restored (c : Fin (n + 1)) :
      cellAt s = .count c →
      c.val = 0 →
      pcAt t i = .buf →
      bufAt t i = 0 →
      mainAt t i = 0 →
      cellAt t = .msg m →
      RestoreDelta s t i m
  | waitCount (c : Fin (n + 1)) :
      cellAt s = .count c →
      0 < c.val →
      pcAt t i = .restore m →
      bufAt t i = bufAt s i →
      mainAt t i = mainAt s i →
      cellAt t = .count c →
      RestoreDelta s t i m
  | waitIdle :
      cellAt s = .idle →
      pcAt t i = .restore m →
      bufAt t i = bufAt s i →
      mainAt t i = mainAt s i →
      cellAt t = .idle →
      RestoreDelta s t i m
  | waitMsg (m' : Msg) :
      cellAt s = .msg m' →
      pcAt t i = .restore m →
      bufAt t i = bufAt s i →
      mainAt t i = mainAt s i →
      cellAt t = .msg m' →
      RestoreDelta s t i m

/-- A `restore m` RMW seeing `count 0` restores `msg m` to the cell and enters `buf`. -/
theorem restore_zero_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg} {c : Fin (n + 1)}
    (pc : pcAt s i = .restore m) (cell : cellAt s = .count c) (hzero : c.val = 0)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .buf ∧ bufAt t i = 0 ∧ mainAt t i = 0 ∧
    cellAt t = .msg m := by
  have localPC : (procAt s i).pc = .restore m := pc
  have changeState : (procAt t i, cellAt t) = (⟨.buf, 0, 0⟩, .msg m) := by
    simpa only [cell, rmwStep, localPC, ite_eq_left hzero] using effect
  exact proj_rmw_eq changeState

/-- A `restore m` RMW seeing a positive `count c` spins in place waiting for zero. -/
theorem restore_wait_count_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg} {c : Fin (n + 1)}
    (pc : pcAt s i = .restore m) (cell : cellAt s = .count c) (pos : 0 < c.val)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .restore m ∧ bufAt t i = bufAt s i ∧ mainAt t i = mainAt s i ∧
    cellAt t = .count c := by
  have localPC : (procAt s i).pc = .restore m := pc
  have hne : c.val ≠ 0 := Nat.ne_of_gt pos
  have changeState : (procAt t i, cellAt t) = (procAt s i, .count c) := by
    simpa only [cell, rmwStep, localPC, ite_eq_right hne] using effect
  exact proj_rmw_spin localPC changeState

/-- A `restore m` RMW seeing `idle` performs a no-op spin. -/
theorem restore_wait_idle_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (pc : pcAt s i = .restore m) (cell : cellAt s = .idle)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .restore m ∧ bufAt t i = bufAt s i ∧ mainAt t i = mainAt s i ∧
    cellAt t = .idle := by
  have localPC : (procAt s i).pc = .restore m := pc
  have changeState : (procAt t i, cellAt t) = (procAt s i, .idle) := by
    simpa only [cell, rmwStep, localPC] using effect
  exact proj_rmw_spin localPC changeState

/-- A `restore m` RMW seeing `msg m'` performs a no-op spin. -/
theorem restore_wait_msg_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m m' : Msg}
    (pc : pcAt s i = .restore m) (cell : cellAt s = .msg m')
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .restore m ∧ bufAt t i = bufAt s i ∧ mainAt t i = mainAt s i ∧
    cellAt t = .msg m' := by
  have localPC : (procAt s i).pc = .restore m := pc
  have changeState : (procAt t i, cellAt t) = (procAt s i, .msg m') := by
    simpa only [cell, rmwStep, localPC] using effect
  exact proj_rmw_spin localPC changeState

/-- Classify any `restore` RMW step by the pre-step shared cell value and count sign. -/
theorem restore_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (pc : pcAt s i = .restore m)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RestoreDelta s t i m := by
  cases hcell : cellAt s with
  | idle =>
    rcases restore_wait_idle_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .waitIdle hcell hpc hbuf hmain hcell'
  | count c =>
    by_cases hzero : c.val = 0
    · rcases restore_zero_delta pc hcell hzero effect with ⟨hpc, hbuf, hmain, hcell'⟩
      exact .restored c hcell hzero hpc hbuf hmain hcell'
    · have hpos : 0 < c.val := Nat.pos_of_ne_zero hzero
      rcases restore_wait_count_delta pc hcell hpos effect with ⟨hpc, hbuf, hmain, hcell'⟩
      exact .waitCount c hcell hpos hpc hbuf hmain hcell'
  | msg m' =>
    rcases restore_wait_msg_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .waitMsg m' hcell hpc hbuf hmain hcell'

/-! ### Message Capture and Restoration Carrier Movement -/

/-- On a message capture (`enter` seeing `msg m`), assuming no process was previously a
restorer, the token `m` moves into the actor's `restore` PC, disappears from the cell,
and cannot simultaneously reside with any different restorer. -/
theorem enter_msg_capture {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (pc : pcAt s i = .enter) (cell : cellAt s = .msg m)
    (noRestorer : ∀ j : Fin n, ∀ m' : Msg, pcAt s j ≠ .restore m')
    (step : (closed (machine n) U).step s ⟨i, .access .cell .step⟩ t)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    pcAt t i = .restore m ∧
    (∀ m' : Msg, cellAt t ≠ .msg m') ∧
    (∀ j : Fin n, j ≠ i → ∀ m' : Msg, pcAt t j ≠ .restore m') := by
  rcases enter_msg_delta pc cell effect with ⟨hpc, _, _, hcell⟩
  refine ⟨hpc, ?_, ?_⟩
  · intro m' hm'
    rw [hcell] at hm'
    cases hm'
  · intro j hne m' hrest
    exact noRestorer j m' ((step_pc_ne step hne).symm.trans hrest)

/-- After a message capture with no prior restorers, the actor is the unique restorer
and carries exactly the captured message `m`. -/
theorem enter_msg_capture_unique {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg}
    (pc : pcAt s i = .enter) (cell : cellAt s = .msg m)
    (noRestorer : ∀ j : Fin n, ∀ m' : Msg, pcAt s j ≠ .restore m')
    (step : (closed (machine n) U).step s ⟨i, .access .cell .step⟩ t)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    ∀ j : Fin n, ∀ m' : Msg, pcAt t j = .restore m' → j = i ∧ m' = m := by
  rcases enter_msg_capture pc cell noRestorer step effect with ⟨hpc, _, hother⟩
  intro j m' hrest
  by_cases hji : j = i
  · subst hji
    have hm : m = m' := by
      cases hpc.symm.trans hrest
      rfl
    exact ⟨rfl, hm.symm⟩
  · exact (hother j hji m' hrest).elim

/-- Converse carrier movement: on a `restore m` RMW seeing `count 0`, assuming no other
process was previously a restorer, the message `m` returns to the shared cell, the actor
moves to `buf`, and no process remains a restorer. -/
theorem restore_zero_carrier {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {m : Msg} {c : Fin (n + 1)}
    (pc : pcAt s i = .restore m) (cell : cellAt s = .count c) (hzero : c.val = 0)
    (otherNoRestorer : ∀ j : Fin n, j ≠ i → ∀ m' : Msg, pcAt s j ≠ .restore m')
    (step : (closed (machine n) U).step s ⟨i, .access .cell .step⟩ t)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    cellAt t = .msg m ∧
    pcAt t i = .buf ∧
    (∀ j : Fin n, ∀ m' : Msg, pcAt t j ≠ .restore m') := by
  rcases restore_zero_delta pc cell hzero effect with ⟨hpc, _, _, hcell⟩
  refine ⟨hcell, hpc, ?_⟩
  intro j m' hrest
  by_cases hji : j = i
  · subst hji
    rw [hpc] at hrest
    cases hrest
  · exact otherNoRestorer j hji m' ((step_pc_ne step hji).symm.trans hrest)

#print axioms enter_idle_delta
#print axioms enter_count_delta
#print axioms enter_count_inc_delta
#print axioms enter_count_sat_delta
#print axioms enter_msg_delta
#print axioms enter_delta
#print axioms restore_zero_delta
#print axioms restore_wait_count_delta
#print axioms restore_delta
#print axioms enter_msg_capture
#print axioms enter_msg_capture_unique
#print axioms restore_zero_carrier

end DistributedAlgorithms.MutualExclusion.BufferMainME

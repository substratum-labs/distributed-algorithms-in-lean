import DistributedAlgorithms.SharedMemory.ReadWriteApproximateAgreementHistory
import DistributedAlgorithms.SharedMemory.ApproximateAgreementHistory

/-! Derive the approximate agreement history from actual atomic register events. -/

namespace DistributedAlgorithms.SharedMemory.ApproximateAgreement

open IOA ReadWriteWaitFree
open StoppingRMWAgreement (Action UserWellFormed owner)

variable {n : Nat} {ε : ℝ}

noncomputable def toHistory (r : Run n) : Kernel.History n := by
  classical
  exact
    { pub := fun i phase =>
        if h : ∃ t, AtInstruction r t i (phase * phaseLength n) then
          some (Classical.choose h, (control r (Classical.choose h) i).estimate)
        else none
      curr := fun i phase j => instructionTime r i (currentStart n phase + j.val)
      next := fun i phase j => instructionTime r i (nextStart n phase + j.val)
      prev := fun i phase j => instructionTime r i (previousStart n phase + j.val) }

theorem history_pub_iff {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {phase t : Nat} {v : ℝ} :
    (toHistory r).pub i phase = some (t, v) ↔ Published r t i phase v := by
  classical
  unfold toHistory
  dsimp only
  split
  · rename_i existsStep
    have chosen := Classical.choose_spec existsStep
    constructor
    · intro eq
      cases eq
      exact ⟨chosen, rfl⟩
    · rintro ⟨step, value⟩
      have same := instruction_unique run users chosen step
      rw [same, value]
  · rename_i missing
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨step, _⟩
      exact (missing ⟨t, step⟩).elim

private theorem gather_in_journal {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t phase start pos : Nat}
    (atCheck : AtInstruction r t i pos)
    (slots : ∀ j : Fin n, start + j.val < pos)
    (readOp : ∀ (j : Fin n) (s : Local), s.done = false → s.pc = start + j.val →
      stepOp ε i s = .read (j, phase) (recordRead s)) :
    collectValues n (control r t i).reads start =
      (toHistory r).gather phase (fun j => instructionTime r i (start + j.val)) := by
  ext v
  rw [mem_collectValues, Kernel.History.mem_gather]
  have observed (j : Fin n) :
      (control r t i).reads (start + j.val) =
        register r (instructionTime r i (start + j.val)) (j, phase) := by
    obtain ⟨u, before, read⟩ := performed_at_smaller_pc run users
      (i := i) (t := t) (pc := start + j.val) (atCheck.2.2.symm ▸ slots j)
    rw [instructionTime_spec run users read]
    exact earlier_read_in_journal run users read before (readOp j _ read.2.1 read.2.2)
  constructor
  · rintro ⟨j, hit⟩
    rw [observed j, register_spec run users] at hit
    obtain ⟨u, before, pub⟩ := hit
    exact ⟨j, u, (history_pub_iff run users).2 pub, before⟩
  · rintro ⟨j, u, pub, before⟩
    refine ⟨j, ?_⟩
    rw [observed j, register_spec run users]
    exact ⟨u, before, (history_pub_iff run users).1 pub⟩

theorem current_gather {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t phase : Nat}
    (atCheck : AtInstruction r t i (checkPc n phase)) :
    collectValues n (control r t i).reads (currentStart n phase) =
      (toHistory r).currGather i phase := by
  apply gather_in_journal run users atCheck
  · intro j
    unfold checkPc currentStart
    omega
  · intro j s
    exact currentReadAt_phase

theorem next_gather {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t phase : Nat}
    (atCheck : AtInstruction r t i (checkPc n phase)) :
    collectValues n (control r t i).reads (nextStart n phase) =
      (toHistory r).nextGather i phase := by
  apply gather_in_journal run users atCheck
  · intro j
    unfold checkPc nextStart currentStart
    omega
  · intro j s
    exact nextReadAt_phase

theorem previous_gather {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t phase : Nat}
    (atCheck : AtInstruction r t i (checkPc n phase)) :
    collectValues n (control r t i).reads (previousStart n phase) =
      (toHistory r).prevGather i phase := by
  apply gather_in_journal run users atCheck
  · intro j
    unfold checkPc previousStart nextStart currentStart
    omega
  · intro j s
    exact previousReadAt_phase

private theorem instruction_before_at {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {t pc q : Nat} {i : Fin n} (step : AtInstruction r t i q) (lt : pc < q) :
    instructionTime r i pc < t := by
  obtain ⟨u, before, prior⟩ := performed_at_smaller_pc run users
    (i := i) (t := t) (step.2.2.symm ▸ lt)
  rwa [instructionTime_spec run users prior]

private theorem earlier_instructions_order {r : Run n}
    (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {t pc q bound : Nat} {i : Fin n} (step : AtInstruction r t i bound)
    (within : q < bound) (lt : pc < q) :
    instructionTime r i pc < instructionTime r i q := by
  obtain ⟨u, _, prior⟩ := performed_at_smaller_pc run users
    (i := i) (t := t) (step.2.2.symm ▸ within)
  rw [instructionTime_spec run users prior]
  exact instruction_before_at run users prior lt

private theorem phase_start_lt_current (n phase : ℕ) (j : Fin n) :
    phase * phaseLength n < currentStart n phase + j.val := by
  unfold currentStart
  omega

private theorem current_slot_lt_next (n phase : ℕ) (j k : Fin n) :
    currentStart n phase + j.val < nextStart n phase + k.val := by
  unfold nextStart
  omega

private theorem next_slot_lt_check (n phase : ℕ) (j : Fin n) :
    nextStart n phase + j.val < checkPc n phase := by
  unfold checkPc nextStart currentStart
  omega

private theorem check_lt_successor (n phase : ℕ) :
    checkPc n phase < (phase + 1) * phaseLength n := by
  rw [Nat.add_mul]
  unfold checkPc phaseLength
  omega

private theorem current_slot_lt_check (n phase : ℕ) (j : Fin n) :
    currentStart n phase + j.val < checkPc n phase :=
  (current_slot_lt_next n phase j j).trans (next_slot_lt_check n phase j)

private theorem previous_slot_lt_check (n phase : ℕ) (j : Fin n) :
    previousStart n phase + j.val < checkPc n phase := by
  unfold checkPc previousStart nextStart currentStart
  omega

private theorem check_current_nonempty {r : Run n}
    (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {t phase : Nat} {i : Fin n} (check : AtInstruction r t i (checkPc n phase)) :
    ((toHistory r).currGather i phase).Nonempty := by
  have pcLt := (phase_start_lt_current n phase i).trans (current_slot_lt_check n phase i)
  obtain ⟨u, _, write⟩ := performed_at_smaller_pc run users
    (i := i) (t := t) (check.2.2.symm ▸ pcLt)
  refine ⟨(control r u i).estimate, Kernel.History.mem_currGather.2
    ⟨i, u, (history_pub_iff run users).2 ⟨write, rfl⟩, ?_⟩⟩
  change u < instructionTime r i (currentStart n phase + i.val)
  rw [← instructionTime_spec run users write]
  exact earlier_instructions_order run users check (current_slot_lt_check n phase i)
    (phase_start_lt_current n phase i)

theorem history_valid {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system)) :
    (toHistory r).ValidHistory ε := by
  classical
  constructor
  · intro i phase t' v' published
    have write := ((history_pub_iff run users).1 published).1
    have lt := (phase_start_lt_current n phase i).trans
      ((current_slot_lt_check n phase i).trans (check_lt_successor n phase))
    obtain ⟨t, _, before⟩ := performed_at_smaller_pc run users
      (i := i) (t := t') (write.2.2.symm ▸ lt)
    exact ⟨t, (control r t i).estimate, (history_pub_iff run users).2 ⟨before, rfl⟩⟩
  · intro i phase t v t' v' published later j
    have write := ((history_pub_iff run users).1 published).1
    have after := ((history_pub_iff run users).1 later).1
    change t < instructionTime r i (currentStart n phase + j.val)
    rw [← instructionTime_spec run users write]
    exact earlier_instructions_order run users after
      ((current_slot_lt_check n phase j).trans (check_lt_successor n phase))
      (phase_start_lt_current n phase j)
  · intro i phase t' v' later j k
    have after := ((history_pub_iff run users).1 later).1
    exact earlier_instructions_order run users after
      ((next_slot_lt_check n phase k).trans (check_lt_successor n phase))
      (current_slot_lt_next n phase j k)
  · intro i phase t' v' later j
    exact instruction_before_at run users ((history_pub_iff run users).1 later).1
      ((current_slot_lt_check n phase j).trans (check_lt_successor n phase))
  · intro i phase t' v' later j
    exact instruction_before_at run users ((history_pub_iff run users).1 later).1
      ((next_slot_lt_check n phase j).trans (check_lt_successor n phase))
  · intro i phase t' v' later
    obtain ⟨write, value⟩ := (history_pub_iff run users).1 later
    obtain ⟨u, _, check, _, chosen⟩ := check_before_successor run users write
    rw [← value, chosen]
    unfold chooseEstimate
    rw [current_gather run users check, next_gather run users check]
    have current := check_current_nonempty run users check
    by_cases next : ((toHistory r).nextGather i phase).Nonempty
    · simp [midpoint, Kernel.midpoint, next]
    · simp [midpoint, Kernel.midpoint, current, next]
  · intro i phase t v t' v' published later
    obtain ⟨write, value⟩ := (history_pub_iff run users).1 published
    obtain ⟨u, _, check, failed, _⟩ :=
      check_before_successor run users ((history_pub_iff run users).1 later).1
    have estimate : (control r u i).estimate = v :=
      (estimate_at_check run users write check).trans value
    by_contra noWitness
    apply failed
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [previous_gather run users check, estimate]
    intro x seen
    exact le_of_not_gt (fun big => noWitness ⟨x, seen, big⟩)

theorem decision_history {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t : Nat} {v : ℝ} (dec : Occurs r t (.decide i v)) :
    ∃ phase time, time < t ∧ (toHistory r).pub i phase = some (time, v) ∧
      (toHistory r).Decides ε i phase v := by
  obtain ⟨phase, check, result, guard⟩ := decision_instruction run dec
  have pcLt : phase * phaseLength n < checkPc n phase := by unfold checkPc; omega
  obtain ⟨time, prior, write⟩ := performed_at_smaller_pc run users
    (i := i) (t := t) (check.2.2.symm ▸ pcLt)
  have value := (estimate_at_check run users write check).symm.trans result
  have pub := (history_pub_iff run users).2 ⟨write, value⟩
  refine ⟨phase, time, prior, pub, guard.1, ⟨time, pub, ?_⟩, ?_⟩
  · intro j
    change time < instructionTime r i (previousStart n phase + j.val)
    rw [← instructionTime_spec run users write]
    apply earlier_instructions_order run users check (previous_slot_lt_check n phase j)
    unfold previousStart nextStart currentStart
    omega
  · intro u seen
    rw [← result]
    exact guard.2 u ((previous_gather run users check).symm ▸ seen)

private theorem initial_before_publication {H : Kernel.History n}
    (valid : H.ValidHistory ε) {i : Fin n} {phase time : Nat} {v : ℝ}
    (pub : H.pub i phase = some (time, v)) :
    ∃ initTime initVal, H.pub i 0 = some (initTime, initVal) ∧ initTime ≤ time := by
  induction phase generalizing time v with
  | zero => exact ⟨time, v, pub, le_rfl⟩
  | succ phase ih =>
    obtain ⟨p, w, previous⟩ := valid.pred_exists pub
    obtain ⟨initTime, initVal, initial, before⟩ := ih previous
    exact ⟨initTime, initVal, initial,
      before.trans ((valid.pub_lt_curr previous pub i).trans (valid.curr_lt_succ pub i)).le⟩

theorem decision_interval {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t : Nat} {v : ℝ} (dec : Occurs r t (.decide i v)) :
    ∃ l h p q a b, l < t ∧ h < t ∧
      Occurs r l (.init p a) ∧ Occurs r h (.init q b) ∧ a ≤ v ∧ v ≤ b := by
  let H := toHistory r
  have valid := history_valid run users
  obtain ⟨phase, time, prior, pub, _⟩ := decision_history run users dec
  obtain ⟨initTime, initVal, initial, initBefore⟩ := initial_before_publication valid pub
  let values := H.gather 0 (fun _ => t)
  have nonempty : values.Nonempty :=
    ⟨initVal, Kernel.History.mem_gather.2 ⟨i, initTime, initial, initBefore.trans_lt prior⟩⟩
  let a := values.min' nonempty
  let b := values.max' nonempty
  have bounds (j : Fin n) (s : Nat) (x : ℝ)
      (written : H.pub j 0 = some (s, x)) (before : s < t) : a ≤ x ∧ x ≤ b := by
    have observed : x ∈ values := Kernel.History.mem_gather.2 ⟨j, s, written, before⟩
    exact ⟨Finset.min'_le _ _ observed, Finset.le_max' _ _ observed⟩
  obtain ⟨p, pTime, pv, pt⟩ := Kernel.History.mem_gather.1 (Finset.min'_mem values nonempty)
  obtain ⟨q, qTime, qv, qt⟩ := Kernel.History.mem_gather.1 (Finset.max'_mem values nonempty)
  obtain ⟨l, lp, initL⟩ :=
    initial_publication_from_input run users ((history_pub_iff run users).1 pv)
  obtain ⟨h, hq, initH⟩ :=
    initial_publication_from_input run users ((history_pub_iff run users).1 qv)
  obtain ⟨lo, hi⟩ := Kernel.History.prefix_validity_lt valid bounds i phase time v pub prior
  exact ⟨l, h, p, q, a, b, lp.trans pt, hq.trans qt, initL, initH, lo, hi⟩

private theorem observed_at {r : Run n} {a : Action n ℝ}
    (visible : external (machine n ε).system a = true) {t : Nat} (hit : Occurs r t a) :
    (r.observable (machine n ε).system).get? ((machine n ε).visibleCount r t) = some a :=
  ((machine n ε).observable_get?_iff visible _).2 ⟨t, rfl, hit⟩

private theorem observed_before {r : Run n} {a : Action n ℝ}
    (visible : external (machine n ε).system a = true) {t u : Nat}
    (hit : Occurs r t a) (before : t < u) :
    ∃ j < (machine n ε).visibleCount r u, (r.observable (machine n ε).system).get? j = some a := by
  obtain ⟨s, event⟩ := hit
  exact ⟨_, (machine n ε).visibleCount_lt visible event before,
    observed_at visible ⟨s, event⟩⟩

theorem trace_port_well_formed {w : Word (Action n ℝ)}
    (trace : IsTrace (machine n ε).system w) (users : UserWellFormed w) :
    SetAgreement.PortWellFormed w := by
  obtain ⟨r, run, rfl⟩ := trace
  constructor
  · intro t i v dec
    obtain ⟨u, rfl, hit⟩ := ((machine n ε).observable_get?_iff rfl t).1 dec
    obtain ⟨j, prior, input, init⟩ := input_of_controlled run (i := i) (t := u) ⟨_, hit, rfl⟩
    obtain ⟨k, before, observableInit⟩ := observed_before (ε := ε) rfl init prior
    exact ⟨k, before, input, observableInit⟩
  · intro t u i v w first second
    obtain ⟨j, rfl, fst⟩ := ((machine n ε).observable_get?_iff rfl t).1 first
    obtain ⟨k, rfl, snd⟩ := ((machine n ε).observable_get?_iff rfl u).1 second
    have cannot {a b : Nat} {x y : ℝ} (earlier : Occurs r a (.decide i x))
        (later : Occurs r b (.decide i y)) (before : a < b) : False := by
      have done := (done_iff_decided run users i b).2 ⟨a, before, x, earlier⟩
      obtain ⟨_, inst, _, _⟩ := decision_instruction run later
      rw [inst.2.1] at done
      cases done
    have eq : j = k := by
      rcases Nat.lt_trichotomy j k with before | same | after
      · exact (cannot fst snd before).elim
      · exact same
      · exact (cannot snd fst after).elim
    rw [eq]

theorem trace_interval_validity {w : Word (Action n ℝ)}
    (trace : IsTrace (machine n ε).system w) (users : UserWellFormed w) :
    TraceIntervalValidity w := by
  obtain ⟨r, run, rfl⟩ := trace
  intro m i v dec
  obtain ⟨t, rfl, hit⟩ := ((machine n ε).observable_get?_iff rfl m).1 dec
  obtain ⟨l, h, p, q, a, b, beforeL, beforeH, inputL, inputH, lower, upper⟩ :=
    decision_interval run users hit
  obtain ⟨j, earlier, left⟩ := observed_before (ε := ε) rfl inputL beforeL
  obtain ⟨k, later, right⟩ := observed_before (ε := ε) rfl inputH beforeH
  exact ⟨j, k, p, q, a, b, earlier, later, left, right, lower, upper⟩

theorem trace_approximation {w : Word (Action n ℝ)} (positive : 0 < ε)
    (trace : IsTrace (machine n ε).system w) (users : UserWellFormed w) :
    TraceApproximation ε w := by
  obtain ⟨r, run, rfl⟩ := trace
  intro t u i j v w first second
  obtain ⟨_, _, fst⟩ := ((machine n ε).observable_get?_iff rfl t).1 first
  obtain ⟨_, _, snd⟩ := ((machine n ε).observable_get?_iff rfl u).1 second
  obtain ⟨_, _, _, _, fstHistory⟩ := decision_history run users fst
  obtain ⟨_, _, _, _, sndHistory⟩ := decision_history run users snd
  exact Kernel.History.agreement (history_valid run users) positive fstHistory sndHistory

private theorem stop_precedes_stopped {r : Run n}
    (run : r.IsExecution (machine n ε).system) {i : Fin n} (t : Nat)
    (stopped : i ∈ (r.stateAt t).stopped) :
    ∃ u < t, Occurs r u (.stop i) := by
  induction t with
  | zero =>
    have origin : r.start = (machine n ε).start := run.1
    simp [Path.stateAt, origin, StoppingSchedule.Machine.start] at stopped
  | succ t ih =>
    have earlier (h : i ∈ (r.stateAt t).stopped) : ∃ u < t + 1, Occurs r u (.stop i) := by
      obtain ⟨u, before, ev⟩ := ih h
      exact ⟨u, by omega, ev⟩
    cases hit : r.events.get? t with
    | none => exact earlier (by simpa [Path.stateAt, hit] using stopped)
    | some event =>
      obtain ⟨a, s⟩ := event
      have post : r.stateAt (t + 1) = s := by simp [Path.stateAt, hit]
      rw [post] at stopped
      have step : (machine n ε).Step (r.stateAt t) a s := run.2 t a s hit
      cases step with
      | run => exact earlier stopped
      | init j v =>
        unfold StoppingSchedule.Machine.input at stopped
        split at stopped <;> exact earlier stopped
      | stop j =>
        rcases stopped with same | old
        · subst j
          exact ⟨t, by omega, _, hit⟩
        · exact earlier old

theorem received_survivor_decides {r : Run n}
    (fair : r.IsFairExecution (machine n ε).tasks)
    (users : UserWellFormed (r.observable (machine n ε).system))
    (positive : 0 < ε) {i : Fin n} {t : Nat} {v : ℝ}
    (input : Occurs r t (.init i v)) (survives : ¬ ∃ u, Occurs r u (.stop i)) :
    ∃ u x, Occurs r u (.decide i x) := by
  have alive (u : Nat) : i ∉ (r.stateAt u).stopped := by
    intro stopped
    obtain ⟨j, _, hit⟩ := stop_precedes_stopped fair.1 u stopped
    exact survives ⟨j, hit⟩
  have started := (input_installs_at fair.1 input (alive t)).1
  by_contra absent
  have notDone (u : Nat) : (control r u i).done = false := by
    cases status : (control r u i).done with
    | false => rfl
    | true =>
      obtain ⟨j, _, x, hit⟩ := (done_iff_decided fair.1 users i u).1 status
      exact (absent ⟨j, x, hit⟩).elim
  have runs : UnboundedlyOften (fun u => Takes r u i) := by
    rcases fair.2 i with acts | disabled
    · intro b
      obtain ⟨u, ge, a, s, hit, own⟩ := acts b
      exact ⟨u, ge, a, ⟨s, hit⟩, own⟩
    · obtain ⟨u, ge, off⟩ := disabled (t + 1)
      have init := (machine n ε).inited_mono fair.1.2 ge started
      exact (off ((machine n ε).enabled_of_inited_not_stopped init (alive u))).elim
  have unboundedPc (bound : Nat) : ∃ u, bound ≤ (control r u i).pc := by
    induction bound with
    | zero => exact ⟨0, by omega⟩
    | succ bound ih =>
      obtain ⟨p, somePc⟩ := ih
      obtain ⟨q, after, takes⟩ := runs p
      have pcLt := somePc.trans (pc_mono fair.1 users i after)
      have step : AtInstruction r q i (control r q i).pc := ⟨takes, notDone q, rfl⟩
      refine ⟨q + 1, ?_⟩
      rw [instruction_age fair.1 users, ite_eq_left step]
      exact Nat.succ_le_succ pcLt
  obtain ⟨limit, never⟩ := Kernel.History.exists_phase_bound (history_valid fair.1 users) positive
  obtain ⟨u, enough⟩ := unboundedPc (limit * phaseLength n + 1)
  obtain ⟨p, _, write⟩ := performed_at_smaller_pc fair.1 users (i := i) (t := u)
    (pc := limit * phaseLength n) enough
  have present := (history_pub_iff fair.1 users).2
    (show Published r p i limit (control r p i).estimate from ⟨write, rfl⟩)
  rw [never limit le_rfl i] at present
  cases present

theorem trace_per_port_progress {w : Word (Action n ℝ)} (positive : 0 < ε)
    (trace : IsFairTrace (machine n ε).tasks w) (users : UserWellFormed w) :
    StoppingRMWAgreement.PerPortProgress w := by
  obtain ⟨r, fair, rfl⟩ := trace
  rintro i ⟨k, v, input⟩ survives
  obtain ⟨t, _, init⟩ := ((machine n ε).observable_get?_iff rfl k).1 input
  have alive : ¬ ∃ q, Occurs r q (.stop i) := by
    rintro ⟨q, stopped⟩
    exact survives ⟨_, observed_at (ε := ε) rfl stopped⟩
  obtain ⟨u, x, decided⟩ := received_survivor_decides fair users positive init alive
  exact ⟨_, x, observed_at (ε := ε) rfl decided⟩

/-- Lynch, *Distributed Algorithms* (1996), §12.5.3, Theorem 12.14.
For arbitrary finite populations and positive tolerance, an actual
deterministic single-writer, multi-reader atomic read/write program solves
approximate agreement. All decisions, including those of ports that stop,
obey pairwise approximation and validity with respect to earlier inputs.
A fair surviving initialized port decides even if some inputs never arrive. -/
theorem theorem_12_14 (n : Nat) (ε : ℝ) (positive : 0 < ε) :
    (∀ w, IsTrace (machine n ε).system w → UserWellFormed w →
      SetAgreement.TraceDecisionSafety (approximateAgreementMapping n ε positive) w ∧
      TraceIntervalValidity w ∧ TraceApproximation ε w) ∧
    (∀ w, IsFairTrace (machine n ε).tasks w → UserWellFormed w →
      StoppingRMWAgreement.WaitFreeTermination w) := by
  constructor
  · intro w trace users
    have ports := trace_port_well_formed trace users
    have valid : TraceIntervalValidity w := trace_interval_validity trace users
    have approx : TraceApproximation ε w := trace_approximation positive trace users
    exact ⟨⟨ports, traceDecisionValidity_of_properties positive ports valid approx⟩, valid, approx⟩
  · intro w trace users
    exact StoppingRMWAgreement.perPortProgress_implies_waitFree
      (trace_per_port_progress positive trace users)

end DistributedAlgorithms.SharedMemory.ApproximateAgreement

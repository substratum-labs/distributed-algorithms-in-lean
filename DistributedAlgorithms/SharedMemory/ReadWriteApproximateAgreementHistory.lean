import DistributedAlgorithms.SharedMemory.ReadWriteApproximateAgreement

/-! Relate local instruction positions to the atomic events of a stopping run. -/

namespace DistributedAlgorithms.SharedMemory.ApproximateAgreement

open IOA ReadWriteWaitFree
open StoppingRMWAgreement (Action UserWellFormed owner)

variable {n : Nat} {ε : ℝ}

abbrev MemoryConfig (n : Nat) := Config n (Address n) (Option ℝ) Local
abbrev State (n : Nat) := StoppingSchedule.State n (MemoryConfig n)
abbrev Run (n : Nat) := Path (State n) (Action n ℝ)

noncomputable abbrev machine (n : Nat) (ε : ℝ) := (program n ε).stoppingMachine

def control (r : Run n) (t : Nat) (i : Fin n) : Local := (r.stateAt t).data.locals i

def register (r : Run n) (t : Nat) (addr : Address n) : Option ℝ :=
  (r.stateAt t).data.heap addr

def Occurs (r : Run n) (t : Nat) (a : Action n ℝ) : Prop :=
  ∃ s, r.events.get? t = some (a, s)

def Takes (r : Run n) (t : Nat) (i : Fin n) : Prop :=
  ∃ a, Occurs r t a ∧ owner a = some i

def AtInstruction (r : Run n) (t : Nat) (i : Fin n) (pc : Nat) : Prop :=
  Takes r t i ∧ (control r t i).done = false ∧ (control r t i).pc = pc

theorem takes_step {r : Run n} (legal : r.Legal (machine n ε).system)
    {t : Nat} {i : Fin n} (step : Takes r t i) :
    r.events.get? t =
      some ((machine n ε).action (r.stateAt t).data i, (machine n ε).next (r.stateAt t) i) ∧
    i ∈ (r.stateAt t).inited ∧ i ∉ (r.stateAt t).stopped := by
  obtain ⟨a, ⟨s, hit⟩, who⟩ := step
  have exec : (machine n ε).Step (r.stateAt t) a s := legal t a s hit
  cases exec with
  | init => cases who
  | stop => cases who
  | run j started live =>
    rw [(machine n ε).owner_action] at who
    obtain rfl := Option.some.inj who
    exact ⟨hit, started, live⟩

private theorem control_of_other_step {s t : State n} {a : Action n ℝ}
    (step : (machine n ε).Step s a t) {i : Fin n}
    (other : owner a ≠ some i) (noInit : ∀ v, a ≠ .init i v) :
    t.data.locals i = s.data.locals i := by
  cases step with
  | init j v =>
    classical
    have ne : i ≠ j := by
      rintro rfl
      exact noInit v rfl
    simp [StoppingSchedule.Machine.input, ReadWriteWaitFree.Program.stoppingMachine]
    split <;> simp [Function.update_of_ne, ne]
  | stop => rfl
  | run j _ _ =>
    have ne : i ≠ j := by
      rintro rfl
      exact other ((machine n ε).owner_action s.data i)
    change ((program n ε).stepConfig s.data j).locals i = s.data.locals i
    unfold Program.stepConfig
    split <;> simp [Function.update_of_ne, ne]

private theorem input_before_of_inited {r : Run n}
    (run : r.IsExecution (machine n ε).system) {t : Nat} {i : Fin n}
    (started : i ∈ (r.stateAt t).inited) :
    ∃ j < t, ∃ v, Occurs r j (.init i v) ∧ i ∉ (r.stateAt j).stopped := by
  induction t with
  | zero =>
    have origin : r.start = (machine n ε).start := run.1
    simp [Path.stateAt, origin, StoppingSchedule.Machine.start] at started
  | succ t ih =>
    cases hit : r.events.get? t with
    | none =>
      exact (ih (by simpa [Path.stateAt, hit] using started)).imp
        (fun _ ⟨before, rest⟩ => ⟨by omega, rest⟩)
    | some event =>
      obtain ⟨a, s⟩ := event
      have step : (machine n ε).Step (r.stateAt t) a s := run.2 t a s hit
      have atS : r.stateAt (t + 1) = s := by simp [Path.stateAt, hit]
      rw [atS] at started
      have earlier (h : i ∈ (r.stateAt t).inited) :
          ∃ j < t + 1, ∃ v, Occurs r j (.init i v) ∧ i ∉ (r.stateAt j).stopped :=
        (ih h).imp (fun _ ⟨before, rest⟩ => ⟨by omega, rest⟩)
      cases step with
      | stop => exact earlier started
      | run => exact earlier started
      | init j v =>
        classical
        change i ∈ (StoppingSchedule.Machine.input (machine n ε) (r.stateAt t) j v).inited at started
        unfold StoppingSchedule.Machine.input at started
        split at started
        · exact earlier started
        · rename_i live
          rcases started with same | old
          · subst j
            exact ⟨t, by omega, v, ⟨_, hit⟩, live⟩
          · exact earlier old

private theorem fresh_input {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system)) {t i v}
    (hit : Occurs r t (.init i v)) : i ∉ (r.stateAt t).inited := by
  intro started
  obtain ⟨j, hj, u, ⟨s, old⟩, _⟩ := input_before_of_inited run started
  obtain ⟨s', now⟩ := hit
  have eq := (machine n ε).init_unique_of_userWellFormed users old now
  omega


private theorem control_not_inited {r : Run n} (run : r.IsExecution (machine n ε).system)
    {t : Nat} {i : Fin n} (notInited : i ∉ (r.stateAt t).inited) :
    (control r t i).pc = 0 := by
  induction t with
  | zero =>
    have origin : r.start = (machine n ε).start := run.1
    simp [control, Path.stateAt, origin, StoppingSchedule.Machine.start,
      Program.stoppingMachine, Program.initConfig, program, initialLocal]
  | succ t ih =>
    have notInited' : i ∉ (r.stateAt t).inited :=
      fun previous => notInited ((machine n ε).inited_mono run.2 (by omega) previous)
    cases hit : r.events.get? t with
    | none => simpa [control, Path.stateAt, hit] using ih notInited'
    | some event =>
      obtain ⟨a, s⟩ := event
      have step : (machine n ε).Step (r.stateAt t) a s := run.2 t a s hit
      have atS : r.stateAt (t + 1) = s := by simp [Path.stateAt, hit]
      rw [atS] at notInited
      simp only [control, atS]
      cases step with
      | init j v =>
        classical
        by_cases same : i = j
        · subst j
          by_cases stopped : i ∈ (r.stateAt t).stopped
          · simpa [control, StoppingSchedule.Machine.input, stopped] using ih notInited'
          · exact (notInited (by simp [StoppingSchedule.Machine.input, stopped])).elim
        · have localEq := control_of_other_step (i := i)
              (StoppingSchedule.Machine.Step.init (M := machine n ε) (r.stateAt t) j v)
              (by simp [owner]) (by simp [Ne.symm same])
          simpa only [localEq, control] using ih notInited'
      | stop => exact ih notInited'
      | run j started live =>
        have different : i ≠ j := by
          rintro rfl
          exact notInited' started
        have own := (machine n ε).owner_action (r.stateAt t).data j
        have localEq := control_of_other_step (i := i)
            (StoppingSchedule.Machine.Step.run (M := machine n ε) (r.stateAt t) j started live)
            (by rw [own]; simp [Ne.symm different])
            (by intro v eq; rw [eq] at own; cases own)
        simpa only [localEq, control] using ih notInited'

private theorem local_advance_pc (c : MemoryConfig n) (i : Fin n) :
    (((program n ε).stepConfig c i).locals i).pc =
      if (c.locals i).done then (c.locals i).pc else (c.locals i).pc + 1 := by
  classical
  let s := c.locals i
  let off := s.pc % phaseLength n
  by_cases done : s.done = true
  · simp [Program.stepConfig, program, stepOp, s, done]
  by_cases write : off = 0
  · simp [Program.stepConfig, program, stepOp, s, off, done, write]
  by_cases current : off - 1 < n
  · simp [Program.stepConfig, program, stepOp, s, off, done, write, current]
  by_cases next : off - 1 - n < n
  · simp [Program.stepConfig, program, stepOp, s, off, done, write, current, next]
  by_cases previous : off - 1 - n - n < n
  · simp [Program.stepConfig, program, stepOp, s, off, done, write, current, next, previous]
  by_cases decide : stopGuard n ε s (s.pc / phaseLength n) <;>
    simp [Program.stepConfig, program, stepOp, s, off, done, write, current, next, previous,
      decide]

open Classical in
theorem instruction_age {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    (i : Fin n) (t : Nat) :
    (control r (t + 1) i).pc =
      if AtInstruction r t i (control r t i).pc then (control r t i).pc + 1
      else (control r t i).pc := by
  classical
  cases hit : r.events.get? t with
  | none => simp [control, Path.stateAt, AtInstruction, Takes, Occurs, hit]
  | some event =>
    obtain ⟨a, s⟩ := event
    have step : (machine n ε).Step (r.stateAt t) a s := run.2 t a s hit
    have atS : r.stateAt (t + 1) = s := by simp [Path.stateAt, hit]
    have ready : Takes r t i ↔ owner a = some i := by simp [Takes, Occurs, hit]
    simp only [AtInstruction, ready, and_true, control, atS]
    cases step with
    | init j v =>
      by_cases same : i = j
      · subst j
        have init : Occurs r t (.init i v) := ⟨_, hit⟩
        have zero := control_not_inited run (fresh_input run users init)
        simp only [owner, reduceCtorEq, false_and, ite_false]
        unfold StoppingSchedule.Machine.input
        split
        · rfl
        · simpa [control, Program.stoppingMachine, program, initialLocal] using zero.symm
      · have localEq := control_of_other_step (i := i)
              (StoppingSchedule.Machine.Step.init (M := machine n ε) (r.stateAt t) j v)
              (by simp [owner]) (by simp [Ne.symm same])
        rw [localEq]
        simp [owner]
    | stop j => simp [owner, StoppingSchedule.Machine.halt]
    | run j started live =>
      have own := (machine n ε).owner_action (r.stateAt t).data j
      rw [own]
      by_cases same : i = j
      · subst j
        have pc := local_advance_pc (ε := ε) (r.stateAt t).data i
        change (((program n ε).stepConfig (r.stateAt t).data i).locals i).pc = _
        rw [pc]
        cases ((r.stateAt t).data.locals i).done <;> simp
      · have localEq := control_of_other_step (i := i)
          (StoppingSchedule.Machine.Step.run (M := machine n ε) (r.stateAt t) j started live)
          (by rw [own]; simp [Ne.symm same])
          (by intro v eq; rw [eq] at own; cases own)
        rw [localEq]
        simp [Ne.symm same]


theorem pc_mono {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system)) (i : Fin n) :
    Monotone (fun t => (control r t i).pc) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [instruction_age run users]
  split <;> omega

theorem performed_at_smaller_pc {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system)) {t : Nat} {i : Fin n}
    {pc : Nat} (past : pc < (control r t i).pc) :
    ∃ u < t, AtInstruction r u i pc := by
  induction t with
  | zero =>
    have init := control_not_inited run (t := 0) (i := i) (by
      have origin : r.start = (machine n ε).start := run.1
      simp [Path.stateAt, origin, StoppingSchedule.Machine.start])
    omega
  | succ t ih =>
    by_cases old : pc < (control r t i).pc
    · obtain ⟨u, hu, atU⟩ := ih old
      exact ⟨u, by omega, atU⟩
    · rw [instruction_age run users] at past
      split at past
      · rename_i step
        have eq : (control r t i).pc = pc := by omega
        exact ⟨t, by omega, eq ▸ step⟩
      · omega

theorem instruction_before {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {t u : Nat} {i : Fin n} {pc q : Nat}
    (h₁ : AtInstruction r t i pc) (h₂ : AtInstruction r u i q) (lt : pc < q) :
    t < u := by
  by_contra late
  have hmono := pc_mono run users i (show u ≤ t by omega)
  change (control r u i).pc ≤ (control r t i).pc at hmono
  rw [h₁.2.2, h₂.2.2] at hmono
  omega

theorem instruction_unique {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {pc t u : Nat}
    (h₁ : AtInstruction r t i pc) (h₂ : AtInstruction r u i pc) : t = u := by
  have advances {a b : Nat} (first : AtInstruction r a i pc)
      (second : AtInstruction r b i pc) (lt : a < b) : False := by
    have increased : (control r (a + 1) i).pc = pc + 1 := by
      rw [instruction_age run users, first.2.2, ite_eq_left first]
    have hmono := pc_mono run users i (show a + 1 ≤ b by omega)
    change (control r (a + 1) i).pc ≤ (control r b i).pc at hmono
    rw [increased, second.2.2] at hmono
    omega
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · exact (advances h₁ h₂ lt).elim
  · exact eq
  · exact (advances h₂ h₁ gt).elim


open Classical in
noncomputable def instructionTime (r : Run n) (i : Fin n) (pc : Nat) : Nat :=
  if h : ∃ t, AtInstruction r t i pc then Classical.choose h else 0

open Classical in
theorem instructionTime_spec {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system)) {i : Fin n} {pc t : Nat}
    (atT : AtInstruction r t i pc) : instructionTime r i pc = t := by
  unfold instructionTime
  have existsStep : ∃ a, AtInstruction r a i pc := ⟨t, atT⟩
  rw [dite_eq_left existsStep]
  exact instruction_unique run users (Classical.choose_spec existsStep) atT

private theorem stepConfig_unchanged_done (c : MemoryConfig n) (i : Fin n)
    (done : (c.locals i).done = true) :
    (program n ε).stepConfig c i = c := by
  simp only [Program.stepConfig, program, stepOp, done, ite_true]
  cases c
  simp

theorem control_eq_after_inited_of_pc_eq {r : Run n}
    (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t u : Nat} (before : t ≤ u) (started : i ∈ (r.stateAt t).inited)
    (samePc : (control r t i).pc = (control r u i).pc) :
    control r t i = control r u i := by
  induction before with
  | refl => rfl
  | @step u before ih =>
    change (control r t i).pc = (control r (u + 1) i).pc at samePc
    have prior := pc_mono run users i before
    have next := pc_mono run users i (Nat.le_succ u)
    change (control r t i).pc ≤ (control r u i).pc at prior
    change (control r u i).pc ≤ (control r (u + 1) i).pc at next
    have pcEq : (control r t i).pc = (control r u i).pc := by omega
    rw [ih pcEq]
    have noExec : ¬ AtInstruction r u i (control r u i).pc := by
      intro step
      rw [instruction_age run users, ite_eq_left step] at samePc
      omega
    cases hit : r.events.get? u with
    | none => simp [control, Path.stateAt, hit]
    | some event =>
      obtain ⟨a, s⟩ := event
      have atS : r.stateAt (u + 1) = s := by simp [Path.stateAt, hit]
      change (r.stateAt u).data.locals i = (r.stateAt (u + 1)).data.locals i
      rw [atS]
      have noInit (v : ℝ) : a ≠ .init i v := by
        intro eq
        subst a
        have already := (machine n ε).inited_mono run.2 before started
        exact fresh_input run users ⟨s, hit⟩ already
      have step : (machine n ε).Step (r.stateAt u) a s := run.2 u a s hit
      by_cases own : owner a = some i
      · have takes : Takes r u i := ⟨a, ⟨s, hit⟩, own⟩
        have done : (control r u i).done = true := by
          cases done : (control r u i).done with
          | false => exact (noExec ⟨takes, done, rfl⟩).elim
          | true => rfl
        have someStep := (takes_step run.2 takes).1
        have eq : s = (machine n ε).next (r.stateAt u) i :=
          congrArg Prod.snd (Option.some.inj (hit.symm.trans someStep))
        rw [eq]
        change (r.stateAt u).data.locals i = ((program n ε).stepConfig (r.stateAt u).data i).locals i
        rw [stepConfig_unchanged_done _ _ done]
      · exact (control_of_other_step step own noInit).symm

theorem control_between_instructions {r : Run n}
    (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t u pc : Nat}
    (first : AtInstruction r t i pc) (second : AtInstruction r u i (pc + 1)) :
    control r (t + 1) i = control r u i := by
  have lt := instruction_before run users first second (Nat.lt_succ_self pc)
  have firstPc : (control r (t + 1) i).pc = pc + 1 := by
    rw [instruction_age run users, first.2.2, ite_eq_left first]
  have started := (takes_step run.2 first.1).2.1
  exact control_eq_after_inited_of_pc_eq run users lt
    ((machine n ε).inited_mono run.2 (Nat.le_succ t) started) (firstPc.trans second.2.2.symm)


theorem config_after_takes {r : Run n} (run : r.IsExecution (machine n ε).system)
    {t : Nat} {i : Fin n} (taken : Takes r t i) :
    (r.stateAt (t + 1)).data = (program n ε).stepConfig (r.stateAt t).data i := by
  have event := (takes_step run.2 taken).1
  simp [Path.stateAt, event, StoppingSchedule.Machine.next, Program.stoppingMachine]

private theorem write_op_inverse {i : Fin n} {s : Local} {addr : Address n}
    {v : Option ℝ} {next : Local} (op : stepOp ε i s = .write addr v next) :
    s.done = false ∧ addr.1 = i ∧ s.pc = addr.2 * phaseLength n ∧ v = some s.estimate := by
  unfold stepOp at op
  dsimp only at op
  split at op
  · contradiction
  · rename_i live
    split at op
    · rename_i mod
      cases op
      have identity := Nat.mod_add_div s.pc (phaseLength n)
      rw [mod, Nat.zero_add] at identity
      exact ⟨by simpa using live, rfl, by rw [Nat.mul_comm]; exact identity.symm, rfl⟩
    · split at op <;> try contradiction
      split at op <;> try contradiction
      split at op <;> try contradiction
      split at op <;> contradiction

def Published (r : Run n) (t : Nat) (i : Fin n) (phase : Nat) (v : ℝ) : Prop :=
  AtInstruction r t i (phase * phaseLength n) ∧ (control r t i).estimate = v

theorem register_spec {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    (time : Nat) (i : Fin n) (phase : Nat) (v : ℝ) :
    register r time (i, phase) = some v ↔ ∃ t < time, Published r t i phase v := by
  induction time with
  | zero =>
    have origin : r.start = (machine n ε).start := run.1
    simp [register, Path.stateAt, origin, StoppingSchedule.Machine.start,
      Program.stoppingMachine, Program.initConfig, program]
  | succ time ih =>
    have unchanged (same : register r (time + 1) (i, phase) = register r time (i, phase))
        (noWrite : ¬ Published r time i phase v) :
        register r (time + 1) (i, phase) = some v ↔
          ∃ t < time + 1, Published r t i phase v := by
      rw [same, ih]
      constructor
      · rintro ⟨t, ht, pub⟩
        exact ⟨t, by omega, pub⟩
      · rintro ⟨t, ht, pub⟩
        have lt : t < time := by
          by_contra bad
          have eq : t = time := by omega
          exact noWrite (eq ▸ pub)
        exact ⟨t, lt, pub⟩
    cases hit : r.events.get? time with
    | none =>
      exact unchanged (by simp [register, Path.stateAt, hit])
        (by simp [Published, AtInstruction, Takes, Occurs, hit])
    | some event =>
      obtain ⟨a, s⟩ := event
      have atS : r.stateAt (time + 1) = s := by simp [Path.stateAt, hit]
      have step : (machine n ε).Step (r.stateAt time) a s := run.2 time a s hit
      cases step with
      | init j u =>
        apply unchanged
        · classical
          simp only [register, atS]
          unfold StoppingSchedule.Machine.input
          split <;> rfl
        · simp [Published, AtInstruction, Takes, Occurs, hit, owner]
      | stop j =>
        exact unchanged (by simp only [register, atS]; rfl)
          (by simp [Published, AtInstruction, Takes, Occurs, hit, owner])
      | run j started live =>
        have noWrite (opNo : ∀ v' next,
            stepOp ε j (control r time j) ≠ .write (i, phase) v' next) :
            ¬ Published r time i phase v := by
          rintro ⟨⟨⟨a, ⟨s, sameHit⟩, who⟩, alive, counter⟩, value⟩
          have label := congrArg Prod.fst (Option.some.inj (sameHit.symm.trans hit))
          have eq : i = j := by
            change a = (machine n ε).action (r.stateAt time).data j at label
            rw [label, (machine n ε).owner_action] at who
            exact (Option.some.inj who).symm
          subst j
          exact opNo _ _ (writeAt_phase alive counter)
        have expose : register r (time + 1) (i, phase) =
            ((program n ε).stepConfig (r.stateAt time).data j).heap (i, phase) := by
          rw [register, atS]
          rfl
        cases op : stepOp ε j ((r.stateAt time).data.locals j) with
        | read addr resume =>
          exact unchanged (by rw [expose]; simp [Program.stepConfig, program, op, register])
            (noWrite (by simp [control, op]))
        | decide value resume =>
          exact unchanged (by rw [expose]; simp [Program.stepConfig, program, op, register])
            (noWrite (by simp [control, op]))
        | noop resume =>
          exact unchanged (by rw [expose]; simp [Program.stepConfig, program, op, register])
            (noWrite (by simp [control, op]))
        | write addr value resume =>
          by_cases address : addr = (i, phase)
          · subst addr
            obtain ⟨alive, eq, counter, valueEq⟩ := write_op_inverse op
            dsimp at eq
            subst j
            have thisStep : AtInstruction r time i (phase * phaseLength n) :=
              ⟨⟨_, ⟨_, hit⟩, (machine n ε).owner_action _ _⟩, alive, counter⟩
            rw [expose]
            simp only [Program.stepConfig, program, op, Function.update_self]
            rw [valueEq, Option.some.injEq]
            constructor
            · intro same
              exact ⟨time, by omega, thisStep, same⟩
            · rintro ⟨t, _, prior, same⟩
              obtain rfl := instruction_unique run users thisStep prior
              exact same
          · exact unchanged (by rw [expose]; simp [Program.stepConfig, program,
              op, register, Function.update_of_ne (Ne.symm address)]) (noWrite (by simp [control, op, address]))


private theorem stepConfig_read_journal (c : MemoryConfig n) (i : Fin n)
    (pos : Nat) (ne : pos ≠ (c.locals i).pc) :
    (((program n ε).stepConfig c i).locals i).reads pos = (c.locals i).reads pos := by
  classical
  let s := c.locals i
  let off := s.pc % phaseLength n
  by_cases done : s.done = true
  · simp [Program.stepConfig, program, stepOp, s, done]
  by_cases write : off = 0
  · simp [Program.stepConfig, program, stepOp, s, off, done, write]
  by_cases current : off - 1 < n
  · simp [Program.stepConfig, program, stepOp, s, off, done, write, current, Function.update_of_ne ne]
  by_cases next : off - 1 - n < n
  · simp [Program.stepConfig, program, stepOp, s, off, done, write, current, next, Function.update_of_ne ne]
  by_cases prev : off - 1 - n - n < n
  · simp [Program.stepConfig, program, stepOp, s, off, done, write, current, next, prev, Function.update_of_ne ne]
  by_cases dec : stopGuard n ε s (s.pc / phaseLength n) <;>
    simp [Program.stepConfig, program, stepOp, s, off, done, write, current, next, prev, dec]

theorem recorded_read {r : Run n} (run : r.IsExecution (machine n ε).system)
    {i : Fin n} {t pc : Nat} (instruction : AtInstruction r t i pc)
    {addr : Address n}
    (op : stepOp ε i (control r t i) = .read addr (recordRead (control r t i))) :
    (control r (t + 1) i).reads pc = register r t addr := by
  unfold control at op ⊢
  rw [config_after_takes run instruction.1]
  have counter : ((r.stateAt t).data.locals i).pc = pc := instruction.2.2
  simp [Program.stepConfig, program, op, recordRead, counter, register]

theorem journal_persists {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system)) {i : Fin n} {pos t u : Nat}
    (before : t ≤ u) (read : pos < (control r t i).pc) :
    (control r u i).reads pos = (control r t i).reads pos := by
  induction before with
  | refl => rfl
  | @step u before ih =>
    rw [← ih]
    have lt : pos < (control r u i).pc := lt_of_lt_of_le read (pc_mono run users i before)
    have nonzero : (control r u i).pc ≠ 0 := by omega
    cases hit : r.events.get? u with
    | none => simp [control, Path.stateAt, hit]
    | some event =>
      obtain ⟨a, s⟩ := event
      have atS : r.stateAt (u + 1) = s := by simp [Path.stateAt, hit]
      have step : (machine n ε).Step (r.stateAt u) a s := run.2 u a s hit
      by_cases own : owner a = some i
      · have taken : Takes r u i := ⟨a, ⟨s, hit⟩, own⟩
        simp only [control, config_after_takes run taken]
        exact stepConfig_read_journal (ε := ε) _ _ _ (by exact ne_of_lt lt)
      · have noInit (v : ℝ) : a ≠ .init i v := by
          intro eq
          subst a
          exact nonzero (control_not_inited run (fresh_input run users ⟨s, hit⟩))
        simp only [control, atS, control_of_other_step step own noInit]

theorem earlier_read_in_journal {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t u pc : Nat} (instruction : AtInstruction r t i pc) (before : t < u)
    {addr : Address n}
    (op : stepOp ε i (control r t i) = .read addr (recordRead (control r t i))) :
    (control r u i).reads pc = register r t addr := by
  have increment : (control r (t + 1) i).pc = pc + 1 := by
    rw [instruction_age run users, instruction.2.2, ite_eq_left instruction]
  rw [journal_persists run users before (show pc < (control r (t + 1) i).pc by omega)]
  exact recorded_read run instruction op


theorem estimate_at_check {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t u phase : Nat}
    (written : AtInstruction r t i (phase * phaseLength n))
    (check : AtInstruction r u i (checkPc n phase)) :
    (control r u i).estimate = (control r t i).estimate := by
  have lt : t < u := instruction_before run users written check (by unfold checkPc; omega)
  have started := (takes_step run.2 written.1).2.1
  have all (k : Nat) (after : t ≤ k) (before : k ≤ u) :
      (control r k i).estimate = (control r t i).estimate := by
    induction after with
    | refl => rfl
    | @step k after ih =>
      have earlier : k < u := before
      rw [← ih (Nat.le_of_lt earlier)]
      cases hit : r.events.get? k with
      | none => simp [control, Path.stateAt, hit]
      | some event =>
        obtain ⟨a, s⟩ := event
        have post : r.stateAt (k + 1) = s := by simp [Path.stateAt, hit]
        have step : (machine n ε).Step (r.stateAt k) a s := run.2 k a s hit
        by_cases own : owner a = some i
        · have taken : Takes r k i := ⟨a, ⟨s, hit⟩, own⟩
          rw [control, config_after_takes run taken]
          cases done : (control r k i).done with
          | true => rw [stepConfig_unchanged_done _ _ done]; rfl
          | false =>
            have lower : phase * phaseLength n ≤ (control r k i).pc :=
              written.2.2 ▸ pc_mono run users i after
            have upper : (control r k i).pc ≤ checkPc n phase :=
              check.2.2 ▸ pc_mono run users i earlier.le
            have strict : (control r k i).pc < checkPc n phase := by
              apply lt_of_le_of_ne upper
              intro eq
              exact (Nat.ne_of_lt earlier) (instruction_unique run users ⟨taken, done, eq⟩ check)
            exact estimate_step_before_check _ _ lower strict
        · have noInit (value : ℝ) : a ≠ .init i value := by
            intro eq
            subst a
            exact fresh_input run users ⟨s, hit⟩ ((machine n ε).inited_mono run.2 after started)
          simp only [control, post, control_of_other_step step own noInit]
  exact all u lt.le le_rfl

theorem check_before_successor {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t phase : Nat}
    (writes : AtInstruction r t i ((phase + 1) * phaseLength n)) :
    ∃ u < t, AtInstruction r u i (checkPc n phase) ∧
      ¬ stopGuard n ε (control r u i) phase ∧
      (control r t i).estimate = chooseEstimate n (control r u i) phase := by
  classical
  have nextPc : (phase + 1) * phaseLength n = checkPc n phase + 1 := by
    rw [Nat.add_mul]
    unfold checkPc phaseLength
    omega
  obtain ⟨u, before, check⟩ := performed_at_smaller_pc run users
    (i := i) (t := t) (pc := checkPc n phase) (by rw [writes.2.2, nextPc]; omega)
  have stable := control_between_instructions run users check (nextPc ▸ writes)
  have op := checkAt_phase (ε := ε) (i := i) check.2.1 check.2.2
  change stepOp ε i ((r.stateAt u).data.locals i) = _ at op
  have after := config_after_takes run check.1
  have localAfter := congrArg (fun d : MemoryConfig n => d.locals i) after
  change control r (u + 1) i = _ at localAfter
  rw [stable] at localAfter
  simp only [Program.stepConfig, program, op] at localAfter
  by_cases guard : stopGuard n ε (control r u i) phase
  · simp only [ite_eq_left guard, Function.update_self] at localAfter
    have bad := congrArg Local.done localAfter
    simp [writes.2.1] at bad
  · exact ⟨u, before, check, guard, by
      simp only [ite_eq_right guard, Function.update_self] at localAfter
      exact congrArg Local.estimate localAfter⟩

/-- Any visible decision comes from the local decision instruction. -/
theorem output_of_decision {r : Run n} (run : r.IsExecution (machine n ε).system)
    {i : Fin n} {t : Nat} {v : ℝ} (dec : Occurs r t (.decide i v)) :
    (program n ε).stepDecision (r.stateAt t).data i = some v := by
  obtain ⟨s, hit⟩ := dec
  have controlled : Takes r t i := ⟨_, ⟨s, hit⟩, rfl⟩
  have action := congrArg Prod.fst
    (Option.some.inj ((takes_step run.2 controlled).1.symm.trans hit))
  exact ((machine n ε).action_eq_decide (r.stateAt t).data i i v).1 action |>.2

theorem decision_instruction {r : Run n} (run : r.IsExecution (machine n ε).system)
    {i : Fin n} {t : Nat} {v : ℝ} (dec : Occurs r t (.decide i v)) :
    ∃ phase, AtInstruction r t i (checkPc n phase) ∧
      (control r t i).estimate = v ∧ stopGuard n ε (control r t i) phase := by
  have takes : Takes r t i := ⟨_, dec, rfl⟩
  have output := output_of_decision run dec
  rw [Program.stepDecision_eq_op_decision] at output
  have localTest := decision_test (ε := ε) (s := control r t i) output
  exact ⟨_, ⟨takes, localTest.1, localTest.2.1⟩, localTest.2.2⟩

theorem input_of_controlled {r : Run n} (run : r.IsExecution (machine n ε).system)
    {i : Fin n} {t : Nat} (takes : Takes r t i) :
    ∃ j < t, ∃ value, Occurs r j (.init i value) := by
  obtain ⟨j, before, value, input, _⟩ :=
    input_before_of_inited run (takes_step run.2 takes).2.1
  exact ⟨j, before, value, input⟩

private theorem input_installs_data {s s' : State n} {a : Action n ℝ} {i : Fin n} {v : ℝ}
    (step : (machine n ε).Step s a s') (input : a = .init i v) (live : i ∉ s.stopped) :
    i ∈ s'.inited ∧ s'.data.locals i = initialLocal v := by
  classical
  cases step with
  | init j value =>
    cases input
    simp [StoppingSchedule.Machine.input, Program.stoppingMachine, program, live]
  | stop => cases input
  | run j _ _ =>
    have owns := (machine n ε).owner_action s.data j
    rw [input] at owns
    cases owns

theorem input_installs_at {r : Run n} (run : r.IsExecution (machine n ε).system)
    {i : Fin n} {t : Nat} {v : ℝ} (input : Occurs r t (.init i v))
    (live : i ∉ (r.stateAt t).stopped) :
    i ∈ (r.stateAt (t + 1)).inited ∧ control r (t + 1) i = initialLocal v := by
  obtain ⟨s, hit⟩ := input
  have post : r.stateAt (t + 1) = s := by simp [Path.stateAt, hit]
  simp only [control, post]
  exact input_installs_data (run.2 t _ s hit) rfl live

theorem initial_publication_from_input {r : Run n}
    (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    {i : Fin n} {t : Nat} {v : ℝ} (pub : Published r t i 0 v) :
    ∃ u < t, Occurs r u (.init i v) := by
  obtain ⟨u, before, value, input, live⟩ :=
    input_before_of_inited run (takes_step run.2 pub.1.1).2.1
  obtain ⟨started, stateAtInput⟩ := input_installs_at run input live
  have zero : (control r (u + 1) i).pc = (control r t i).pc := by
    rw [stateAtInput, pub.1.2.2]
    simp [initialLocal]
  have same := control_eq_after_inited_of_pc_eq run users before started zero
  have valueEq : value = v := by rw [← pub.2, ← same, stateAtInput]; rfl
  exact ⟨u, before, valueEq ▸ input⟩

theorem done_iff_decided {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    (i : Fin n) (t : Nat) :
    (control r t i).done = true ↔ ∃ u < t, ∃ v, Occurs r u (.decide i v) := by
  induction t with
  | zero =>
    have origin : r.start = (machine n ε).start := run.1
    simp [control, Path.stateAt, origin, StoppingSchedule.Machine.start,
      Program.stoppingMachine, Program.initConfig, program, initialLocal]
  | succ t ih =>
    have extend (h : ∃ u < t, ∃ v, Occurs r u (.decide i v)) :
        ∃ u < t + 1, ∃ v, Occurs r u (.decide i v) := by
      obtain ⟨u, before, v, dec⟩ := h
      exact ⟨u, by omega, v, dec⟩
    have noDec (no : ∀ v, ¬ Occurs r t (.decide i v)) :
        (∃ u < t + 1, ∃ v, Occurs r u (.decide i v)) ↔
          ∃ u < t, ∃ v, Occurs r u (.decide i v) := by
      refine ⟨?_, extend⟩
      rintro ⟨u, before, v, dec⟩
      have ne : u ≠ t := by rintro rfl; exact no _ dec
      exact ⟨u, by omega, v, dec⟩
    cases hit : r.events.get? t with
    | none =>
      rw [noDec (by simp [Occurs, hit])]
      simpa [control, Path.stateAt, hit] using ih
    | some event =>
      obtain ⟨a, s⟩ := event
      have post : r.stateAt (t + 1) = s := by simp [Path.stateAt, hit]
      rw [control, post]
      have executed : (machine n ε).Step (r.stateAt t) a s := run.2 t a s hit
      by_cases own : owner a = some i
      · have takes : Takes r t i := ⟨a, ⟨s, hit⟩, own⟩
        rw [← post, config_after_takes run takes, done_step_iff, ← show
          (control r t i).done = ((r.stateAt t).data.locals i).done by rfl, ih]
        have isDecision (v : ℝ) :
            Occurs r t (.decide i v) ↔ (program n ε).stepDecision (r.stateAt t).data i = some v := by
          unfold Occurs
          rw [(takes_step run.2 takes).1]
          simp only [ Option.some.injEq, Prod.mk.injEq, exists_eq_right']
          exact Iff.trans ((machine n ε).action_eq_decide (r.stateAt t).data i i v)
            (by simp [Program.stoppingMachine])
        constructor
        · rintro (earlier | ⟨v, dec⟩)
          · exact extend earlier
          · exact ⟨t, by omega, v, (isDecision v).2 dec⟩
        · rintro ⟨u, before, v, dec⟩
          by_cases same : u = t
          · subst u
            exact Or.inr ⟨v, (isDecision v).1 dec⟩
          · exact Or.inl ⟨u, by omega, v, dec⟩
      · have no : ∀ v, ¬ Occurs r t (.decide i v) := by
          intro v dec
          obtain ⟨s', wrong⟩ := dec
          have same := congrArg Prod.fst (Option.some.inj (hit.symm.trans wrong))
          change a = .decide i v at same
          apply own
          rw [same]
          rfl
        rw [noDec no]
        have noneEarlier (noStart : i ∉ (r.stateAt t).inited) :
            ¬ (∃ u < t, ∃ v, Occurs r u (.decide i v)) := by
          rintro ⟨u, before, v, dec⟩
          have taken : Takes r u i := ⟨_, dec, rfl⟩
          have started := (takes_step run.2 taken).2.1
          exact noStart ((machine n ε).inited_mono run.2 before.le started)
        by_cases isInput : ∃ v, a = .init i v
        · obtain ⟨v, eq⟩ := isInput
          have input : Occurs r t (.init i v) := ⟨s, eq ▸ hit⟩
          have missing := noneEarlier (fresh_input run users input)
          by_cases stopped : i ∈ (r.stateAt t).stopped
          · have same : s = r.stateAt t := by
              have actual := run.2 t _ s (eq ▸ hit)
              -- The input transition has a fixed post-state.
              subst a
              have onlyInput : ∀ {a s'}, (machine n ε).Step (r.stateAt t) a s' →
                  a = .init i v → s' = (machine n ε).input (r.stateAt t) i v := by
                intro a s' step eq
                cases step with
                | init j value => cases eq; rfl
                | stop => cases eq
                | run j _ _ =>
                  have owns := (machine n ε).owner_action (r.stateAt t).data j
                  rw [eq] at owns
                  cases owns
              rw [onlyInput actual rfl, StoppingSchedule.Machine.input, ite_eq_left stopped]
            rw [same]
            exact ih
          · have init := input_installs_data executed eq stopped
            rw [init.2]
            simp [initialLocal, missing]
        · have stable := control_of_other_step executed own (by
            intro v eq
            exact isInput ⟨v, eq⟩)
          rw [stable]
          exact ih

end DistributedAlgorithms.SharedMemory.ApproximateAgreement

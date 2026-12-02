import DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory
open DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
open DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure
open DistributedAlgorithms.SharedMemory.StoppingSchedule

namespace ReadWriteWaitFreeCheck

/-- Actor 0 writes a fixed value. Actor 1 reads the same cell.
Both begin in local state zero. -/
def program : Program 2 Unit Nat Nat where
  initState _ _ := 0
  initHeap _ := 3
  stepOp i _ :=
    if i = 0 then .write () 7 1
    else .read () id

def initial := program.initConfig (fun _ => false)

theorem read_preserves_heap : (program.stepConfig initial 1).heap () = 3 := rfl

theorem order_changes_read :
    (program.stepConfig initial 1).locals 1 = 3 ∧
    (program.stepConfig (program.stepConfig initial 0) 1).locals 1 = 7 := ⟨rfl, rfl⟩

theorem write_has_no_old_value_response :
    (program.stepConfig initial 0).locals 0 = 1 ∧
    (program.stepConfig {initial with heap := fun _ => 23} 0).locals 0 = 1 := ⟨rfl, rfl⟩

theorem primitive_access_labels :
    (program.stepConfig initial 0).heap () = 7 ∧
    (program.stepConfig initial 1).heap () = 3 ∧
    program.stepEvent initial 0 = .write 0 () 7 ∧
    program.stepEvent initial 1 = .read 1 () 3 := ⟨rfl, rfl, rfl, rfl⟩

/-- Toy single-schedule evidence: the trace adapter realizes a single constructed
schedule fairly, with actor 0 surviving. -/
theorem solo_schedule_is_fair :
    let cuts := Machine.finiteCuts (Schedule.const (0 : Fin 2))
    (program.stoppingMachine.path (fun _ => false) cuts).IsFairExecution
      program.stoppingMachine.tasks ∧
    ¬ DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.Stopped
      (program.stoppingMachine.trace (fun _ => false) cuts) 0 :=
  ⟨program.stoppingMachine.path_fair ..,
    program.stoppingMachine.cofinal_survives _ _ (cofinal_const 0)⟩

/-! ### Input-guard check: reject locally controlled runs before `.init` -/

/-- No locally controlled task is enabled at `Machine.start` before `.init`. -/
theorem no_run_before_init {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]
    (P : Program n Addr Val Local) (i : Fin n) :
    ¬ P.stoppingMachine.tasks.Enabled i P.stoppingMachine.start :=
  P.stoppingMachine.disabled_of_not_inited (by simp [Machine.start])

/-- Concrete rejection of a `Step.run` transition from `Machine.start` before `.init`. -/
theorem no_local_step_from_start (i : Fin 2) (t : State 2 (Config 2 Unit Nat Nat)) :
    ¬ program.stoppingMachine.Step program.stoppingMachine.start
        (program.stoppingMachine.action program.stoppingMachine.start.data i) t := by
  intro h
  exact no_run_before_init program i ⟨_, t, program.stoppingMachine.owner_action _ i, h⟩

/-! ### Full all-trace positive witness at `n = 1` -/

/-- Local phases for the deterministic singleton read/write witness:
uninitialized runs are rejected by `StoppingSchedule.State.inited`, `.init 0 b`
loads `ready b`, the first local step emits `.decide 0 b` and enters `done`,
and subsequent local steps perform internal `.noop` transitions. -/
inductive SingletonLocal where
  | ready (v : Bool)
  | done
  deriving DecidableEq

def singletonProgram : Program 1 Unit Unit SingletonLocal where
  initState _ b := .ready b
  initHeap _ := ()
  stepOp _ s :=
    match s with
    | .ready v => .decide v .done
    | .done => .noop .done

abbrev singletonMachine := singletonProgram.stoppingMachine

theorem singleton_no_decide_before_init (v : Bool)
    (t : State 1 (Config 1 Unit Unit SingletonLocal)) :
    ¬ singletonMachine.Step singletonMachine.start (.decide 0 v) t := by
  intro h
  exact no_run_before_init singletonProgram 0 ⟨.decide 0 v, t, rfl, h⟩

private theorem fin1_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (by have := i.isLt; omega)

private theorem singleton_config_eq (c : Config 1 Unit Unit SingletonLocal) (q : SingletonLocal)
    (h : c.locals 0 = q) :
    c = ⟨fun _ => q, fun _ => ()⟩ := by
  apply Config.ext
  · funext i
    rw [fin1_eq_zero i, h]
  · funext _
    rfl

private theorem singleton_output_ready (c : Config 1 Unit Unit SingletonLocal) (v : Bool)
    (h : c.locals 0 = .ready v) :
    singletonMachine.output c 0 = some v := by
  rw [singleton_config_eq c (.ready v) h]
  cases v <;> rfl

private theorem singleton_output_done (c : Config 1 Unit Unit SingletonLocal)
    (h : c.locals 0 = .done) :
    singletonMachine.output c 0 = none := by
  rw [singleton_config_eq c .done h]
  rfl

private theorem singleton_advance_ready (c : Config 1 Unit Unit SingletonLocal) (v : Bool)
    (h : c.locals 0 = .ready v) :
    (singletonMachine.advance c 0).locals 0 = .done := by
  rw [singleton_config_eq c (.ready v) h]
  cases v <;> rfl

private theorem singleton_advance_done (c : Config 1 Unit Unit SingletonLocal)
    (h : c.locals 0 = .done) :
    (singletonMachine.advance c 0).locals 0 = .done := by
  rw [singleton_config_eq c .done h]
  rfl

private theorem singleton_action_ready (c : Config 1 Unit Unit SingletonLocal) (v : Bool)
    (h : c.locals 0 = .ready v) :
    singletonMachine.action c 0 = .decide 0 v := by
  simp [Machine.action, singleton_output_ready c v h]

private theorem singleton_action_done (c : Config 1 Unit Unit SingletonLocal)
    (h : c.locals 0 = .done) :
    singletonMachine.action c 0 = .access 0 := by
  simp [Machine.action, singleton_output_done c h]

private theorem singleton_receive (c : Config 1 Unit Unit SingletonLocal) (b : Bool) :
    (singletonMachine.receive c 0 b).locals 0 = .ready b := by
  simp [singletonMachine, Program.stoppingMachine, singletonProgram]

private abbrev SingletonPath :=
  Path (State 1 (Config 1 Unit Unit SingletonLocal))
    (DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.Action 1 Bool)

private def SingletonInv (r : SingletonPath) (k : Nat) : Prop :=
  ((0 : Fin 1) ∈ (r.stateAt k).inited →
    ∃ m < k, ∃ u t, r.events.get? m = some (.init 0 u, t)) ∧
  (∀ v, (0 : Fin 1) ∈ (r.stateAt k).inited → (r.stateAt k).data.locals 0 = .ready v →
    ∃ m < k, ∃ t, r.events.get? m = some (.init 0 v, t)) ∧
  (∀ j < k, ∀ v t, r.events.get? j = some (.decide 0 v, t) →
    (0 : Fin 1) ∈ (r.stateAt k).inited ∧ (r.stateAt k).data.locals 0 = .done)

private theorem singleton_inv {r : SingletonPath}
    (run : r.IsExecution singletonMachine.system)
    (hw : DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.UserWellFormed
      (r.observable singletonMachine.system)) :
    ∀ k, SingletonInv r k := by
  intro k
  induction k with
  | zero =>
    have h0 : r.stateAt 0 = singletonMachine.start := run.1
    refine ⟨?_, ?_, ?_⟩
    · intro hi
      rw [h0] at hi
      simp [Machine.start] at hi
    · intro _ hi _
      rw [h0] at hi
      simp [Machine.start] at hi
    · intro j hj
      exact False.elim (Nat.not_lt_zero j hj)
  | succ k ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    unfold SingletonInv
    cases he : r.events.get? k with
    | none =>
      have hs : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, he]
      rw [hs]
      refine ⟨?_, ?_, ?_⟩
      · intro hi
        obtain ⟨m, hm, u, t, hmt⟩ := ih1 hi
        exact ⟨m, Nat.lt_succ_of_lt hm, u, t, hmt⟩
      · intro v hi hloc
        obtain ⟨m, hm, t, hmt⟩ := ih2 v hi hloc
        exact ⟨m, Nat.lt_succ_of_lt hm, t, hmt⟩
      · intro j hj v t hjt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact ih3 j hlt v t hjt
        · rw [he] at hjt
          cases hjt
    | some p =>
      rcases p with ⟨a, t⟩
      have hs : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
      have step : singletonMachine.Step (r.stateAt k) a t := run.2 k a t he
      rw [hs]
      generalize hsk : r.stateAt k = s at step ih1 ih2 ih3
      cases step with
      | init i b =>
        have hi := fin1_eq_zero i
        subst hi
        by_cases hstop : (0 : Fin 1) ∈ s.stopped
        · have htin : singletonMachine.input s 0 b = s := by
            simp [Machine.input, hstop]
          rw [htin]
          refine ⟨?_, ?_, ?_⟩
          · intro hin
            obtain ⟨m, hm, u, t', hmt⟩ := ih1 hin
            exact ⟨m, Nat.lt_succ_of_lt hm, u, t', hmt⟩
          · intro v hin hloc
            obtain ⟨m, hm, t', hmt⟩ := ih2 v hin hloc
            exact ⟨m, Nat.lt_succ_of_lt hm, t', hmt⟩
          · intro j hj v t' hjt
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
            · exact ih3 j hlt v t' hjt
            · rw [he] at hjt
              cases hjt
        · have htin : singletonMachine.input s 0 b =
              { s with data := singletonMachine.receive s.data 0 b,
                       inited := insert 0 s.inited } := by
            simp [Machine.input, hstop]
          rw [htin]
          refine ⟨?_, ?_, ?_⟩
          · intro _
            exact ⟨k, Nat.lt_succ_self k, b, _, he⟩
          · intro v _ hloc
            change (singletonMachine.receive s.data 0 b).locals 0 = .ready v at hloc
            rw [singleton_receive s.data b] at hloc
            cases hloc
            exact ⟨k, Nat.lt_succ_self k, _, he⟩
          · intro j hj v t' hjt
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
            · obtain ⟨hin, _⟩ := ih3 j hlt v t' hjt
              obtain ⟨m, hm, u, t'', hmt⟩ := ih1 hin
              have hmk := singletonMachine.init_unique_of_userWellFormed hw hmt he
              omega
            · rw [he] at hjt
              cases hjt
      | stop _ =>
        refine ⟨?_, ?_, ?_⟩
        · intro hin
          obtain ⟨m, hm, u, t', hmt⟩ := ih1 hin
          exact ⟨m, Nat.lt_succ_of_lt hm, u, t', hmt⟩
        · intro v hin hloc
          obtain ⟨m, hm, t', hmt⟩ := ih2 v hin hloc
          exact ⟨m, Nat.lt_succ_of_lt hm, t', hmt⟩
        · intro j hj v t' hjt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · exact ih3 j hlt v t' hjt
          · rw [he] at hjt
            cases hjt
      | run i hin _ =>
        have hi := fin1_eq_zero i
        subst hi
        have hdone : (singletonMachine.advance s.data 0).locals 0 = .done := by
          cases hloc : s.data.locals 0 with
          | ready v => exact singleton_advance_ready s.data v hloc
          | done => exact singleton_advance_done s.data hloc
        refine ⟨?_, ?_, ?_⟩
        · intro _
          obtain ⟨m, hm, u, t', hmt⟩ := ih1 hin
          exact ⟨m, Nat.lt_succ_of_lt hm, u, t', hmt⟩
        · intro v _ hloc
          change (singletonMachine.advance s.data 0).locals 0 = .ready v at hloc
          rw [hdone] at hloc
          cases hloc
        · intro _ _ _ _ _
          exact ⟨hin, hdone⟩

private theorem singleton_decide_facts {r : SingletonPath}
    (run : r.IsExecution singletonMachine.system)
    (hw : DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.UserWellFormed
      (r.observable singletonMachine.system))
    {j : Nat} {v : Bool} {t : State 1 (Config 1 Unit Unit SingletonLocal)}
    (hj : r.events.get? j = some (.decide 0 v, t)) :
    (∃ m < j, ∃ t', r.events.get? m = some (.init 0 v, t')) ∧
    (∀ j' < j, ∀ u t', r.events.get? j' ≠ some (.decide 0 u, t')) := by
  rcases singleton_inv run hw j with ⟨_, hinv2, hinv3⟩
  have step : singletonMachine.Step (r.stateAt j) (.decide 0 v) t := run.2 j (.decide 0 v) t hj
  generalize hsj : r.stateAt j = s at step hinv2 hinv3
  generalize ha : (DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.Action.decide
    (0 : Fin 1) v) = a at step
  cases step with
  | init _ _ => cases ha
  | stop _ => cases ha
  | run i hin _ =>
    have hi := fin1_eq_zero i
    subst hi
    cases hloc : s.data.locals 0 with
    | done =>
      rw [singleton_action_done s.data hloc] at ha
      cases ha
    | ready v₀ =>
      rw [singleton_action_ready s.data v₀ hloc] at ha
      cases ha
      refine ⟨hinv2 v hin hloc, ?_⟩
      intro j' hj' u t' hdec
      have hdone := (hinv3 j' hj' u t' hdec).2
      rw [hloc] at hdone
      cases hdone

private theorem singleton_trace_safety
    {w : Word (DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.Action 1 Bool)}
    (tr : IsTrace singletonMachine.system w)
    (hw : DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.UserWellFormed w) :
    DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.TraceSafety w := by
  obtain ⟨r, run, rfl⟩ := tr
  have unique_dec : ∀ {k m : Nat} {i : Fin 1} {u v : Bool},
      (r.observable singletonMachine.system).get? k = some (.decide i u) →
      (r.observable singletonMachine.system).get? m = some (.decide i v) →
      k = m := by
    intro k m i u v hk hm
    have hi := fin1_eq_zero i
    subst hi
    obtain ⟨j₁, rfl, t₁, hj₁⟩ :=
      (singletonMachine.observable_get?_iff (r := r) (a := .decide 0 u) rfl k).1 hk
    obtain ⟨j₂, rfl, t₂, hj₂⟩ :=
      (singletonMachine.observable_get?_iff (r := r) (a := .decide 0 v) rfl m).1 hm
    rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact False.elim ((singleton_decide_facts run hw hj₂).2 j₁ hlt u t₁ hj₁)
    · rfl
    · exact False.elim ((singleton_decide_facts run hw hj₁).2 j₂ hgt v t₂ hj₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i v hk
    have hi := fin1_eq_zero i
    subst hi
    obtain ⟨j, rfl, t, hj⟩ :=
      (singletonMachine.observable_get?_iff (r := r) (a := .decide 0 v) rfl k).1 hk
    obtain ⟨m, hm, t', hmt⟩ := (singleton_decide_facts run hw hj).1
    refine ⟨singletonMachine.visibleCount r m,
      singletonMachine.visibleCount_lt (a := .init 0 v) rfl hmt hm, v, ?_⟩
    exact (singletonMachine.observable_get?_iff (r := r) (a := .init 0 v) rfl _).2
      ⟨m, rfl, t', hmt⟩
  · intro k m i u v hk hm
    exact unique_dec hk hm
  · intro k m i j u v hk hm
    have hi := fin1_eq_zero i
    have hj := fin1_eq_zero j
    subst hi
    subst hj
    have hkm := unique_dec hk hm
    subst hkm
    rw [hk] at hm
    cases hm
    rfl
  · intro v₀ allEq k i v hk
    have hi := fin1_eq_zero i
    subst hi
    obtain ⟨j, rfl, t, hj⟩ :=
      (singletonMachine.observable_get?_iff (r := r) (a := .decide 0 v) rfl k).1 hk
    obtain ⟨m, _, t', hmt⟩ := (singleton_decide_facts run hw hj).1
    have hobs : (r.observable singletonMachine.system).get? (singletonMachine.visibleCount r m) =
        some (.init 0 v) :=
      (singletonMachine.observable_get?_iff (r := r) (a := .init 0 v) rfl _).2 ⟨m, rfl, t', hmt⟩
    exact allEq hobs

private theorem singleton_not_stopped {r : SingletonPath}
    (run : r.IsExecution singletonMachine.system)
    (hns : ∀ m t, r.events.get? m ≠ some (.stop 0, t)) :
    ∀ m, (0 : Fin 1) ∉ (r.stateAt m).stopped := by
  intro m
  induction m with
  | zero =>
    have initial : r.stateAt 0 = singletonMachine.start := run.1
    rw [initial]
    simp [Machine.start]
  | succ m ih =>
    cases he : r.events.get? m with
    | none =>
      have hs : r.stateAt (m + 1) = r.stateAt m := by simp [Path.stateAt, he]
      rw [hs]
      exact ih
    | some p =>
      rcases p with ⟨a, t⟩
      have hs : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      have step : singletonMachine.Step (r.stateAt m) a t := run.2 m a t he
      rw [hs]
      generalize hsm : r.stateAt m = s at step ih
      cases step with
      | init i b =>
        have hi := fin1_eq_zero i
        subst hi
        simp [Machine.input, ih]
      | stop i =>
        have hi := fin1_eq_zero i
        subst hi
        exact False.elim (hns m _ he)
      | run _ _ _ =>
        exact ih

private theorem singleton_after_init {r : SingletonPath}
    (run : r.IsExecution singletonMachine.system)
    {j₀ : Nat} {v₀ : Bool} {t₀ : State 1 (Config 1 Unit Unit SingletonLocal)}
    (hj₀ : r.events.get? j₀ = some (.init 0 v₀, t₀))
    (hlive : (0 : Fin 1) ∉ (r.stateAt j₀).stopped) :
    (0 : Fin 1) ∈ (r.stateAt (j₀ + 1)).inited ∧
    (r.stateAt (j₀ + 1)).data.locals 0 = .ready v₀ := by
  have hs : r.stateAt (j₀ + 1) = t₀ := by simp [Path.stateAt, hj₀]
  have step : singletonMachine.Step (r.stateAt j₀) (.init 0 v₀) t₀ :=
    run.2 j₀ (.init 0 v₀) t₀ hj₀
  rw [hs]
  generalize hsj : r.stateAt j₀ = s at step hlive
  generalize ha : (DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.Action.init
    (0 : Fin 1) v₀) = a at step
  cases step with
  | init i b =>
    cases ha
    have htin : singletonMachine.input s 0 v₀ =
        { s with data := singletonMachine.receive s.data 0 v₀,
                 inited := insert 0 s.inited } := by
      simp [Machine.input, hlive]
    rw [htin]
    exact ⟨Or.inl rfl, singleton_receive s.data v₀⟩
  | stop _ => cases ha
  | run i _ _ =>
    have hi := fin1_eq_zero i
    subst hi
    cases hloc : s.data.locals 0 with
    | ready v =>
      rw [singleton_action_ready s.data v hloc] at ha
      cases ha
    | done =>
      rw [singleton_action_done s.data hloc] at ha
      cases ha

private theorem singleton_ready_or_decided {r : SingletonPath}
    (run : r.IsExecution singletonMachine.system)
    (hw : DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.UserWellFormed
      (r.observable singletonMachine.system))
    {j₀ : Nat} {v₀ : Bool} {t₀ : State 1 (Config 1 Unit Unit SingletonLocal)}
    (hj₀ : r.events.get? j₀ = some (.init 0 v₀, t₀))
    (hlive : (0 : Fin 1) ∉ (r.stateAt j₀).stopped) :
    ∀ d, (r.stateAt (j₀ + 1 + d)).data.locals 0 = .ready v₀ ∨
      ∃ j < j₀ + 1 + d, ∃ v t, r.events.get? j = some (.decide 0 v, t) := by
  intro d
  induction d with
  | zero =>
    exact Or.inl (singleton_after_init run hj₀ hlive).2
  | succ d ih =>
    rw [← Nat.add_assoc]
    rcases ih with hready | ⟨j, hj, v, t, hjt⟩
    · cases he : r.events.get? (j₀ + 1 + d) with
      | none =>
        have hs : r.stateAt (j₀ + 1 + d + 1) = r.stateAt (j₀ + 1 + d) := by
          simp [Path.stateAt, he]
        rw [hs]
        exact Or.inl hready
      | some p =>
        rcases p with ⟨a, t⟩
        have hs : r.stateAt (j₀ + 1 + d + 1) = t := by simp [Path.stateAt, he]
        have step : singletonMachine.Step (r.stateAt (j₀ + 1 + d)) a t :=
          run.2 (j₀ + 1 + d) a t he
        rw [hs]
        generalize hsp : r.stateAt (j₀ + 1 + d) = s at step hready
        cases step with
        | init i b =>
          have hi := fin1_eq_zero i
          subst hi
          have heq := singletonMachine.init_unique_of_userWellFormed hw hj₀ he
          omega
        | stop _ =>
          exact Or.inl hready
        | run i _ _ =>
          have hi := fin1_eq_zero i
          subst hi
          rw [singleton_action_ready s.data v₀ hready] at he
          exact Or.inr ⟨j₀ + 1 + d, Nat.lt_succ_self _, v₀, _, he⟩
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, v, t, hjt⟩

private theorem singleton_wait_free_termination
    {w : Word (DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.Action 1 Bool)}
    (tr : IsFairTrace singletonMachine.tasks w)
    (hw : DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.UserWellFormed w) :
    DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.WaitFreeTermination w := by
  obtain ⟨r, fair, rfl⟩ := tr
  have run : r.IsExecution singletonMachine.system := fair.1
  intro allInit i hlive_trace
  have hi := fin1_eq_zero i
  subst hi
  obtain ⟨k₀, v₀, hk₀⟩ := allInit 0
  obtain ⟨j₀, _, t₀, hj₀⟩ :=
    (singletonMachine.observable_get?_iff (r := r) (a := .init 0 v₀) rfl k₀).1 hk₀
  have hns : ∀ m t, r.events.get? m ≠ some (.stop 0, t) := by
    intro m t hm
    apply hlive_trace
    exact ⟨singletonMachine.visibleCount r m,
      (singletonMachine.observable_get?_iff (r := r) (a := .stop 0) rfl _).2 ⟨m, rfl, t, hm⟩⟩
  have hnot_stopped := singleton_not_stopped run hns
  have hinited0 : (0 : Fin 1) ∈ (r.stateAt (j₀ + 1)).inited :=
    (singleton_after_init run hj₀ (hnot_stopped j₀)).1
  have henabled : ∀ m, j₀ + 1 ≤ m → singletonMachine.tasks.Enabled (0 : Fin 1) (r.stateAt m) := by
    intro m hm
    exact singletonMachine.enabled_of_inited_not_stopped
      (singletonMachine.inited_mono run.2 hm hinited0) (hnot_stopped m)
  have hoccurs : ∃ m ≥ j₀ + 1, r.TaskOccurs singletonMachine.tasks (0 : Fin 1) m := by
    rcases fair.2 (0 : Fin 1) with hinf | hdis
    · exact hinf (j₀ + 1)
    · obtain ⟨m, hm, hne⟩ := hdis (j₀ + 1)
      exact False.elim (hne (henabled m hm))
  obtain ⟨m, hm, a, t, hmt, hown⟩ := hoccurs
  change DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.owner a = some 0 at hown
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases singleton_ready_or_decided run hw hj₀ (hnot_stopped j₀) d with hready | ⟨j, _, v, t', hjt⟩
  · have step : singletonMachine.Step (r.stateAt (j₀ + 1 + d)) a t :=
      run.2 (j₀ + 1 + d) a t hmt
    generalize hsm : r.stateAt (j₀ + 1 + d) = s at step hready
    cases step with
    | init _ _ => cases hown
    | stop _ => cases hown
    | run q _ _ =>
      have hq := fin1_eq_zero q
      subst hq
      rw [singleton_action_ready s.data v₀ hready] at hmt
      exact ⟨singletonMachine.visibleCount r (j₀ + 1 + d), v₀,
        (singletonMachine.observable_get?_iff (r := r) (a := .decide 0 v₀) rfl _).2
          ⟨j₀ + 1 + d, rfl, _, hmt⟩⟩
  · exact ⟨singletonMachine.visibleCount r j, v,
      (singletonMachine.observable_get?_iff (r := r) (a := .decide 0 v) rfl _).2
        ⟨j, rfl, t', hjt⟩⟩

/-- Full all-trace witness: `singletonProgram` satisfies the exact §12.1
`SolvesStoppingAgreement` contract across all ordinary and fair traces with
well-formed users. -/
theorem singletonProgram_solves : singletonProgram.SolvesStoppingAgreement :=
  ⟨fun _ tr hw => singleton_trace_safety tr hw,
   fun _ tr hw => singleton_wait_free_termination tr hw⟩

/-- Non-vacuity witness at `n = 1`, establishing that `theorem_12_6` genuinely
relies on `2 ≤ n` rather than an unsatisfiable trace adapter. -/
theorem exists_singleton_solves :
    ∃ Local : Type, ∃ P : Program 1 Unit Unit Local, P.SolvesStoppingAgreement :=
  ⟨SingletonLocal, singletonProgram, singletonProgram_solves⟩

/-- The same singleton still satisfies the §12.1 contract when termination
is required only with at most one stop. -/
theorem singleton_solves_one_stop : SolvesOneStopAgreement singletonProgram :=
  ⟨singletonProgram_solves.1,
    fun w tr hw allInit _ => singletonProgram_solves.2 w tr hw allInit⟩

/-- A schedule that serves only port 0 of two is admissible under the
single-failure termination premise. -/
theorem solo_schedule_within_one_stop :
    let cuts := Machine.finiteCuts (Schedule.const (0 : Fin 2))
    StoppingRMWAgreement.stoppedCount (program.stoppingMachine.trace (fun _ => false) cuts) ≤ 1 := by
  apply program.stoppingMachine.trace_stoppedCount_le_one _ _ (some 1)
  intro j h
  have hj : j = 0 := by
    apply Fin.ext
    change j.val = 0
    by_contra hn
    have hj1 : j = 1 := Fin.ext (by
      change j.val = 1
      have := j.isLt
      omega)
    exact h (congrArg some hj1)
  rw [hj]
  exact cofinal_const 0

#check lemma_12_7
#check theorem_12_8
#print axioms Machine.trace_stoppedCount_le_one
#print axioms Machine.schedule_contract_one_stop
#print axioms oneStopAgreementSpec_of_solvesOneStopAgreement
#print axioms lemma_12_7
#print axioms theorem_12_8
#print axioms singleton_solves_one_stop
#print axioms solo_schedule_within_one_stop

#check lemma_12_2
#check lemma_12_3
#check lemma_12_4
#check lemma_12_5
#check theorem_12_6
#print axioms Machine.schedule_contract
#print axioms Program.waitFreeAgreementSpec_of_solvesStoppingAgreement
#print axioms lemma_12_2
#print axioms lemma_12_3
#print axioms lemma_12_4
#print axioms lemma_12_5
#print axioms theorem_12_6
#print axioms order_changes_read
#print axioms write_has_no_old_value_response
#print axioms solo_schedule_is_fair
#print axioms no_run_before_init
#print axioms no_local_step_from_start
#print axioms singleton_no_decide_before_init
#print axioms singletonProgram_solves
#print axioms exists_singleton_solves

end ReadWriteWaitFreeCheck

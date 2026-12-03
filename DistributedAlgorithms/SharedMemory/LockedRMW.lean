import DistributedAlgorithms.SharedMemory.CanonicalAtomicObject

/-! A general read/modify/write operation reads and writes a single register
while holding a mutual exclusion protocol. The write step is its effect. -/
namespace DistributedAlgorithms.SharedMemory.LockedRMW

open DistributedAlgorithms.SharedMemory.AtomicHistory

/-! ## 2. Small Core Helpers -/

private def updateFn {α : Type} {n : Nat} (f : Fin n → α) (p : Fin n) (v : α) : Fin n → α :=
  fun q => if q = p then v else f q

private theorem updateFn_self {α : Type} {n : Nat} (f : Fin n → α) (p : Fin n) (v : α) :
    updateFn f p v p = v := by
  simp [updateFn]

private theorem updateFn_other {α : Type} {n : Nat} (f : Fin n → α) (p q : Fin n) (v : α)
    (h : q ≠ p) : updateFn f p v q = f q := by
  simp [updateFn, h]

/-! ## Mutex interface -/

inductive MutexRegion where
  | rem
  | trying
  | critical
  | exiting
  deriving DecidableEq, Repr

inductive MutexAction (n : Nat) where
  | tryEnter (p : Fin n)
  | crit (p : Fin n)
  | exitCrit (p : Fin n)
  | remExit (p : Fin n)
  | internal
  deriving DecidableEq, Repr

/-- Abstract Chapter 10 mutual exclusion automaton interface. -/
structure MutexAutomaton (n : Nat) where
  State : Type
  init : State
  region : State → Fin n → MutexRegion
  step : State → MutexAction n → State → Prop
  init_rem : ∀ p, region init p = .rem
  try_region : ∀ m m' p, step m (.tryEnter p) m' →
    region m p = .rem ∧ region m' p = .trying ∧ ∀ q, q ≠ p → region m' q = region m q
  crit_region : ∀ m m' p, step m (.crit p) m' →
    region m p = .trying ∧ region m' p = .critical ∧ ∀ q, q ≠ p → region m' q = region m q
  exit_region : ∀ m m' p, step m (.exitCrit p) m' →
    region m p = .critical ∧ region m' p = .exiting ∧ ∀ q, q ≠ p → region m' q = region m q
  rem_region : ∀ m m' p, step m (.remExit p) m' →
    region m p = .exiting ∧ region m' p = .rem ∧ ∀ q, q ≠ p → region m' q = region m q
  internal_region : ∀ m m', step m .internal m' → ∀ q, region m' q = region m q

inductive MutexAutomaton.Reachable {n : Nat} (M : MutexAutomaton n) : M.State → Prop where
  | init : M.Reachable M.init
  | step {m a m'} : M.Reachable m → M.step m a m' → M.Reachable m'

/-- Stuttering execution of a mutex automaton (allows non-mutex steps in a composed system). -/
structure MutexAutomaton.StutterExec {n : Nat} (M : MutexAutomaton n) where
  state : Nat → M.State
  act : Nat → Option (MutexAction n)
  start : state 0 = M.init
  valid : ∀ t,
    match act t with
    | some a => M.step (state t) a (state (t + 1))
    | none => state (t + 1) = state t

def MutexAutomaton.MutualExclusion {n : Nat} (M : MutexAutomaton n) : Prop :=
  ∀ m, M.Reachable m → ∀ p q, M.region m p = .critical → M.region m q = .critical → p = q

def MutexAutomaton.NoStopInCritical {n : Nat} (M : MutexAutomaton n) (e : M.StutterExec) : Prop :=
  ∀ p t, M.region (e.state t) p = .critical →
    ∃ t', t ≤ t' ∧ e.act t' = some (.exitCrit p)

/-- Chapter 10 lockout-freedom contract: given mutex fairness and no stopping in the critical
region, every trying port eventually enters `critical` and every exiting port eventually returns
to `rem`. -/
def MutexAutomaton.LockoutFree {n : Nat} (M : MutexAutomaton n)
    (fair : M.StutterExec → Prop) : Prop :=
  ∀ e : M.StutterExec, fair e → M.NoStopInCritical e →
    (∀ p t, M.region (e.state t) p = .trying →
      ∃ t', t ≤ t' ∧ e.act t' = some (.crit p)) ∧
    (∀ p t, M.region (e.state t) p = .exiting →
      ∃ t', t ≤ t' ∧ e.act t' = some (.remExit p))

/-- The mutual exclusion and individual progress required of the mutex. -/
structure MutexContract {n : Nat} (M : MutexAutomaton n) where
  fair : M.StutterExec → Prop
  mutualExclusion : M.MutualExclusion
  lockoutFree : M.LockoutFree fair

/-! ## Read/modify/write machine -/

/-- Sequential specification of a general deterministic RMW object. -/
def RMWSpec {V Input Output : Type} (apply : V → Input → Output × V) :
    V → Input → Output → V → Prop :=
  fun v inp out v' => apply v inp = (out, v')

/-- Explicit per-port phases for the Section 13.2 RMW implementation.
The return value is determined by the saved read (`saved`) and `input` via `apply saved input`. -/
inductive PortPhase (Input V : Type) where
  | idle
  | pendingEntry (key : Key) (input : Input)
  | read (key : Key) (input : Input)
  | write (key : Key) (input : Input) (saved : V)
  | release (key : Key) (input : Input) (saved : V)
  | reply (key : Key) (input : Input) (saved : V)
  deriving DecidableEq, Repr

def PortPhase.activeKey {Input V : Type} : PortPhase Input V → Option Key
  | .idle => none
  | .pendingEntry k _ => some k
  | .read k _ => some k
  | .write k _ _ => some k
  | .release k _ _ => some k
  | .reply k _ _ => some k

/-- Bounded number of locally-controlled actions remaining before issuing `exitCrit`. -/
structure RMWState {n : Nat} (M : MutexAutomaton n) (Input V : Type) where
  reg : V
  ports : Fin n → PortPhase Input V
  mutex : M.State

def RMWState.init {n : Nat} (M : MutexAutomaton n) {Input V : Type} (v0 : V) :
    RMWState M Input V where
  reg := v0
  ports := fun _ => .idle
  mutex := M.init

inductive RMWAction (n : Nat) (Input Output : Type) where
  | invoke (p : Fin n) (key : Key) (input : Input)
  | grant (p : Fin n)
  | regRead (p : Fin n)
  | regWrite (p : Fin n)
  | beginRelease (p : Fin n)
  | finishRelease (p : Fin n)
  | reply (p : Fin n) (key : Key) (output : Output)
  | mutexInternal
  deriving DecidableEq, Repr

def RMWAction.actor {n : Nat} {Input Output : Type} :
    RMWAction n Input Output → Option (Fin n)
  | .invoke p .. | .grant p | .regRead p | .regWrite p | .beginRelease p
  | .finishRelease p | .reply p .. => some p
  | .mutexInternal => none

def RMWAction.toMutex {n : Nat} {Input Output : Type} :
    RMWAction n Input Output → Option (MutexAction n)
  | .invoke p _ _ => some (.tryEnter p)
  | .grant p => some (.crit p)
  | .regRead _ => none
  | .regWrite _ => none
  | .beginRelease p => some (.exitCrit p)
  | .finishRelease p => some (.remExit p)
  | .reply _ _ _ => none
  | .mutexInternal => some .internal

def RMWAction.toEvent {n : Nat} {Input Output : Type} :
    RMWAction n Input Output → Option (Event Input Output)
  | .invoke _ key input => some (.invoke key input)
  | .reply _ key output => some (.respond key output)
  | _ => none

/-- Concrete step relation of the RMW implementation with actual register reads and writes. -/
inductive RMWStep {n : Nat} (M : MutexAutomaton n) {V Input Output : Type}
    (apply : V → Input → Output × V) :
    RMWState M Input V → RMWAction n Input Output → RMWState M Input V → Prop where
  | invoke {s : RMWState M Input V} {p : Fin n} {key : Key} {input : Input} {m' : M.State} :
      s.ports p = .idle →
      key.process = p.val →
      M.step s.mutex (.tryEnter p) m' →
      RMWStep M apply s (.invoke p key input)
        { reg := s.reg, ports := updateFn s.ports p (.pendingEntry key input), mutex := m' }
  | grant {s : RMWState M Input V} {p : Fin n} {key : Key} {input : Input} {m' : M.State} :
      s.ports p = .pendingEntry key input →
      M.step s.mutex (.crit p) m' →
      RMWStep M apply s (.grant p)
        { reg := s.reg, ports := updateFn s.ports p (.read key input), mutex := m' }
  | regRead {s : RMWState M Input V} {p : Fin n} {key : Key} {input : Input} :
      s.ports p = .read key input →
      RMWStep M apply s (.regRead p)
        { reg := s.reg, ports := updateFn s.ports p (.write key input s.reg), mutex := s.mutex }
  | regWrite {s : RMWState M Input V} {p : Fin n} {key : Key} {input : Input} {saved : V} :
      s.ports p = .write key input saved →
      RMWStep M apply s (.regWrite p)
        { reg := (apply saved input).2,
          ports := updateFn s.ports p (.release key input saved),
          mutex := s.mutex }
  | beginRelease {s : RMWState M Input V} {p : Fin n} {key : Key} {input : Input} {saved : V}
      {m' : M.State} :
      s.ports p = .release key input saved →
      M.region s.mutex p = .critical →
      M.step s.mutex (.exitCrit p) m' →
      RMWStep M apply s (.beginRelease p)
        { reg := s.reg, ports := s.ports, mutex := m' }
  | finishRelease {s : RMWState M Input V} {p : Fin n} {key : Key} {input : Input} {saved : V}
      {m' : M.State} :
      s.ports p = .release key input saved →
      M.region s.mutex p = .exiting →
      M.step s.mutex (.remExit p) m' →
      RMWStep M apply s (.finishRelease p)
        { reg := s.reg, ports := updateFn s.ports p (.reply key input saved), mutex := m' }
  | reply {s : RMWState M Input V} {p : Fin n} {key : Key} {input : Input} {saved : V} :
      s.ports p = .reply key input saved →
      RMWStep M apply s (.reply p key (apply saved input).1)
        { reg := s.reg, ports := updateFn s.ports p .idle, mutex := s.mutex }
  | mutexInternal {s : RMWState M Input V} {m' : M.State} :
      M.step s.mutex .internal m' →
      RMWStep M apply s .mutexInternal
        { reg := s.reg, ports := s.ports, mutex := m' }

inductive RMWReachable {n : Nat} (M : MutexAutomaton n) {V Input Output : Type}
    (apply : V → Input → Output × V) (v0 : V) : RMWState M Input V → Prop where
  | init : RMWReachable M apply v0 (RMWState.init M v0)
  | step {s a s'} :
      RMWReachable M apply v0 s →
      RMWStep M apply s a s' →
      RMWReachable M apply v0 s'

/-! ## Read/write stability -/

section Invariants
variable {n : Nat} {M : MutexAutomaton n} {V Input Output : Type}
variable {apply : V → Input → Output × V} {v0 : V}

def PhaseMutexAligned (M : MutexAutomaton n) (s : RMWState M Input V) : Prop :=
  ∀ p : Fin n,
    match s.ports p with
    | .idle => M.region s.mutex p = .rem
    | .pendingEntry _ _ => M.region s.mutex p = .trying
    | .read _ _ => M.region s.mutex p = .critical
    | .write _ _ _ => M.region s.mutex p = .critical
    | .release _ _ _ => M.region s.mutex p = .critical ∨ M.region s.mutex p = .exiting
    | .reply _ _ _ => M.region s.mutex p = .rem

def KeyProcessAligned (s : RMWState M Input V) : Prop :=
  ∀ p key, (s.ports p).activeKey = some key → key.process = p.val

/-- Core read/write stability invariant: any port in `write` holds a saved read equal to the
current register value. -/
def ReadWriteStable (s : RMWState M Input V) : Prop :=
  ∀ p key input saved, s.ports p = .write key input saved → saved = s.reg

theorem RMWStep.toMutex_valid {s s' : RMWState M Input V} {a : RMWAction n Input Output}
    (h : RMWStep M apply s a s') :
    match a.toMutex with
    | some ma => M.step s.mutex ma s'.mutex
    | none => s'.mutex = s.mutex := by
  cases h with
  | invoke _ _ hm => exact hm
  | grant _ hm => exact hm
  | regRead _ => rfl
  | regWrite _ => rfl
  | beginRelease _ _ hm => exact hm
  | finishRelease _ _ hm => exact hm
  | reply _ => rfl
  | mutexInternal hm => exact hm

theorem RMWReachable.mutex_reachable {s : RMWState M Input V}
    (h : RMWReachable M apply v0 s) : M.Reachable s.mutex := by
  induction h with
  | init => exact MutexAutomaton.Reachable.init
  | @step _ a _ _ hstep ih =>
    have hm := hstep.toMutex_valid
    cases hact : a.toMutex <;> simp [hact] at hm
    · rw [hm]; exact ih
    · exact MutexAutomaton.Reachable.step ih hm

theorem RMWStep.preserves_phaseMutexAligned {s s' : RMWState M Input V}
    {a : RMWAction n Input Output}
    (halign : PhaseMutexAligned M s) (hstep : RMWStep M apply s a s') :
    PhaseMutexAligned M s' := by
  intro q
  cases hstep with
  | @invoke actor _ _ _ hp _ hm =>
    dsimp only
    have ⟨_, htry, hoth⟩ := M.try_region _ _ _ hm
    by_cases hqp : q = actor
    · rw [hqp, updateFn_self]; exact htry
    · rw [updateFn_other _ _ _ _ hqp, hoth q hqp]; exact halign q
  | @grant actor _ _ _ hp hm =>
    dsimp only
    have ⟨_, hcrit, hoth⟩ := M.crit_region _ _ _ hm
    by_cases hqp : q = actor
    · rw [hqp, updateFn_self]; exact hcrit
    · rw [updateFn_other _ _ _ _ hqp, hoth q hqp]; exact halign q
  | @regRead actor _ _ hp =>
    dsimp only
    by_cases hqp : q = actor
    · rw [hqp, updateFn_self]
      have hq := halign actor
      rw [hp] at hq
      exact hq
    · rw [updateFn_other _ _ _ _ hqp]; exact halign q
  | @regWrite actor _ _ _ hp =>
    dsimp only
    by_cases hqp : q = actor
    · rw [hqp, updateFn_self]
      have hq := halign actor
      rw [hp] at hq
      exact Or.inl hq
    · rw [updateFn_other _ _ _ _ hqp]; exact halign q
  | @beginRelease actor _ _ _ _ hp _ hm =>
    dsimp only
    have ⟨_, hexit, hoth⟩ := M.exit_region _ _ _ hm
    by_cases hqp : q = actor
    · rw [hqp, hp]; exact Or.inr hexit
    · rw [hoth q hqp]; exact halign q
  | @finishRelease actor _ _ _ _ hp _ hm =>
    dsimp only
    have ⟨_, hrem, hoth⟩ := M.rem_region _ _ _ hm
    by_cases hqp : q = actor
    · rw [hqp, updateFn_self]; exact hrem
    · rw [updateFn_other _ _ _ _ hqp, hoth q hqp]; exact halign q
  | @reply actor _ _ _ hp =>
    dsimp only
    by_cases hqp : q = actor
    · rw [hqp, updateFn_self]
      have hq := halign actor
      rw [hp] at hq
      exact hq
    · rw [updateFn_other _ _ _ _ hqp]; exact halign q
  | mutexInternal hm =>
    dsimp only
    rw [M.internal_region _ _ hm q]; exact halign q

theorem RMWReachable.phaseMutexAligned {s : RMWState M Input V}
    (h : RMWReachable M apply v0 s) : PhaseMutexAligned M s := by
  induction h with
  | init =>
    intro p
    exact M.init_rem p
  | step _ hstep ih =>
    exact hstep.preserves_phaseMutexAligned ih

theorem RMWReachable.keyProcessAligned {s : RMWState M Input V}
    (h : RMWReachable M apply v0 s) : KeyProcessAligned s := by
  induction h with
  | init =>
    intro p key hk
    simp [RMWState.init, PortPhase.activeKey] at hk
  | step _ hstep ih =>
    intro q key hk
    cases hstep with
    | @invoke actor _ _ _ hp hproc _ =>
      dsimp only at hk
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hk
        simp [PortPhase.activeKey] at hk
        rw [← hk, hqp]; exact hproc
      · rw [updateFn_other _ _ _ _ hqp] at hk
        exact ih q key hk
    | @grant actor _ _ _ hp _ =>
      dsimp only at hk
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hk
        simp [PortPhase.activeKey] at hk
        rw [hqp]
        apply ih _ key
        rw [hp, hk]; rfl
      · rw [updateFn_other _ _ _ _ hqp] at hk
        exact ih q key hk
    | @regRead actor _ _ hp =>
      dsimp only at hk
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hk
        simp [PortPhase.activeKey] at hk
        rw [hqp]
        apply ih _ key
        rw [hp, hk]; rfl
      · rw [updateFn_other _ _ _ _ hqp] at hk
        exact ih q key hk
    | @regWrite actor _ _ _ hp =>
      dsimp only at hk
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hk
        simp [PortPhase.activeKey] at hk
        rw [hqp]
        apply ih _ key
        rw [hp, hk]; rfl
      · rw [updateFn_other _ _ _ _ hqp] at hk
        exact ih q key hk
    | beginRelease _ _ _ =>
      exact ih q key hk
    | @finishRelease actor _ _ _ _ hp _ _ =>
      dsimp only at hk
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hk
        simp [PortPhase.activeKey] at hk
        rw [hqp]
        apply ih _ key
        rw [hp, hk]; rfl
      · rw [updateFn_other _ _ _ _ hqp] at hk
        exact ih q key hk
    | @reply actor _ _ _ _ =>
      dsimp only at hk
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hk
        simp [PortPhase.activeKey] at hk
      · rw [updateFn_other _ _ _ _ hqp] at hk
        exact ih q key hk
    | mutexInternal _ =>
      exact ih q key hk

/-- Mutual exclusion lifted to reachable RMW states. -/
theorem RMWReachable.unique_critical_owner (contract : MutexContract M)
    {s : RMWState M Input V} (h : RMWReachable M apply v0 s)
    {p q : Fin n} (hp : M.region s.mutex p = .critical) (hq : M.region s.mutex q = .critical) :
    p = q :=
  contract.mutualExclusion s.mutex h.mutex_reachable p q hp hq

/-- Unique writer ownership: at most one port can be in `write` at any reachable state. -/
theorem RMWReachable.unique_writer (contract : MutexContract M)
    {s : RMWState M Input V} (h : RMWReachable M apply v0 s)
    {p q : Fin n} {kp kq : Key} {ip iq : Input} {sp sq : V}
    (hp : s.ports p = .write kp ip sp) (hq : s.ports q = .write kq iq sq) :
    p = q := by
  have halign := h.phaseMutexAligned
  have hcp : M.region s.mutex p = .critical := by
    have := halign p; rw [hp] at this; exact this
  have hcq : M.region s.mutex q = .critical := by
    have := halign q; rw [hq] at this; exact this
  exact h.unique_critical_owner contract hcp hcq

/-- Inductive proof of the read/write stability invariant: between `regRead` and `regWrite`,
the unique lock holder retains `critical`, so no other port can modify `reg`. -/
theorem RMWReachable.readWriteStable (contract : MutexContract M)
    {s : RMWState M Input V} (h : RMWReachable M apply v0 s) :
    ReadWriteStable s := by
  induction h with
  | init =>
    intro p key input saved hp
    simp [RMWState.init] at hp
  | step hreach hstep ih =>
    intro q key input saved hq
    cases hstep with
    | @invoke actor _ _ _ _ _ _ =>
      dsimp only at hq ⊢
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hq; cases hq
      · rw [updateFn_other _ _ _ _ hqp] at hq; exact ih q key input saved hq
    | @grant actor _ _ _ _ _ =>
      dsimp only at hq ⊢
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hq; cases hq
      · rw [updateFn_other _ _ _ _ hqp] at hq; exact ih q key input saved hq
    | @regRead actor _ _ _ =>
      dsimp only at hq ⊢
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hq; cases hq; rfl
      · rw [updateFn_other _ _ _ _ hqp] at hq; exact ih q key input saved hq
    | @regWrite actor _ _ _ hp =>
      dsimp only at hq ⊢
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hq; cases hq
      · rw [updateFn_other _ _ _ _ hqp] at hq
        exact absurd (hreach.unique_writer contract hq hp) hqp
    | beginRelease _ _ _ =>
      exact ih q key input saved hq
    | @finishRelease actor _ _ _ _ _ _ _ =>
      dsimp only at hq ⊢
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hq; cases hq
      · rw [updateFn_other _ _ _ _ hqp] at hq; exact ih q key input saved hq
    | @reply actor _ _ _ _ =>
      dsimp only at hq ⊢
      by_cases hqp : q = actor
      · rw [hqp, updateFn_self] at hq; cases hq
      · rw [updateFn_other _ _ _ _ hqp] at hq; exact ih q key input saved hq
    | mutexInternal _ =>
      exact ih q key input saved hq

/-- Every non-`regWrite` step stutters the abstract register state. -/
theorem nonWrite_preserves_reg {s s' : RMWState M Input V} {a : RMWAction n Input Output}
    (hstep : RMWStep M apply s a s') (hne : ∀ p, a ≠ .regWrite p) :
    s.reg = s'.reg := by
  cases hstep with
  | regWrite _ => exact absurd rfl (hne _)
  | invoke _ _ _ | grant _ _ | regRead _ | beginRelease _ _ _
  | finishRelease _ _ _ | reply _ | mutexInternal _ => rfl

/-- Only the acting port can change its local phase. -/
theorem RMWStep.frame_port {s s' : RMWState M Input V} {a : RMWAction n Input Output}
    (step : RMWStep M apply s a s') (p : Fin n) (other : a.actor ≠ some p) :
    s'.ports p = s.ports p := by
  cases step <;> first
  | rfl
  | exact updateFn_other _ _ _ _ (fun eq => other (congrArg some eq.symm))

/-- The effect at a register write explains one sequential step and records
the call's old value until its response can be emitted. -/
theorem write_effect (contract : MutexContract M)
    {s s' : RMWState M Input V} {p : Fin n}
    (reachable : RMWReachable M apply v0 s)
    (step : RMWStep M apply s (.regWrite p) s') :
    ∃ key input saved, s.ports p = .write key input saved ∧
      s'.ports p = .release key input saved ∧
      RMWSpec apply s.reg input (apply saved input).1 s'.reg := by
  cases step with
  | regWrite phase =>
    refine ⟨_, _, _, phase, updateFn_self .., ?_⟩
    have stable := reachable.readWriteStable contract p _ _ _ phase
    exact congrArg (fun old => apply old _) stable.symm

/-- In an execution, the concrete read records the register's current value. -/
theorem RMWStep.after_read {s s' : RMWState M Input V} {p : Fin n}
    {key : Key} {input : Input} (phase : s.ports p = .read key input)
    (step : RMWStep M apply s (.regRead p) s') :
    s'.ports p = .write key input s.reg := by
  cases step with
  | regRead before =>
    have eq := PortPhase.read.inj (before.symm.trans phase)
    obtain ⟨rfl, rfl⟩ := eq
    exact updateFn_self ..

end Invariants


section Progress

variable {n : Nat} {M : MutexAutomaton n} {V Input Output : Type}
variable {apply : V → Input → Output × V} {v0 : V}

structure RMWInfExec (M : MutexAutomaton n) (apply : V → Input → Output × V) (v0 : V) where
  state : Nat → RMWState M Input V
  action : Nat → RMWAction n Input Output
  start : state 0 = RMWState.init M v0
  valid : ∀ t, RMWStep M apply (state t) (action t) (state (t + 1))

def RMWInfExec.WeaklyFair (e : RMWInfExec M apply v0)
    (enabled : RMWState M Input V → Prop) (taken : RMWAction n Input Output → Prop) : Prop :=
  ∀ t, (∀ k ≥ t, enabled (e.state k)) → ∃ k ≥ t, taken (e.action k)

/-- A phase that persists until a controlled action occurs eventually takes
that action under weak fairness. The action occurs while the phase holds. -/
theorem RMWInfExec.eventually_from_stable_phase (e : RMWInfExec M apply v0)
    {phase : RMWState M Input V → Prop} {taken : RMWAction n Input Output → Prop}
    (fair : e.WeaklyFair phase taken) {t : Nat} (starts : phase (e.state t))
    (persists : ∀ k ≥ t, phase (e.state k) → ¬ taken (e.action k) → phase (e.state (k + 1))) :
    ∃ k ≥ t, phase (e.state k) ∧ taken (e.action k) := by
  classical
  apply Classical.byContradiction
  intro never
  have forever (k : Nat) (after : t ≤ k) : phase (e.state k) := by
    induction after with
    | refl => exact starts
    | @step k bound ih =>
      exact persists k bound ih (fun act => never ⟨k, bound, ih, act⟩)
  obtain ⟨k, after, act⟩ := fair t forever
  exact never ⟨k, after, forever k after, act⟩

private theorem read_persists {s s' : RMWState M Input V}
    {a : RMWAction n Input Output} {p : Fin n} {key : Key} {input : Input}
    (step : RMWStep M apply s a s') (before : s.ports p = .read key input)
    (notRead : a ≠ .regRead p) :
    s'.ports p = .read key input := by
  by_cases acts : a.actor = some p
  · cases step <;> simp only [RMWAction.actor, Option.some.injEq] at acts
    all_goals try contradiction
    all_goals subst p
    all_goals simp_all
  · exact (step.frame_port p acts).trans before

/-- The attempted read advances to the write phase under process fairness. -/
theorem read_eventually_write (e : RMWInfExec M apply v0) (p : Fin n)
    (fair : e.WeaklyFair (fun s => ∃ key input, s.ports p = .read key input)
      (fun a => a = .regRead p))
    {t : Nat} {key : Key} {input : Input} (starts : (e.state t).ports p = .read key input) :
    ∃ k ≥ t, ∃ saved, (e.state k).ports p = .write key input saved := by
  have exactFair : e.WeaklyFair (fun s => s.ports p = .read key input)
      (fun a => a = .regRead p) := by
    intro k enabled
    exact fair k (fun j later => ⟨key, input, enabled j later⟩)
  obtain ⟨k, after, read, action⟩ :=
    e.eventually_from_stable_phase exactFair starts
      (fun j _ before notRead => read_persists (e.valid j) before notRead)
  exact ⟨k + 1, Nat.le_trans after (Nat.le_succ k), (e.state k).reg,
    RMWStep.after_read read (action ▸ e.valid k)⟩

def RMWInfExec.toMutex (e : RMWInfExec M apply v0) : M.StutterExec where
  state t := (e.state t).mutex
  act t := (e.action t).toMutex
  start := congrArg RMWState.mutex e.start
  valid t := (e.valid t).toMutex_valid

theorem RMWInfExec.reachable (e : RMWInfExec M apply v0) (t : Nat) :
    RMWReachable M apply v0 (e.state t) := by
  induction t with
  | zero => exact e.start.symm ▸ RMWReachable.init
  | succ t ih => exact RMWReachable.step ih (e.valid t)

structure PortFairness (e : RMWInfExec M apply v0) (p : Fin n) : Prop where
  read : e.WeaklyFair (fun s => ∃ key input, s.ports p = .read key input)
    (fun a => a = .regRead p)
  write : e.WeaklyFair (fun s => ∃ key input saved, s.ports p = .write key input saved)
    (fun a => a = .regWrite p)
  release : e.WeaklyFair
    (fun s => (∃ key input saved, s.ports p = .release key input saved) ∧
      M.region s.mutex p = .critical)
    (fun a => a = .beginRelease p)
  reply : e.WeaklyFair (fun s => ∃ key input saved, s.ports p = .reply key input saved)
    (fun a => ∃ key out, a = .reply p key out)

private theorem write_persists {s s' : RMWState M Input V}
    {a : RMWAction n Input Output} {p : Fin n} {key : Key} {input : Input} {saved : V}
    (step : RMWStep M apply s a s') (before : s.ports p = .write key input saved)
    (notWrite : a ≠ .regWrite p) :
    s'.ports p = .write key input saved := by
  by_cases acts : a.actor = some p
  · cases step <;> simp only [RMWAction.actor, Option.some.injEq] at acts
    all_goals try contradiction
    all_goals subst p
    all_goals simp_all
  · exact (step.frame_port p acts).trans before

theorem write_eventually_release (e : RMWInfExec M apply v0) (contract : MutexContract M)
    (p : Fin n) (fair : PortFairness e p)
    {t : Nat} {key : Key} {input : Input} {saved : V}
    (starts : (e.state t).ports p = .write key input saved) :
    ∃ k ≥ t, (e.state k).ports p = .release key input saved ∧
      M.region (e.state k).mutex p = .critical := by
  have exactFair : e.WeaklyFair (fun s => s.ports p = .write key input saved)
      (fun a => a = .regWrite p) := by
    intro k enabled
    exact fair.write k (fun j later => ⟨key, input, saved, enabled j later⟩)
  obtain ⟨k, after, pre, action⟩ :=
    e.eventually_from_stable_phase exactFair starts
      (fun j _ before notWrite => write_persists (e.valid j) before notWrite)
  have transition : RMWStep M apply (e.state k) (.regWrite p) (e.state (k + 1)) :=
    action ▸ e.valid k
  obtain ⟨key', input', saved', pre', post, _⟩ := write_effect contract (e.reachable k) transition
  obtain ⟨rfl, rfl, rfl⟩ := PortPhase.write.inj (pre'.symm.trans pre)
  have sameMutex : (e.state (k + 1)).mutex = (e.state k).mutex := transition.toMutex_valid
  have owner := (e.reachable k).phaseMutexAligned p
  rw [pre] at owner
  exact ⟨k + 1, Nat.le_trans after (Nat.le_succ k), post, sameMutex.symm ▸ owner⟩

private theorem region_frame {s s' : RMWState M Input V}
    {a : RMWAction n Input Output} (step : RMWStep M apply s a s')
    (p : Fin n) (other : a.actor ≠ some p) :
    M.region s'.mutex p = M.region s.mutex p := by
  have away : ∀ {q : Fin n}, a.actor = some q → p ≠ q :=
    fun owns eq => other (owns.trans (congrArg some eq.symm))
  cases step with
  | invoke _ _ move => exact (M.try_region _ _ _ move).2.2 p (away rfl)
  | grant _ move => exact (M.crit_region _ _ _ move).2.2 p (away rfl)
  | regRead _ | regWrite _ | reply _ => rfl
  | beginRelease _ _ move => exact (M.exit_region _ _ _ move).2.2 p (away rfl)
  | finishRelease _ _ move => exact (M.rem_region _ _ _ move).2.2 p (away rfl)
  | mutexInternal move => exact M.internal_region _ _ move p

private theorem critical_release_persists {s s' : RMWState M Input V}
    {a : RMWAction n Input Output} {p : Fin n} {key : Key} {input : Input} {saved : V}
    (step : RMWStep M apply s a s') (before : s.ports p = .release key input saved)
    (critical : M.region s.mutex p = .critical) (notRelease : a ≠ .beginRelease p) :
    s'.ports p = .release key input saved ∧ M.region s'.mutex p = .critical := by
  by_cases acts : a.actor = some p
  · cases step <;> simp only [RMWAction.actor, Option.some.injEq] at acts
    all_goals try contradiction
    all_goals subst p
    all_goals simp_all
  · exact ⟨(step.frame_port p acts).trans before, (region_frame step p acts).trans critical⟩

private theorem after_begin_release {s s' : RMWState M Input V}
    {p : Fin n} {key : Key} {input : Input} {saved : V}
    (step : RMWStep M apply s (.beginRelease p) s')
    (before : s.ports p = .release key input saved) :
    s'.ports p = .release key input saved ∧ M.region s'.mutex p = .exiting := by
  cases step with
  | beginRelease _ _ move => exact ⟨before, (M.exit_region _ _ _ move).2.1⟩

theorem release_enters_exit (e : RMWInfExec M apply v0) (p : Fin n) (fair : PortFairness e p)
    {t : Nat} {key : Key} {input : Input} {saved : V}
    (starts : (e.state t).ports p = .release key input saved)
    (critical : M.region (e.state t).mutex p = .critical) :
    ∃ k ≥ t, e.action k = .beginRelease p ∧
      (e.state (k + 1)).ports p = .release key input saved ∧
      M.region (e.state (k + 1)).mutex p = .exiting := by
  have exactFair : e.WeaklyFair
      (fun s => s.ports p = .release key input saved ∧ M.region s.mutex p = .critical)
      (fun a => a = .beginRelease p) := by
    intro k enabled
    exact fair.release k (fun j later => ⟨⟨key, input, saved, (enabled j later).1⟩,
      (enabled j later).2⟩)
  obtain ⟨k, after, pre, action⟩ :=
    e.eventually_from_stable_phase exactFair ⟨starts, critical⟩
      (fun j _ before notRelease => critical_release_persists (e.valid j) before.1 before.2 notRelease)
  exact ⟨k, after, action, after_begin_release (action ▸ e.valid k) pre.1⟩

/-- Every holder returns the mutex. Fairness advances the bounded read,
write and release sequence even when other ports are still waiting. -/
theorem RMWInfExec.holders_return (e : RMWInfExec M apply v0) (contract : MutexContract M)
    (fair : ∀ p, PortFairness e p) :
    M.NoStopInCritical e.toMutex := by
  intro p t critical
  change M.region (e.state t).mutex p = .critical at critical
  have aligned := (e.reachable t).phaseMutexAligned p
  have fromRelease {k key input saved} (after : t ≤ k)
      (phase : (e.state k).ports p = .release key input saved)
      (holds : M.region (e.state k).mutex p = .critical) :
      ∃ l ≥ t, e.toMutex.act l = some (.exitCrit p) := by
    obtain ⟨l, later, action, _, _⟩ := release_enters_exit e p (fair p) phase holds
    exact ⟨l, Nat.le_trans after later, by simp [RMWInfExec.toMutex, action, RMWAction.toMutex]⟩
  have fromWrite {k key input saved} (after : t ≤ k)
      (phase : (e.state k).ports p = .write key input saved) :
      ∃ l ≥ t, e.toMutex.act l = some (.exitCrit p) := by
    obtain ⟨l, later, post, holds⟩ := write_eventually_release e contract p (fair p) phase
    exact fromRelease (Nat.le_trans after later) post holds
  cases phase : (e.state t).ports p with
  | idle | pendingEntry | reply => rw [phase, critical] at aligned; cases aligned
  | read key input =>
    obtain ⟨l, after, saved, post⟩ := read_eventually_write e p (fair p).read phase
    exact fromWrite after post
  | write key input saved => exact fromWrite (Nat.le_refl t) phase
  | release key input saved => exact fromRelease (Nat.le_refl t) phase critical

private theorem first_enabled_occurrence (e : RMWInfExec M apply v0)
    {phase : RMWState M Input V → Prop} {taken : RMWAction n Input Output → Prop}
    {t : Nat} (starts : phase (e.state t)) (eventual : ∃ k ≥ t, taken (e.action k))
    (persists : ∀ k ≥ t, phase (e.state k) → ¬ taken (e.action k) → phase (e.state (k + 1))) :
    ∃ k ≥ t, phase (e.state k) ∧ taken (e.action k) := by
  apply Classical.byContradiction
  intro never
  have stays (k : Nat) (after : t ≤ k) : phase (e.state k) := by
    induction after with
    | refl => exact starts
    | @step k bound ih =>
      exact persists k bound ih (fun act => never ⟨k, bound, ih, act⟩)
  obtain ⟨k, after, act⟩ := eventual
  exact never ⟨k, after, stays k after, act⟩

private theorem pending_persists {s s' : RMWState M Input V}
    {a : RMWAction n Input Output} {p : Fin n} {key : Key} {input : Input}
    (step : RMWStep M apply s a s') (before : s.ports p = .pendingEntry key input)
    (notGrant : a ≠ .grant p) :
    s'.ports p = .pendingEntry key input := by
  by_cases acts : a.actor = some p
  · cases step <;> simp only [RMWAction.actor, Option.some.injEq] at acts
    all_goals try contradiction
    all_goals subst p
    all_goals simp_all
  · exact (step.frame_port p acts).trans before

private theorem after_grant {s s' : RMWState M Input V} {p : Fin n}
    {key : Key} {input : Input} (phase : s.ports p = .pendingEntry key input)
    (step : RMWStep M apply s (.grant p) s') :
    s'.ports p = .read key input := by
  cases step with
  | grant before _ =>
    obtain ⟨rfl, rfl⟩ := PortPhase.pendingEntry.inj (before.symm.trans phase)
    exact updateFn_self ..

private theorem pending_eventually_read (e : RMWInfExec M apply v0) (p : Fin n)
    (progress : ∀ t, M.region (e.state t).mutex p = .trying →
      ∃ k ≥ t, e.toMutex.act k = some (.crit p))
    {t : Nat} {key : Key} {input : Input} (starts : (e.state t).ports p = .pendingEntry key input) :
    ∃ k ≥ t, (e.state k).ports p = .read key input := by
  have trying := (e.reachable t).phaseMutexAligned p
  rw [starts] at trying
  obtain ⟨k, after, grant⟩ := progress t trying
  change (e.action k).toMutex = some (.crit p) at grant
  have label : e.action k = .grant p := by
    generalize e.action k = action at grant ⊢
    cases action <;> simp_all [RMWAction.toMutex]
  obtain ⟨j, later, pending, actual⟩ :=
    first_enabled_occurrence e
      (phase := fun s => s.ports p = .pendingEntry key input)
      (taken := fun a => a = .grant p) starts ⟨k, after, label⟩
      (fun i _ phase notGrant => pending_persists (e.valid i) phase notGrant)
  exact ⟨j + 1, Nat.le_trans later (Nat.le_succ j), after_grant pending (actual ▸ e.valid j)⟩

private theorem exit_persists {s s' : RMWState M Input V}
    {a : RMWAction n Input Output} {p : Fin n} {key : Key} {input : Input} {saved : V}
    (step : RMWStep M apply s a s') (before : s.ports p = .release key input saved)
    (exiting : M.region s.mutex p = .exiting) (notDone : a ≠ .finishRelease p) :
    s'.ports p = .release key input saved ∧ M.region s'.mutex p = .exiting := by
  by_cases acts : a.actor = some p
  · cases step <;> simp only [RMWAction.actor, Option.some.injEq] at acts
    all_goals try contradiction
    all_goals subst p
    all_goals simp_all
  · exact ⟨(step.frame_port p acts).trans before, (region_frame step p acts).trans exiting⟩

private theorem after_finish_release {s s' : RMWState M Input V}
    {p : Fin n} {key : Key} {input : Input} {saved : V}
    (step : RMWStep M apply s (.finishRelease p) s')
    (before : s.ports p = .release key input saved) :
    s'.ports p = .reply key input saved := by
  cases step with
  | finishRelease phase _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := PortPhase.release.inj (phase.symm.trans before)
    exact updateFn_self ..

private theorem exit_eventually_reply (e : RMWInfExec M apply v0) (p : Fin n)
    (progress : ∀ t, M.region (e.state t).mutex p = .exiting →
      ∃ k ≥ t, e.toMutex.act k = some (.remExit p))
    {t : Nat} {key : Key} {input : Input} {saved : V}
    (starts : (e.state t).ports p = .release key input saved)
    (exiting : M.region (e.state t).mutex p = .exiting) :
    ∃ k ≥ t, (e.state k).ports p = .reply key input saved := by
  obtain ⟨k, after, done⟩ := progress t exiting
  change (e.action k).toMutex = some (.remExit p) at done
  have label : e.action k = .finishRelease p := by
    generalize e.action k = action at done ⊢
    cases action <;> simp_all [RMWAction.toMutex]
  obtain ⟨j, later, ready, actual⟩ :=
    first_enabled_occurrence e
      (phase := fun s => s.ports p = .release key input saved ∧ M.region s.mutex p = .exiting)
      (taken := fun a => a = .finishRelease p) ⟨starts, exiting⟩ ⟨k, after, label⟩
      (fun i _ phase notDone => exit_persists (e.valid i) phase.1 phase.2 notDone)
  exact ⟨j + 1, Nat.le_trans later (Nat.le_succ j), after_finish_release (actual ▸ e.valid j) ready.1⟩

private theorem reply_persists {s s' : RMWState M Input V}
    {a : RMWAction n Input Output} {p : Fin n} {key : Key} {input : Input} {saved : V}
    (step : RMWStep M apply s a s') (before : s.ports p = .reply key input saved)
    (notReply : ¬ ∃ id out, a = .reply p id out) :
    s'.ports p = .reply key input saved := by
  by_cases acts : a.actor = some p
  · cases step <;> simp only [RMWAction.actor, Option.some.injEq] at acts
    all_goals try contradiction
    all_goals subst p
    all_goals simp_all
  · exact (step.frame_port p acts).trans before

private theorem reply_output {s s' : RMWState M Input V}
    {p : Fin n} {key key' : Key} {input : Input} {saved : V} {out : Output}
    (before : s.ports p = .reply key input saved)
    (step : RMWStep M apply s (.reply p key' out) s') :
    key' = key ∧ out = (apply saved input).1 := by
  cases step with
  | reply phase =>
    obtain ⟨rfl, rfl, rfl⟩ := PortPhase.reply.inj (phase.symm.trans before)
    exact ⟨rfl, rfl⟩

private theorem emits_reply (e : RMWInfExec M apply v0) (p : Fin n)
    (fair : PortFairness e p) {t : Nat} {key : Key} {input : Input} {saved : V}
    (starts : (e.state t).ports p = .reply key input saved) :
    ∃ k ≥ t, e.action k = .reply p key (apply saved input).1 := by
  have exactFair : e.WeaklyFair (fun s => s.ports p = .reply key input saved)
      (fun a => ∃ id out, a = .reply p id out) := by
    intro k enabled
    exact fair.reply k (fun j later => ⟨key, input, saved, enabled j later⟩)
  obtain ⟨k, after, pre, id, out, action⟩ :=
    e.eventually_from_stable_phase exactFair starts
      (fun j _ before noReply => reply_persists (e.valid j) before noReply)
  obtain ⟨rfl, rfl⟩ := reply_output pre (action ▸ e.valid k)
  exact ⟨k, after, action⟩

private theorem after_invoke {s s' : RMWState M Input V}
    {p : Fin n} {key : Key} {input : Input} (step : RMWStep M apply s (.invoke p key input) s') :
    s'.ports p = .pendingEntry key input := by
  cases step
  exact updateFn_self ..

/-- Each invocation receives its own reply on a failure-free fair execution.
Mutex progress is needed only for entry and the final exit handshake. -/
theorem failure_free_reply (e : RMWInfExec M apply v0) (contract : MutexContract M)
    (mutexFair : contract.fair e.toMutex) (fair : ∀ p, PortFairness e p)
    {t : Nat} {p : Fin n} {key : Key} {input : Input}
    (invocation : e.action t = .invoke p key input) :
    ∃ k > t, ∃ out, e.action k = .reply p key out := by
  have lockout := contract.lockoutFree e.toMutex mutexFair (e.holders_return contract fair)
  obtain ⟨r, tR, read⟩ := pending_eventually_read e p (lockout.1 p)
    (after_invoke (invocation ▸ e.valid t))
  obtain ⟨w, rW, saved, write⟩ := read_eventually_write e p (fair p).read read
  obtain ⟨l, wL, ready, critical⟩ := write_eventually_release e contract p (fair p) write
  obtain ⟨x, lX, _, exitingPhase, exiting⟩ := release_enters_exit e p (fair p) ready critical
  obtain ⟨y, xY, reply⟩ := exit_eventually_reply e p (lockout.2 p) exitingPhase exiting
  obtain ⟨k, yK, responds⟩ := emits_reply e p (fair p) reply
  exact ⟨k, by omega, (apply saved input).1, responds⟩

end Progress

section Atomicity

open IOA

variable {n : Nat} {M : MutexAutomaton n} {V Input Output : Type}
variable {apply : V → Input → Output × V} {v0 : V}

private def canonicalPhase (apply : V → Input → Output × V) :
    PortPhase Input V → CanonicalObject.PortPhase Input Output
  | .idle => .idle
  | .pendingEntry _ input | .read _ input | .write _ input _ => .invoked input
  | .release _ input saved | .reply _ input saved => .responded (apply saved input).1

private def liftPorts (apply : V → Input → Output × V)
    (ports : Fin n → PortPhase Input V) : Nat → CanonicalObject.PortPhase Input Output :=
  fun j => if bound : j < n then canonicalPhase apply (ports ⟨j, bound⟩) else .idle

private def canonicalState (apply : V → Input → Output × V) (s : RMWState M Input V) :
    CanonicalObject.CanonicalState V Input Output :=
  ⟨s.reg, liftPorts apply s.ports, fun _ => false⟩

private theorem project_port (s : RMWState M Input V) (p : Fin n) :
    (canonicalState apply s).phase p = canonicalPhase apply (s.ports p) := by
  simp [canonicalState, liftPorts, p.isLt]

private theorem project_update (apply : V → Input → Output × V)
    (ports : Fin n → PortPhase Input V) (p : Fin n) (phase : PortPhase Input V) :
    liftPorts apply (updateFn ports p phase) =
      CanonicalObject.updateFn (liftPorts apply ports) p (canonicalPhase apply phase) := by
  funext j
  by_cases acting : j = p.val
  · subst j
    simp [liftPorts, p.isLt, updateFn_self]
  · rw [CanonicalObject.updateFn_other _ _ _ _ acting]
    unfold liftPorts
    split
    · rw [updateFn_other _ _ _ _ (fun eq => acting (congrArg Fin.val eq))]
    · rfl

private theorem project_stutter (apply : V → Input → Output × V)
    (ports : Fin n → PortPhase Input V) (p : Fin n) (phase : PortPhase Input V)
    (same : canonicalPhase apply phase = canonicalPhase apply (ports p)) :
    liftPorts apply (updateFn ports p phase) = liftPorts apply ports := by
  rw [project_update, same]
  funext j
  by_cases acting : j = p.val
  · subst j
    simp [liftPorts, p.isLt]
  · exact CanonicalObject.updateFn_other _ _ _ _ acting

/-- Canonical simulation keeps the operation boundary events and sends the
actual register write to the canonical object's internal effect step. -/
def RMWAction.toCanonical : RMWAction n Input Output → Option (CanonicalObject.CanonicalAction Input Output)
  | .invoke p _ input => some (.invoke p input)
  | .regWrite p => some (.perform p)
  | .reply p _ out => some (.respond p out)
  | _ => none

private theorem simulate_step (contract : MutexContract M)
    {s s' : RMWState M Input V} {a : RMWAction n Input Output}
    (reachable : RMWReachable M apply v0 s) (step : RMWStep M apply s a s') :
    match a.toCanonical with
    | none => canonicalState apply s' = canonicalState apply s
    | some act => CanonicalObject.CanonicalStep ⟨v0, apply⟩
        (canonicalState apply s) act (canonicalState apply s') := by
  cases step with
  | @invoke p key input _ before _ _ =>
    change CanonicalObject.CanonicalStep _ _ (.invoke p input)
      ⟨_, liftPorts apply (updateFn s.ports p _), _⟩
    rw [project_update]
    have phase : (canonicalState apply s).phase p = .idle := by
      rw [project_port, before]; rfl
    exact CanonicalObject.CanonicalStep.invoke_ok rfl phase
  | @grant p key input _ before _ =>
    change CanonicalObject.CanonicalState.mk _ (liftPorts apply (updateFn s.ports p _)) _ = _
    rw [project_stutter]
    · rfl
    · rw [before]; rfl
  | @regRead p key input before =>
    change CanonicalObject.CanonicalState.mk _ (liftPorts apply (updateFn s.ports p _)) _ = _
    rw [project_stutter]
    · rfl
    · rw [before]; rfl
  | @regWrite p key input saved before =>
    change CanonicalObject.CanonicalStep _ _ (.perform p)
      ⟨_, liftPorts apply (updateFn s.ports p _), _⟩
    rw [project_update]
    have phase : (canonicalState apply s).phase p = .invoked input := by
      rw [project_port, before]; rfl
    have stable := reachable.readWriteStable contract p key input saved before
    exact CanonicalObject.CanonicalStep.perform rfl phase
      (congrArg (fun old => apply old input) stable.symm)
  | beginRelease _ _ _ => rfl
  | @finishRelease p key input saved _ before _ _ =>
    change CanonicalObject.CanonicalState.mk _ (liftPorts apply (updateFn s.ports p _)) _ = _
    rw [project_stutter]
    · rfl
    · rw [before]; rfl
  | @reply p key input saved before =>
    change CanonicalObject.CanonicalStep _ _ (.respond p (apply saved input).1)
      ⟨_, liftPorts apply (updateFn s.ports p _), _⟩
    rw [project_update]
    have phase : (canonicalState apply s).phase p = .responded (apply saved input).1 := by
      rw [project_port, before]; rfl
    exact CanonicalObject.CanonicalStep.respond rfl phase
  | mutexInternal _ => rfl

private def isActive : CanonicalObject.PortPhase Input Output → Bool
  | .idle => false
  | .invoked _ | .responded _ => true

private def activeState (s : CanonicalObject.CanonicalState V Input Output) : Nat → Bool :=
  isActive ∘ s.phase

private theorem active_update (ports : Nat → CanonicalObject.PortPhase Input Output)
    (p : Nat) (phase : CanonicalObject.PortPhase Input Output) :
    isActive ∘ CanonicalObject.updateFn ports p phase =
      CanonicalObject.updateFn (isActive ∘ ports) p (isActive phase) := by
  funext q
  by_cases eq : q = p <;> simp [CanonicalObject.updateFn, eq]

private theorem fresh_invoke {s s' : RMWState M Input V} {a : RMWAction n Input Output}
    (step : RMWStep M apply s a s') {port : Nat} {input : Input}
    (label : a.toCanonical = some (.invoke port input)) :
    (canonicalState apply s).phase port = .idle := by
  cases step <;> simp [RMWAction.toCanonical] at label
  case invoke before _ _ =>
    obtain ⟨rfl, rfl⟩ := label
    rw [project_port, before]
    rfl

private theorem successful_step_tracks_active
    {s s' : CanonicalObject.CanonicalState V Input Output}
    {a : CanonicalObject.CanonicalAction Input Output}
    (step : CanonicalObject.CanonicalStep ⟨v0, apply⟩ s a s')
    (fresh : ∀ p input, a = .invoke p input → s.phase p = .idle)
    (live : ∀ p, s.stopped p = false) :
    CanonicalObject.activeAfter (activeState s) [a] = activeState s' := by
  cases step with
  | @invoke_ok p x _ _ =>
    exact (active_update s.phase p (CanonicalObject.PortPhase.invoked x)).symm
  | @invoke_ignore p input bad =>
    obtain stopped | busy := bad
    · rw [live] at stopped
      cases stopped
    · exact (busy (fresh p input rfl)).elim
  | @respond p _ _ _ =>
    exact (active_update s.phase p CanonicalObject.PortPhase.idle).symm
  | @perform p _ y _ _ prior _ =>
    change activeState s = isActive ∘ CanonicalObject.updateFn s.phase p (.responded y)
    rw [active_update]
    funext q
    by_cases same : q = p
    · subst q
      simp [activeState, prior, isActive]
    · rw [CanonicalObject.updateFn_other _ _ _ _ same]
      rfl
  | stop | dummy _ => rfl

/-- A list of concrete transitions, including the internal register actions. -/
inductive Fragment (M : MutexAutomaton n) (apply : V → Input → Output × V) :
    RMWState M Input V → List (RMWAction n Input Output) → RMWState M Input V → Prop where
  | nil (s) : Fragment M apply s [] s
  | cons {s t u a as} : RMWStep M apply s a t → Fragment M apply t as u →
      Fragment M apply s (a :: as) u

private theorem fragment_projects (contract : MutexContract M)
    {s t : RMWState M Input V} {as : List (RMWAction n Input Output)}
    (run : Fragment M apply s as t) (start : RMWReachable M apply v0 s) :
    let cs := as.filterMap RMWAction.toCanonical
    Execution (CanonicalObject.canonicalAutomaton ⟨v0, apply⟩)
      (canonicalState apply s) cs (canonicalState apply t) ∧
      CanonicalObject.WellFormedInputsFrom (activeState (canonicalState apply s))
        (fun _ => false) cs := by
  induction run with
  | nil => exact ⟨.nil _, trivial⟩
  | @cons s middle final a as step run ih =>
    obtain ⟨rest, restWF⟩ := ih (.step start step)
    have sim := simulate_step contract start step
    cases h : a.toCanonical with
    | none =>
      simp only [h] at sim
      simpa [List.filterMap_cons, h, ← sim] using And.intro rest restWF
    | some label =>
      simp only [h] at sim
      refine ⟨by simpa [List.filterMap_cons, h] using Execution.cons sim rest, ?_⟩
      simp only [List.filterMap_cons, h]
      change CanonicalObject.WellFormedInputsFrom _ _ ([label] ++ _)
      apply (CanonicalObject.wellFormedInputsFrom_append _ _ _ _).mpr
      have fresh (p : Nat) (x : Input) (eq : label = .invoke p x) :
          (canonicalState apply s).phase p = .idle := fresh_invoke step (h.trans (congrArg some eq))
      have tracked := successful_step_tracks_active sim fresh (fun _ => rfl)
      refine ⟨?_, ?_⟩
      · cases label with
        | invoke port input =>
          exact ⟨by simp [activeState, fresh port input rfl, isActive], rfl, trivial⟩
        | respond _ _ | perform _ | dummy _ | stop _ => trivial
      · rw [tracked]
        have noStop : ∀ p, label ≠ .stop p := by
          intro p eq
          rw [eq] at h
          cases a <;> simp [RMWAction.toCanonical] at h
        have noHalt : CanonicalObject.haltedAfter (fun _ => false) [label] = fun _ => false := by
          cases label with
          | stop p => exact (noStop p rfl).elim
          | invoke _ _ | respond _ _ | perform _ | dummy _ => rfl
        rw [noHalt]
        exact restWF

private def eraseKey : Event Input Output → CanonicalObject.CanonicalAction Input Output
  | .invoke key input => .invoke key.process input
  | .respond key out => .respond key.process out

private theorem projected_visible_step
    {s t : RMWState M Input V} {a : RMWAction n Input Output}
    (reachable : RMWReachable M apply v0 s) (step : RMWStep M apply s a t) :
    a.toCanonical.filter (external (CanonicalObject.canonicalAutomaton ⟨v0, apply⟩)) =
      a.toEvent.map eraseKey := by
  cases step with
  | invoke _ port _ =>
    simp [RMWAction.toCanonical, RMWAction.toEvent, eraseKey, port, external,
      CanonicalObject.canonicalAutomaton, CanonicalObject.canonicalRole]
  | @reply p key input saved before =>
    have port : key.process = p.val := reachable.keyProcessAligned p key (by
      rw [before]; rfl)
    simp [RMWAction.toCanonical, RMWAction.toEvent, eraseKey, port, external,
      CanonicalObject.canonicalAutomaton, CanonicalObject.canonicalRole]
  | grant _ _ | regRead _ | regWrite _ | beginRelease _ _ _ | finishRelease _ _ _ | mutexInternal _ => rfl

/-- The canonical simulation preserves every interface event, its port and its
payload. The supplied call IDs are erased before numbering by invocation order. -/
theorem projected_visible_trace {s t : RMWState M Input V} {as : List (RMWAction n Input Output)}
    (reachable : RMWReachable M apply v0 s) (run : Fragment M apply s as t) :
    trace (CanonicalObject.canonicalAutomaton ⟨v0, apply⟩) (as.filterMap RMWAction.toCanonical) =
      (as.filterMap RMWAction.toEvent).map eraseKey := by
  induction run with
  | nil => rfl
  | @cons s middle final a as step rest ih =>
    have first := projected_visible_step reachable step
    have later := ih (.step reachable step)
    simp only [trace, List.filter_filterMap, List.map_filterMap] at later ⊢
    simp only [List.filterMap_cons, first, later]

/-- The observed history uses the port's invocation ordinal as its call ID.
Only invocation and response boundaries contribute to this history. -/
def observedHistory (as : List (RMWAction n Input Output)) : History Input Output :=
  CanonicalObject.actionHistory (as.filterMap RMWAction.toCanonical)

/-- The concrete register implementation is atomic on every finite run.
Canonical effect cuts come from the actual protected writes. -/
theorem finite_atomic (contract : MutexContract M)
    {t : RMWState M Input V} {as : List (RMWAction n Input Output)}
    (run : Fragment M apply (RMWState.init M v0) as t) :
    ∃ points : List (Placed (observedHistory as)),
      IntervalWitness (DeterministicStep apply) v0 (observedHistory as) points ∧
        CanonicalObject.ReplayTo ⟨v0, apply⟩ v0 (points.map Prod.fst) t.reg ∧
        points.map (fun point => (point.1.key.process, point.2)) =
          CanonicalObject.performCutsFrom 0 (as.filterMap RMWAction.toCanonical) := by
  obtain ⟨projected, wf⟩ := fragment_projects contract run RMWReachable.init
  have initial : CanonicalObject.canonicalInit ⟨v0, apply⟩
      (canonicalState apply (RMWState.init M v0)) := by
    refine ⟨rfl, ?_, fun _ => rfl⟩
    intro port
    simp [canonicalState, liftPorts, RMWState.init, canonicalPhase]
  have active : activeState (canonicalState apply (RMWState.init M v0)) = fun _ => false := by
    funext port
    simp [activeState, initial.2.1 port, isActive]
  rw [active] at wf
  exact CanonicalObject.finite_safety ⟨initial, projected⟩ wf

theorem Fragment.snoc {s t u : RMWState M Input V}
    {as : List (RMWAction n Input Output)} {a : RMWAction n Input Output}
    (run : Fragment M apply s as t) (step : RMWStep M apply t a u) :
    Fragment M apply s (as ++ [a]) u := by
  induction run with
  | nil => exact .cons step (.nil _)
  | cons first _ ih => exact .cons first (ih step)

/-- The concrete action prefix records every transition before the boundary. -/
def RMWInfExec.prefixActions (e : RMWInfExec M apply v0) : Nat → List (RMWAction n Input Output)
  | 0 => []
  | t + 1 => e.prefixActions t ++ [e.action t]

theorem RMWInfExec.prefix_fragment (e : RMWInfExec M apply v0) (t : Nat) :
    Fragment M apply (RMWState.init M v0) (e.prefixActions t) (e.state t) := by
  induction t with
  | zero => exact e.start.symm ▸ Fragment.nil _
  | succ t ih => exact ih.snoc (e.valid t)

/-- If the execution emits an infinite invocation and response history,
the finite witnesses combine into one coherent witness for the stream. -/
theorem infinite_atomic (e : RMWInfExec M apply v0) (contract : MutexContract M)
    (stream : Nat → Event Input Output)
    (emitted : ∀ k, ∃ t, (observedHistory (e.prefixActions t)).take k = streamPrefix stream k) :
    Nonempty (InfiniteIntervalWitness apply v0 stream) := by
  apply infiniteIntervalWitness_of_prefixes
  intro k
  obtain ⟨t, history⟩ := emitted k
  obtain ⟨_, witness, _, _⟩ := finite_atomic contract (e.prefix_fragment t)
  rw [← history]
  exact intervalWitness_take witness k

end Atomicity

end DistributedAlgorithms.SharedMemory.LockedRMW

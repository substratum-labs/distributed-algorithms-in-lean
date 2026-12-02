import DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite
import DistributedAlgorithms.SharedMemory.StoppingRMWAgreement

/-! Lynch, *Distributed Algorithms* (1996), §12.4, Theorem 12.10 and
Exercise 12.7.

Wait-free agreement for any population `n` and arbitrary value type `V` (with
`DecidableEq V` solely for the typed compare-and-swap cell) using a single
compare-and-swap variable initialized to the distinguished empty value
`none : Option V`.

Each process `i` accesses the shared cell at most once via the restricted CAS
invocation `(none, input)` chosen solely from its local input slot. CAS
atomically returns the prior cell contents `old` and replaces `none` with
`input` while leaving any populated cell `some v` unchanged. On observing
`none`, process `i` adopts its own input as its decision candidate; otherwise it
adopts `some v`.

Because this single CAS invocation yields the exact same `(response, newValue)`
pair as the general RMW `offer` operation of `ReadModifyWriteAgreement`, the
resulting `CompareAndSwapAgreement.Step` coincides pointwise with
`StoppingRMWAgreement.Step`, and the CAS automaton is equal to
`StoppingRMWAgreement.system`. Reusing the identical per-process task partition
(`Fin n` with `owner a = some i`) therefore preserves enabledness of every task
and every fair execution, transporting safety, wait-free termination, and
per-port progress directly from `StoppingRMWAgreement`. -/
namespace DistributedAlgorithms.SharedMemory.CompareAndSwapAgreement

open IOA
open AtomicFirstAgreement (Local)
open SplitRegisterAgreement (AccessRule)
open ReadModifyWriteAgreement (rmw offer afterReturn)
open RestrictedReadModifyWrite (compareAndSwap compareAndSwap_apply)
open StoppingRMWAgreement (Action State algorithmRole owner
  UserWellFormed TraceSafety WaitFreeTermination PerPortProgress)

variable {n : Nat} {V : Type} [DecidableEq V]

/-! ### Typed CAS access rule and operational equivalence with RMW -/

/-- Applying `compareAndSwap` with expected value `none` and replacement
`input` atomically returns the prior cell value `old` and either initializes an
empty cell with `input` or leaves an already-populated cell unchanged. -/
theorem cas_apply_none (input old : Option V) :
    (compareAndSwap (none : Option V)).apply (none, input) old =
      (old, match old with
        | none => input
        | some v => some v) := by
  rw [compareAndSwap_apply]
  cases old <;> simp <;> rfl

/-- Specializing `compareAndSwap` to expected value `none` produces the exact
same `(response, newValue)` pair as Chapter 9's RMW `offer` endofunction. -/
theorem cas_apply_eq_rmw (input old : Option V) :
    (compareAndSwap (none : Option V)).apply (none, input) old =
      (rmw (Option V) none).apply (offer input) old := by
  rw [cas_apply_none]
  cases old <;> rfl

/-- Typed single-CAS access rule: invoke `compareAndSwap` on the `none`-seeded
cell with `(none, input)` chosen solely from the process's local input slot,
then advance to `.decide` using `afterReturn` on the returned old value. -/
def accessRule (input : Option V) :
    AccessRule (compareAndSwap (none : Option V)) (Local V) where
  invocation := (none, input)
  ready p := p.phase = .access ∧ p.input = input
  next p old q := q = afterReturn p old
  total _ _ _ := ⟨_, rfl⟩

/-- Explicit outcome of `accessRule`: the process observes the old cell value
`x` via `afterReturn p x`, while the cell is initialized to `input` if `x = none`
and left unchanged as `some v` if `x = some v`. -/
theorem accessRule_outcome_iff (input : Option V) (p q : Local V) (x y : Option V) :
    (accessRule input).outcome p x q y ↔
      q = afterReturn p x ∧
        y = match x with
          | none => input
          | some v => some v := by
  unfold AccessRule.outcome
  dsimp only [accessRule]
  rewrite [cas_apply_none]
  rfl

/-- Apply the typed CAS access rule to the shared cell for process `i` and
frame every peer `j ≠ i`. -/
def Access (s : AtomicFirstAgreement.State n V) (i : Fin n)
    (t : AtomicFirstAgreement.State n V) : Prop :=
  let rule := accessRule (s.proc i).input
  rule.ready (s.proc i) ∧ rule.outcome (s.proc i) s.x (t.proc i) t.x ∧
    ∀ j, j ≠ i → t.proc j = s.proc j

/-- Explicit operational characterization of a CAS access step on the base
state: process `i` is ready in `.access`, updates its local record from the old
cell value `s.x`, initializes an empty cell with `(s.proc i).input` or leaves a
populated cell unchanged, and frames all peers. -/
theorem access_result {s t : AtomicFirstAgreement.State n V} {i : Fin n} :
    Access s i t ↔
      (s.proc i).phase = .access ∧
      t.proc i = afterReturn (s.proc i) s.x ∧
      t.x = (match s.x with
        | none => (s.proc i).input
        | some v => some v) ∧
      ∀ j, j ≠ i → t.proc j = s.proc j := by
  unfold Access
  dsimp only
  rewrite [accessRule_outcome_iff]
  dsimp only [accessRule]
  exact ⟨fun ⟨⟨hphase, _⟩, ⟨hq, hx⟩, hpeers⟩ => ⟨hphase, hq, hx, hpeers⟩,
         fun ⟨hphase, hq, hx, hpeers⟩ => ⟨⟨hphase, rfl⟩, ⟨hq, hx⟩, hpeers⟩⟩

/-- Unfolding both typed `AccessRule.outcome` definitions and specializing
`compareAndSwap_apply` to expected value `none` shows that CAS `Access`
coincides with `ReadModifyWriteAgreement.Access`. -/
theorem access_iff_rmw (s t : AtomicFirstAgreement.State n V) (i : Fin n) :
    Access s i t ↔ ReadModifyWriteAgreement.Access s i t := by
  unfold Access ReadModifyWriteAgreement.Access AccessRule.outcome
  dsimp only [accessRule, ReadModifyWriteAgreement.accessRule]
  rewrite [cas_apply_eq_rmw]
  rfl

/-! ### Stopping CAS agreement automaton and task partition (Lynch §12.4) -/

/-- Initial state of the stopping CAS agreement automaton: the shared cell
starts at the typed CAS variable's empty initial value `none`, all local
records start in their initial state, and no port is stopped. -/
def start : State n V :=
  let s := StoppingRMWAgreement.start (n := n) (V := V)
  { s with base := { s.base with x := (compareAndSwap (none : Option V)).initial } }

theorem start_cell :
    (start (n := n) (V := V)).base.x = (compareAndSwap (none : Option V)).initial := rfl

theorem start_eq_rmw :
    start (n := n) (V := V) = StoppingRMWAgreement.start := rfl

/-- Transition relation of the stopping CAS agreement automaton. Only `.access`
touches the shared variable, via `CompareAndSwapAgreement.Access` guarded by
`s.stopped i = false`; inputs, stops, and local decisions are shared directly
with `StoppingRMWAgreement.Step`. -/
def Step (s : State n V) : Action n V → State n V → Prop
  | .init i v, t => StoppingRMWAgreement.Step s (.init i v) t
  | .stop i, t => StoppingRMWAgreement.Step s (.stop i) t
  | .access i, t =>
      s.stopped i = false ∧ Access s.base i t.base ∧ t.stopped = s.stopped
  | .decide i v, t => StoppingRMWAgreement.Step s (.decide i v) t

/-- Every CAS transition is equivalent to the corresponding stopping-RMW
transition. -/
theorem step_iff_rmw {s : State n V} {a : Action n V} {t : State n V} :
    Step s a t ↔ StoppingRMWAgreement.Step s a t := by
  cases a with
  | init _ _ => rfl
  | stop _ => rfl
  | access i =>
    constructor
    · rintro ⟨live, acc, hst⟩
      exact ⟨live, (access_iff_rmw s.base t.base i).mp acc, hst⟩
    · rintro ⟨live, acc, hst⟩
      exact ⟨live, (access_iff_rmw s.base t.base i).mpr acc, hst⟩
  | decide _ _ => rfl

/-- Characterization of a guarded CAS `.access` transition via
`AtomicFirstAgreement.access`. -/
theorem step_access_iff {s t : State n V} {i : Fin n} :
    Step s (.access i) t ↔
      s.stopped i = false ∧ (s.base.proc i).phase = .access ∧
      t = { s with base := AtomicFirstAgreement.access s.base i } :=
  step_iff_rmw.trans StoppingRMWAgreement.step_access_iff

theorem step_eq_rmw :
    (Step (n := n) (V := V)) = StoppingRMWAgreement.Step := by
  funext s a t
  exact propext step_iff_rmw

/-- The stopping compare-and-swap agreement I/O automaton (Lynch §12.4,
Theorem 12.10 and Exercise 12.7). -/
def system : Automaton (State n V) (Action n V) where
  initial s := s = start
  role := algorithmRole
  step := Step
  initialized := ⟨start, rfl⟩
  step_labeled := by
    intro _ a _ _ e
    cases a <;> cases e
  input_enabled := by
    intro s a h
    cases a with
    | init i v => exact ⟨StoppingRMWAgreement.receive s i v, rfl⟩
    | stop i => exact ⟨StoppingRMWAgreement.stopProc s i, rfl⟩
    | access _ => cases h
    | decide _ _ => cases h

private theorem automaton_ext {S Act : Type} {A B : Automaton S Act}
    (hrole : A.role = B.role)
    (hinit : A.initial = B.initial)
    (hstep : A.step = B.step) : A = B := by
  cases A
  cases B
  dsimp only at hrole hinit hstep
  subst hrole
  subst hinit
  subst hstep
  rfl

/-- The CAS automaton equals `StoppingRMWAgreement.system`: same action roles,
same initial state, and same transition relation. -/
theorem system_eq_rmw :
    system (n := n) (V := V) = StoppingRMWAgreement.system (n := n) (V := V) :=
  automaton_ext rfl rfl step_eq_rmw

/-- Process-task partition for the CAS automaton: one task per process
`i : Fin n`, owning `access(i)` and `decide(i, v)`. Since the automaton equals
`StoppingRMWAgreement.system` and the task indices and membership predicate are
identical, task enabledness and fairness are preserved exactly. -/
def tasks : TaskPartition (system (n := n) (V := V)) where
  Task := Fin n
  member i a := owner a = some i
  nonempty i := ⟨.access i, rfl⟩
  covers a := by
    rewrite [system_eq_rmw]
    exact StoppingRMWAgreement.tasks.covers a
  disjoint h g := Option.some.inj (h.symm.trans g)

private theorem taskPartition_heq_of_eq {S Act : Type} {A B : Automaton S Act}
    (h : A = B) (P : TaskPartition A) (Q : TaskPartition B)
    (hTask : P.Task = Q.Task)
    (hMem : HEq P.member Q.member) :
    HEq P Q := by
  subst h
  apply heq_of_eq
  cases P
  cases Q
  dsimp only at hTask hMem
  subst hTask
  have hMem' := eq_of_heq hMem
  subst hMem'
  rfl

/-- The CAS task partition equals the stopping-RMW task partition over
`system_eq_rmw`. -/
theorem tasks_heq_rmw :
    HEq (tasks (n := n) (V := V)) (StoppingRMWAgreement.tasks (n := n) (V := V)) :=
  taskPartition_heq_of_eq system_eq_rmw _ _ rfl HEq.rfl

/-! ### Trace and fair-trace transport, and Theorem 12.10 -/

/-- The CAS and stopping-RMW automata have identical trace sets. -/
theorem isTrace_iff_rmw {w : Word (Action n V)} :
    IsTrace (system (n := n) (V := V)) w ↔
      IsTrace (StoppingRMWAgreement.system (n := n) (V := V)) w := by
  rewrite [system_eq_rmw]
  rfl

private theorem isFairTrace_iff_of_heq {S Act : Type} {A B : Automaton S Act}
    (hAB : A = B) {P : TaskPartition A} {Q : TaskPartition B}
    (hPQ : HEq P Q) (w : Word Act) :
    IsFairTrace P w ↔ IsFairTrace Q w := by
  subst hAB
  cases eq_of_heq hPQ
  rfl

/-- Process-task fairness is preserved identically: the CAS and stopping-RMW
automata have the exact same fair traces. -/
theorem isFairTrace_iff_rmw {w : Word (Action n V)} :
    IsFairTrace (tasks (n := n) (V := V)) w ↔
      IsFairTrace (StoppingRMWAgreement.tasks (n := n) (V := V)) w :=
  isFairTrace_iff_of_heq system_eq_rmw tasks_heq_rmw w

/-- Stronger per-port progress for the CAS algorithm: any surviving port that
receives an input decides on every fair trace, even if peer inputs never
arrive. -/
theorem trace_per_port_progress {w : Word (Action n V)}
    (tr : IsFairTrace (tasks (n := n) (V := V)) w) :
    PerPortProgress w :=
  StoppingRMWAgreement.trace_per_port_progress (isFairTrace_iff_rmw.mp tr)

/-- Lynch (1996), §12.4, Theorem 12.10 and Exercise 12.7. Using a single
compare-and-swap variable, the `n`-process algorithm satisfies agreement safety
on all traces with one-shot user inputs and wait-free termination on all fair
traces. -/
theorem theorem_12_10 :
    (∀ w : Word (Action n V), IsTrace (system (n := n) (V := V)) w →
      UserWellFormed w → UserWellFormed w ∧ TraceSafety w) ∧
    (∀ w : Word (Action n V), IsFairTrace (tasks (n := n) (V := V)) w →
      WaitFreeTermination w) :=
  ⟨fun w tr users =>
      (StoppingRMWAgreement.theorem_12_9 (n := n) (V := V)).1 w
        (isTrace_iff_rmw.mp tr) users,
    fun w tr =>
      (StoppingRMWAgreement.theorem_12_9 (n := n) (V := V)).2 w
        (isFairTrace_iff_rmw.mp tr)⟩

end DistributedAlgorithms.SharedMemory.CompareAndSwapAgreement

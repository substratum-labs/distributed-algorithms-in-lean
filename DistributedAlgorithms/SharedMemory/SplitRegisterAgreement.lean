import DistributedAlgorithms.SharedMemory.LocalReplay
import DistributedAlgorithms.SharedMemory.AtomicFirstAgreement
import DistributedAlgorithms.IOA.FairExtensionPrefix
import DistributedAlgorithms.IOA.Simulation

/-! Nancy A. Lynch, *Distributed Algorithms* (Morgan Kaufmann, 1996), §9.4,
printed pp. 244–247. Typed access semantics and the safety counterexample of
Example 9.4.1. -/
namespace DistributedAlgorithms.SharedMemory.SplitRegisterAgreement

open IOA
open LocalReplay (Direction)

/-- A deterministic shared variable specifies a single starting value. -/
structure VariableType where
  Value : Type
  initial : Value
  Invocation : Type
  Response : Type
  apply : Invocation → Value → Response × Value

/-- One labelled access invokes a fixed operation. Its local relation may allow
several successors for the same response. -/
structure AccessRule (T : VariableType) (L : Type) where
  invocation : T.Invocation
  ready : L → Prop
  next : L → T.Response → L → Prop
  total : ∀ p, ready p → ∀ x, ∃ q, next p (T.apply invocation x).1 q

/-- Both projections come from the same invocation on the prestate. -/
def AccessRule.outcome {T L} (a : AccessRule T L) (p : L) (x : T.Value)
    (q : L) (y : T.Value) : Prop :=
  let result := T.apply a.invocation x
  a.next p result.1 q ∧ y = result.2

theorem AccessRule.enabled_iff {T L} (a : AccessRule T L) (p : L) (x : T.Value) :
    (∃ q y, a.ready p ∧ a.outcome p x q y) ↔ a.ready p := by
  refine ⟨fun ⟨_, _, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨q, hq⟩ := a.total p h x
  exact ⟨q, _, h, hq, rfl⟩

inductive Invocation (X : Type) where
  | read
  | write (value : X)

inductive Response (X : Type) where
  | value (x : X)
  | ack

def register (X : Type) (initial : X) : VariableType where
  Value := X
  initial := initial
  Invocation := Invocation X
  Response := Response X
  apply
    | .read, x => (.value x, x)
    | .write y, _ => (.ack, y)

inductive Phase where
  | idle | read | write | decide | done
  deriving DecidableEq

structure Local (V : Type) where
  phase : Phase
  input : Option V
  output : Option V

variable {n : Nat} {V : Type}

/-- The empty register is distinct even from a datum that is itself an Option.none. -/
abbrev cell (V : Type) := register (Option V) none

inductive Access (V : Type) where
  | read
  | write (v : V)

def afterRead (p : Local V) : Option V → Local V
  | none => { p with phase := .write, output := p.input }
  | some v => { p with phase := .decide, output := some v }

def accessRule : Access V → AccessRule (cell V) (Local V)
  | .read => {
      invocation := .read
      ready := fun p => p.phase = .read
      next := fun p r q => match r with
        | .value x => q = afterRead p x
        | .ack => False
      total := fun _ _ _ => ⟨_, rfl⟩ }
  | .write v => {
      invocation := .write (some v)
      ready := fun p => p.phase = .write ∧ p.input = some v
      next := fun p r q => r = .ack ∧ q = { p with phase := .decide }
      total := fun _ _ _ => ⟨_, rfl, rfl⟩ }

def receive (p : Local V) (v : V) : Local V :=
  { p with input := some v, phase := if p.phase = .idle then .read else p.phase }

def port : (d : Direction) → V → Local V → Local V → Prop
  | .input, v, p, q => q = receive p v
  | .output, v, p, q => p.phase = .decide ∧ p.output = some v ∧ q = { p with phase := .done }

/-- One register, one proposal and decision port per value at each process. -/
abbrev signature (n : Nat) (V : Type) : LocalReplay.Signature n where
  Var := Unit
  Value := fun _ => (cell V).Value
  Proc := fun _ => Local V
  User := fun _ => Unit
  Port := fun _ _ => V
  Local := fun _ => Empty
  Access := fun _ _ => Access V
  Private := fun _ => Empty

def rules (n : Nat) (V : Type) : LocalReplay.Rules (signature n V) where
  procStart := fun _ p => p = ⟨.idle, none, none⟩
  varStart := fun _ x => x = (cell V).initial
  userStart := fun _ _ => True
  procInit := fun _ => ⟨_, rfl⟩
  varInit := fun _ => ⟨_, rfl⟩
  userInit := fun _ => ⟨(), trivial⟩
  port := fun {_ d} => port d
  localStep := fun a => nomatch a
  ready := fun a => (accessRule a).ready
  outcome := fun a => (accessRule a).outcome
  accessTotal := fun a p h x => ((accessRule a).enabled_iff p x).2 h |>.elim
    fun q ⟨y, _, hy⟩ => ⟨q, y, hy⟩
  userPort := fun _ _ _ => True
  privateStep := fun a => nomatch a
  procInput := fun _ _ => ⟨_, rfl⟩
  userInput := fun _ _ => ⟨(), trivial⟩

abbrev State (n : Nat) (V : Type) := LocalReplay.SystemState (signature n V)
abbrev Action (n : Nat) (V : Type) := LocalReplay.Action (signature n V)
abbrev system (n : Nat) (V : Type) := LocalReplay.system (rules n V)

def init (i : Fin n) (v : V) : Action n V := ⟨i, .port .input v⟩
def read (i : Fin n) : Action n V := ⟨i, .access () .read⟩
def write (i : Fin n) (v : V) : Action n V := ⟨i, .access () (.write v)⟩
def decide (i : Fin n) (v : V) : Action n V := ⟨i, .port .output v⟩

def start : State n V := ⟨fun _ => ⟨.idle, none, none⟩, fun _ => (cell V).initial⟩

/-- A concrete successor for the single-cell signature. -/
def update (s : State n V) (i : Fin n) (q : Local V) (x : Option V) : State n V :=
  ⟨Function.update s.proc i q, fun _ => x⟩

private theorem port_step (s : State n V) (i : Fin n) (d : Direction) (v : V) (q : Local V)
    (h : port d v (s.proc i) q) :
    (system n V).step s ⟨i, .port d v⟩ (update s i q (s.heap ())) := by
  refine ⟨?_, ⟨?_, rfl⟩, fun j ne => Function.update_of_ne ne ..⟩
  · cases d <;> simp [LocalReplay.systemRole]
  · exact (congrArg (port d v (s.proc i)) (Function.update_self i q s.proc)).mpr h

private theorem access_step (s : State n V) (i : Fin n) (a : Access V) (q : Local V)
    (y : Option V) (h : (accessRule a).ready (s.proc i))
    (out : (accessRule a).outcome (s.proc i) (s.heap ()) q y) :
    (system n V).step s ⟨i, .access () a⟩ (update s i q y) := by
  refine ⟨(by simp [LocalReplay.systemRole]), ⟨h, ?_, fun x ne => (ne (Unit.ext x ())).elim⟩,
    fun j ne => Function.update_of_ne ne ..⟩
  exact (congrArg (fun l => (accessRule a).outcome (s.proc i) (s.heap ()) l y)
    (Function.update_self i q s.proc)).mpr out

/-- Existence of a global access step depends only on the owner's local guard. -/
theorem access_enabled_iff (s : State n V) (i : Fin n) (a : Access V) :
    (∃ t, (system n V).step s ⟨i, .access () a⟩ t) ↔ (accessRule a).ready (s.proc i) := by
  refine ⟨fun ⟨_, st⟩ => st.2.1.1, fun h => ?_⟩
  obtain ⟨q, y, _, out⟩ := ((accessRule a).enabled_iff (s.proc i) (s.heap ())).2 h
  exact ⟨_, access_step s i a q y h out⟩

theorem init_step (s : State n V) (i : Fin n) (v : V) :
    (system n V).step s (init i v) (update s i (receive (s.proc i) v) (s.heap ())) :=
  port_step s i .input v _ rfl

theorem read_step (s : State n V) (i : Fin n) (h : (s.proc i).phase = .read) :
    (system n V).step s (read i) (update s i (afterRead (s.proc i) (s.heap ())) (s.heap ())) :=
  access_step s i .read _ _ h ⟨rfl, rfl⟩

theorem write_step (s : State n V) (i : Fin n) (v : V)
    (h : (s.proc i).phase = .write) (input : (s.proc i).input = some v) :
    (system n V).step s (write i v) (update s i { s.proc i with phase := .decide } (some v)) :=
  access_step s i (.write v) _ _ ⟨h, input⟩ ⟨⟨rfl, rfl⟩, rfl⟩

theorem decide_step (s : State n V) (i : Fin n) (v : V)
    (h : (s.proc i).phase = .decide) (output : (s.proc i).output = some v) :
    (system n V).step s (decide i v) (update s i { s.proc i with phase := .done } (s.heap ())) :=
  port_step s i .output v _ ⟨h, output, rfl⟩

def schedule (u v : V) : List (Action 2 V) :=
  [init 0 u, init 1 v, read 0, read 1, write 0 u, write 1 v, decide 0 u, decide 1 v]

def visible (u v : V) : List (Action 2 V) := [init 0 u, init 1 v, decide 0 u, decide 1 v]

/-- The second write wins the register while each reader keeps its saved output. -/
theorem initialized_execution (u v : V) :
    ∃ t, InitialExecution (system 2 V) start (schedule u v) t ∧ t.heap () = some v ∧
      t.proc 0 = ⟨.done, some u, some u⟩ ∧ t.proc 1 = ⟨.done, some v, some v⟩ := by
  have run : Execution (system 2 V) start (schedule u v) _ :=
    .cons (init_step _ 0 u) <| .cons (init_step _ 1 v) <|
    .cons (read_step _ 0 rfl) <| .cons (read_step _ 1 rfl) <|
    .cons (write_step _ 0 u rfl rfl) <| .cons (write_step _ 1 v rfl rfl) <|
    .cons (decide_step _ 0 u rfl rfl) <| .cons (decide_step _ 1 v rfl rfl) (.nil _)
  exact ⟨_, ⟨⟨fun _ => rfl, fun _ => rfl⟩, run⟩, rfl, rfl, rfl⟩

theorem visible_trace (u v : V) : FiniteTrace (system 2 V) (visible u v) := by
  obtain ⟨t, run, _⟩ := initialized_execution u v
  exact ⟨start, t, schedule u v, run.1, run.2, rfl⟩

def Agrees (w : List (Action n V)) : Prop :=
  ∀ i j u v, decide i u ∈ w → decide j v ∈ w → u = v

theorem disagreement {u v : V} (ne : u ≠ v) :
    FiniteTrace (system 2 V) (visible u v) ∧ ¬ Agrees (visible u v) := by
  refine ⟨visible_trace u v, fun h => ne (h 0 1 u v ?_ ?_)⟩ <;> simp [visible]

/-- A reachable pair of finished processes and the corresponding safety violation. -/
theorem reachable_disagreement :
    (∃ t, (system 2 Nat).Reachable t ∧ t.heap () = some 9 ∧
      t.proc 0 = ⟨.done, some 4, some 4⟩ ∧ t.proc 1 = ⟨.done, some 9, some 9⟩) ∧
    FiniteTrace (system 2 Nat) (visible 4 9) ∧ ¬ Agrees (visible (V := Nat) 4 9) := by
  obtain ⟨t, run, values⟩ := initialized_execution (V := Nat) 4 9
  exact ⟨⟨t, ⟨start, schedule 4 9, run⟩, values⟩, disagreement (by decide : (4 : Nat) ≠ 9)⟩

/-- The same four external events in the alphabet of Example 9.1.1. -/
theorem atomic_excludes_trace {u v : V} (ne : u ≠ v) :
    ¬ FiniteTrace (AtomicFirstAgreement.system (n := 2))
      [.init 0 u, .init 1 v, .decide 0 u, .decide 1 v] := by
  intro tr
  have safe := AtomicFirstAgreement.trace_safety ((isTrace_ofList_iff_finiteTrace _ _).2 tr)
  exact ne (safe.agreement (k := 2) (m := 3) (i := 0) (j := 1) rfl rfl)

/-- On p. 246, process 0 is ready for its atomic access in both states. Any
register invocation chosen from its local record misses one of the two cell updates. -/
theorem single_invocation_mismatch {u v : V} (ne : u ≠ v) :
    ∃ empty full : AtomicFirstAgreement.State 2 V,
      AtomicFirstAgreement.system.Reachable empty ∧ AtomicFirstAgreement.system.Reachable full ∧
      empty.x = none ∧ full.x = some v ∧
      empty.proc 0 = ⟨.access, some u, none⟩ ∧ full.proc 0 = empty.proc 0 ∧
      ∀ choose : AtomicFirstAgreement.Local V → (cell V).Invocation,
        ¬ (((cell V).apply (choose (empty.proc 0)) empty.x).2 = (AtomicFirstAgreement.access empty 0).x ∧
           ((cell V).apply (choose (full.proc 0)) full.x).2 = (AtomicFirstAgreement.access full 0).x) := by
  let empty := AtomicFirstAgreement.receive (AtomicFirstAgreement.start (n := 2)) 0 u
  let pending := AtomicFirstAgreement.receive empty 1 v
  let full := AtomicFirstAgreement.access pending 1
  have first : InitialExecution AtomicFirstAgreement.system AtomicFirstAgreement.start
      [.init 0 u] empty := ⟨rfl, .cons (.init _ 0 u) (.nil _)⟩
  refine ⟨empty, full, ⟨_, _, first⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact ⟨_, _, first.1, (first.2.snoc (.init empty 1 v)).snoc (.access pending 1 rfl)⟩
  · intro choose
    let op := choose (empty.proc 0)
    change ¬ (((cell V).apply op none).2 = some u ∧ ((cell V).apply op (some v)).2 = some v)
    cases op with
    | read => exact fun ⟨h, _⟩ => nomatch h
    | write w => exact fun ⟨hu, hv⟩ => ne (Option.some.inj (hu.symm.trans hv))

end DistributedAlgorithms.SharedMemory.SplitRegisterAgreement

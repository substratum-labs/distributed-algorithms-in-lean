import DistributedAlgorithms.SharedMemory.SplitRegisterAgreement

/-! Lynch, *Distributed Algorithms* (1996), §9.4, Example 9.4.2, pp. 247–248.
Represent the single access of Example 9.1.1 by a read-modify-write variable. -/
namespace DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement

open IOA
open AtomicFirstAgreement (Local State Action)
open SplitRegisterAgreement (VariableType AccessRule)

/-- Invoke any endofunction on the cell. The response and new contents are the
two components of one result. -/
def rmw (X : Type) (x₀ : X) : VariableType where
  Value := X
  initial := x₀
  Invocation := X → X
  Response := X
  apply h x := (x, h x)

variable {V : Type} {n : Nat}

/-- Capture the current input slot when selecting the invocation. -/
def offer (input : Option V) : Option V → Option V
  | none => input
  | some v => some v

/-- The process sees its own record and the response from the cell. -/
def afterReturn (p : Local V) (old : Option V) : Local V :=
  { p with phase := .decide, output := match old with
    | none => p.input
    | some v => some v }

def accessRule (input : Option V) : AccessRule (rmw (Option V) none) (Local V) where
  invocation := offer input
  ready p := p.phase = .access ∧ p.input = input
  next p old q := q = afterReturn p old
  total _ _ _ := ⟨_, rfl⟩

/-- Apply the selected typed rule to the named cell and frame every peer. -/
def Access (s : State n V) (i : Fin n) (t : State n V) : Prop :=
  let rule := accessRule (s.proc i).input
  rule.ready (s.proc i) ∧ rule.outcome (s.proc i) s.x (t.proc i) t.x ∧
    ∀ j, j ≠ i → t.proc j = s.proc j

/-- Both directions fix the complete successor, even for a ready record
outside the set of initialized executions. -/
theorem access_iff (s t : State n V) (i : Fin n) :
    Access s i t ↔ (s.proc i).phase = .access ∧ t = AtomicFirstAgreement.access s i := by
  have cell : offer (s.proc i).input s.x = (s.x <|> (s.proc i).input) := by
    cases s.x <;> rfl
  have actor : afterReturn (s.proc i) s.x =
      { s.proc i with phase := .decide, output := s.x <|> (s.proc i).input } := by
    cases s.x <;> rfl
  constructor
  · rintro ⟨⟨ready, _⟩, ⟨hq, hx⟩, peers⟩
    refine ⟨ready, ?_⟩
    have hp : t.proc = (AtomicFirstAgreement.access s i).proc := by
      funext j
      by_cases eq : j = i
      · subst j
        simpa only [AtomicFirstAgreement.access, Function.update_self] using hq.trans actor
      · simpa only [AtomicFirstAgreement.access, Function.update_of_ne eq] using peers j eq
    exact congrArg₂ State.mk (hx.trans cell) hp
  · rintro ⟨ready, rfl⟩
    refine ⟨⟨ready, rfl⟩, ⟨?_, cell.symm⟩, fun _ ne => Function.update_of_ne ne ..⟩
    change (AtomicFirstAgreement.access s i).proc i = afterReturn (s.proc i) s.x
    simpa only [AtomicFirstAgreement.access, Function.update_self] using actor.symm

/-- Use the same labels and port actions as Example 9.1.1. -/
def Step (s : State n V) : Action n V → State n V → Prop
  | .init i v, t => t = AtomicFirstAgreement.receive s i v
  | .access i, t => Access s i t
  | .decide i v, t => (s.proc i).phase = .decide ∧ (s.proc i).output = some v ∧
      t = AtomicFirstAgreement.finish s i
  | .dummy _, _ => False

theorem step_iff {s t : State n V} {a : Action n V} :
    Step s a t ↔ AtomicFirstAgreement.Step s a t := by
  constructor
  · cases a with
    | init i v => rintro rfl; exact .init ..
    | access i =>
      intro h
      obtain ⟨ready, rfl⟩ := (access_iff ..).mp h
      exact .access _ _ ready
    | decide i v => rintro ⟨ready, out, rfl⟩; exact .decide _ _ _ ready out
    | dummy i => exact False.elim
  · intro st
    cases st with
    | init => rfl
    | access i ready => exact (access_iff ..).mpr ⟨ready, rfl⟩
    | decide i v ready out => exact ⟨ready, out, rfl⟩

def start : State n V :=
  ⟨(rmw (Option V) none).initial, fun _ => ⟨.idle, none, none⟩⟩

def system : Automaton (State n V) (Action n V) where
  initial s := s = start
  role := AtomicFirstAgreement.system.role
  step := Step
  initialized := ⟨start, rfl⟩
  step_labeled h := AtomicFirstAgreement.system.step_labeled (step_iff.mp h)
  input_enabled s a h := by
    obtain ⟨t, st⟩ := AtomicFirstAgreement.system.input_enabled s a h
    exact ⟨t, step_iff.mpr st⟩

theorem system_eq : system (n := n) (V := V) = AtomicFirstAgreement.system := by
  unfold system AtomicFirstAgreement.system
  congr 1
  funext s a t
  exact propext step_iff

/-- Keep the task of each process along the equality of automata. -/
def tasks : TaskPartition (system (n := n) (V := V)) :=
  system_eq.symm ▸ AtomicFirstAgreement.tasks

theorem trace_iff {w : Word (Action n V)} :
    IsTrace system w ↔ IsTrace AtomicFirstAgreement.system w := by rw [system_eq]

theorem fair_trace_iff {w : Word (Action n V)} :
    IsFairTrace tasks w ↔ IsFairTrace AtomicFirstAgreement.tasks w := by
  have transport {A B : Automaton (State n V) (Action n V)} (e : A = B) (P : TaskPartition A) :
      IsFairTrace (e ▸ P : TaskPartition B) w ↔ IsFairTrace P w := by
    subst B
    rfl
  exact transport system_eq.symm AtomicFirstAgreement.tasks

theorem trace_safety {w : Word (Action n V)} (tr : IsTrace system w) :
    AtomicFirstAgreement.TraceSafety w :=
  AtomicFirstAgreement.trace_safety (trace_iff.mp tr)

theorem fair_satisfies :
    (AtomicFirstAgreement.specification (n := n) (V := V)).FairSatisfies tasks := by
  apply AtomicFirstAgreement.fair_trace_transfer tasks
  · rw [system_eq]
    exact AtomicFirstAgreement.fair_satisfies.1
  · exact fun _ => fair_trace_iff.mp

end DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement

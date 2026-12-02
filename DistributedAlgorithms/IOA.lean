import Std

/-! Finite I/O automata, following Lynch and Tuttle, *An Introduction to
Input/Output Automata*, §3, and MIT 6.852J lecture 7. -/
namespace DistributedAlgorithms.IOA

inductive Role where
  | input | output | internal | absent
  deriving DecidableEq, Repr

structure Automaton (State Action : Type) where
  role : Action → Role
  initial : State → Prop
  step : State → Action → State → Prop
  initialized : ∃ s, initial s
  step_labeled : ∀ {s a t}, step s a t → role a ≠ .absent
  input_enabled : ∀ s a, role a = .input → ∃ t, step s a t

def Compatible (A : Automaton S Act) (B : Automaton T Act) : Prop :=
  ∀ a, (A.role a = .output → B.role a ≠ .output) ∧
    (A.role a = .internal → B.role a = .absent) ∧
    (B.role a = .internal → A.role a = .absent)

def combinedRole : Role → Role → Role
  | .output, _ => .output
  | _, .output => .output
  | .internal, _ => .internal
  | _, .internal => .internal
  | .input, _ => .input
  | _, .input => .input
  | _, _ => .absent

def Participates (A : Automaton S Act) (s : S) (a : Act) (t : S) : Prop :=
  if A.role a = .absent then t = s else A.step s a t

def product (A : Automaton S Act) (B : Automaton T Act)
    (compat : Compatible A B) : Automaton (S × T) Act where
  role a := combinedRole (A.role a) (B.role a)
  initial s := A.initial s.1 ∧ B.initial s.2
  step s a t := combinedRole (A.role a) (B.role a) ≠ .absent ∧
    Participates A s.1 a t.1 ∧ Participates B s.2 a t.2
  initialized := by
    obtain ⟨s, hs⟩ := A.initialized
    obtain ⟨t, ht⟩ := B.initialized
    exact ⟨(s,t), hs, ht⟩
  step_labeled := by intro s a t h; exact h.1
  input_enabled := by
    intro s a h
    have hc := compat a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [combinedRole, Participates]
    · obtain ⟨x, hx⟩ := A.input_enabled s.1 a ha
      obtain ⟨y, hy⟩ := B.input_enabled s.2 a hb
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · obtain ⟨x, hx⟩ := A.input_enabled s.1 a ha
      exact ⟨x, hx⟩
    · obtain ⟨y, hy⟩ := B.input_enabled s.2 a hb
      exact ⟨y, hy⟩

theorem product_input_enabled (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s : S × T) (a : Act)
    (ha : (product A B h).role a = .input) :
    ∃ t, (product A B h).step s a t :=
  (product A B h).input_enabled s a ha

theorem product_initial_iff (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s : S × T) :
    (product A B h).initial s ↔ A.initial s.1 ∧ B.initial s.2 := Iff.rfl

inductive Execution (A : Automaton S Act) : S → List Act → S → Prop where
  | nil (s) : Execution A s [] s
  | cons {s t u a as} : A.step s a t → Execution A t as u → Execution A s (a :: as) u

def signature (A : Automaton S Act) (a : Act) : Bool := A.role a != .absent
def external (A : Automaton S Act) (a : Act) : Bool :=
  A.role a == .input || A.role a == .output

def trace (A : Automaton S Act) (as : List Act) : List Act := as.filter (external A)

theorem project_left (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s t : S × T} {as : List Act} (run : Execution (product A B h) s as t) :
    Execution A s.1 (as.filter (signature A)) t.1 := by
  induction run with
  | nil => exact .nil _
  | @cons s t u a as step run ih =>
    by_cases ha : A.role a = .absent
    · have eq : t.1 = s.1 := by simpa [product, Participates, ha] using step.2.1
      simpa [signature, ha, eq] using ih
    · have st : A.step s.1 a t.1 := by simpa [product, Participates, ha] using step.2.1
      have hf : signature A a = true := by simp [signature, ha]
      simpa [List.filter_cons, hf] using (Execution.cons st ih)

theorem project_right (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s t : S × T} {as : List Act} (run : Execution (product A B h) s as t) :
    Execution B s.2 (as.filter (signature B)) t.2 := by
  induction run with
  | nil => exact .nil _
  | @cons s t u a as step run ih =>
    by_cases ha : B.role a = .absent
    · have eq : t.2 = s.2 := by simpa [product, Participates, ha] using step.2.2
      simpa [signature, ha, eq] using ih
    · have st : B.step s.2 a t.2 := by simpa [product, Participates, ha] using step.2.2
      have hf : signature B a = true := by simp [signature, ha]
      simpa [List.filter_cons, hf] using (Execution.cons st ih)

/-- A finite execution starts in a designated initial state; a fragment need not. -/
def InitialExecution (A : Automaton S Act) (s : S) (as : List Act) (t : S) : Prop :=
  A.initial s ∧ Execution A s as t

theorem project_initialized (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s t : S × T} {as : List Act} (run : InitialExecution (product A B h) s as t) :
    InitialExecution A s.1 (as.filter (signature A)) t.1 ∧
    InitialExecution B s.2 (as.filter (signature B)) t.2 :=
  ⟨⟨run.1.1, project_left A B h run.2⟩, ⟨run.1.2, project_right A B h run.2⟩⟩

theorem trace_project_left (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (as : List Act) :
    (trace (product A B h) as).filter (external A) = trace A (as.filter (signature A)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hc := h a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [trace, external, signature, product, combinedRole]

theorem trace_project_right (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (as : List Act) :
    (trace (product A B h) as).filter (external B) = trace B (as.filter (signature B)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hc := h a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [trace, external, signature, product, combinedRole]

end DistributedAlgorithms.IOA

import DistributedAlgorithms.IOA.ProcessChannelSafety

/-! Lynch, *Distributed Algorithms*, Example 8.2.1, pp. 209–210.
An initialized finite execution and the endpoints of its visible trace. -/
namespace DistributedAlgorithms.IOA.TwoProcessAddition

open ProcessChannelSafety

abbrev p₁ := false
abbrev p₂ := true
def forward : DecisionNetwork.Channel Bool := ⟨(p₁, p₂), by decide⟩
def backward : DecisionNetwork.Channel Bool := ⟨(p₂, p₁), by decide⟩

/-- In the product alphabet the extra summand is empty. -/
def message : Nat ≃ Nat ⊕ Empty := (Equiv.sumEmpty Nat Empty).symm

abbrev Label := Action Bool Nat Empty Nat
def addition (x : Bool → Nat) := x p₁ + x p₂
noncomputable abbrev system := network (E := Empty) addition
abbrev ProductState := (c : Component Bool) → LocalState Nat Empty c

/-- Both messages are received before either process replaces its own input. -/
def history : List Label :=
  [.init p₁ 2, .init p₂ 1, .send forward (message 2), .receive forward (message 2),
   .send backward (message 1), .receive backward (message 1), .init p₁ 4, .init p₂ 0,
   .decide p₁ 5, .decide p₂ 2]

/-- Filtering the product schedule keeps every shared send and receive. -/
theorem visible_history (xs : List Label) : trace system xs = xs := by
  apply List.filter_eq_self.mpr
  intro a _
  cases hp : producer a <;> simp [external, network_role, hp]

/-- Apply the eight updates before the two read-only decisions. -/
def exchanged : DecisionNetwork.State Bool Nat := Id.run do
  let s := DecisionNetwork.empty Bool Nat
  let s := (s.write (p₁, p₁) 2).write (p₂, p₂) 1
  let s := (s.enqueue forward 2).receive forward 2 []
  let s := (s.enqueue backward 1).receive backward 1 []
  return (s.write (p₁, p₁) 4).write (p₂, p₂) 0

/-- Each shared label takes one synchronized product step. The send and FIFO
guards and both complete decision vectors are discharged at their actual states. -/
theorem initialized_execution :
    InitialExecution system (coordinates (DecisionNetwork.empty Bool Nat)) history
      (coordinates exchanged) := by
  refine ⟨empty_initial addition, ?_⟩
  refine Execution.cons (merged_step (.init p₁ 2)) ?_
  refine Execution.cons (merged_step (.init p₂ 1)) ?_
  refine Execution.cons (merged_step (.send forward 2 rfl)) ?_
  refine Execution.cons (merged_step (.deliver forward 2 [] rfl)) ?_
  refine Execution.cons (merged_step (.send backward 1 rfl)) ?_
  refine Execution.cons (merged_step (.deliver backward 1 [] rfl)) ?_
  refine Execution.cons (merged_step (.init p₁ 4)) ?_
  refine Execution.cons (merged_step (.init p₂ 0)) ?_
  refine Execution.cons (merged_step (.decide p₁ (fun j => if j then 1 else 4)
    (by intro j; cases j <;> rfl))) ?_
  refine Execution.cons (merged_step (.decide p₂ (fun j => if j then 0 else 2)
    (by intro j; cases j <;> rfl))) (.nil _)

private def processAfter (i : Bool) (s : Bool → Option Nat) : Label → Bool → Option Nat
  | .init _ v => Function.update s i (some v)
  | .receive e (.inl v) => Function.update s e.val.1 (some v)
  | _ => s

/-- For a legal local transition the label fixes the row update. -/
private theorem process_update {i s a t} (h : ProcessStep (E := Empty) addition i s a t) :
    t = processAfter i s a := by
  cases h <;> rfl

/-- Product determinacy for a given label follows coordinate by coordinate.
A channel either appends the message or removes the uniquely matching head. -/
theorem step_unique {s t u : ProductState} {a} (ht : system.step s a t)
    (hu : system.step s a u) : t = u := by
  funext c
  have left := ht.2 c
  have right := hu.2 c
  unfold Participates at left right
  split at left
  · rename_i absent
    rw [ite_eq_left absent] at right
    exact left.trans right.symm
  · rename_i present
    rw [ite_eq_right present] at right
    cases c with
    | inl i => exact (process_update left).trans (process_update right).symm
    | inr e =>
      obtain ⟨p, hp, st⟩ := left
      obtain ⟨q, hq, su⟩ := right
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      obtain ⟨port, m⟩ := p
      cases port <;> first
        | exact st.trans su.symm
        | exact (List.cons.inj (st.2.symm.trans su.2)).2

/-- Product initialization fixes every coordinate, and determinacy propagates
along the entire action list. -/
theorem endpoint_unique {s s' t u : ProductState} {xs}
    (left : InitialExecution system s xs t) (right : InitialExecution system s' xs u) :
    t = u := by
  have start : s = s' := by
    funext c
    cases c with
    | inl i => exact (left.1 (.inl i)).trans (right.1 (.inl i)).symm
    | inr e => exact (left.1 (.inr e)).trans (right.1 (.inr e)).symm
  subst s'
  obtain ⟨init, run⟩ := left
  obtain ⟨init', other⟩ := right
  clear init init'
  induction run generalizing u with
  | nil => cases other; rfl
  | cons st _ ih =>
    cases other with
    | cons st' tail =>
      cases step_unique st st'
      exact ih tail

/-- The four stored entries, in source order, and the contents of both FIFOs. -/
def finalContents (t : ProductState) : Prop :=
  t (.inl p₁) p₁ = some 4 ∧ t (.inl p₁) p₂ = some 1 ∧
  t (.inl p₂) p₁ = some 2 ∧ t (.inl p₂) p₂ = some 0 ∧
  t (.inr forward) = [] ∧ t (.inr backward) = []

/-- The visible word occurs, and every initialized execution producing it has
the same stored values and empty queues. -/
theorem addition_trace : FiniteTrace system history ∧
    ∀ {s xs t}, InitialExecution system s xs t → trace system xs = history → finalContents t := by
  refine ⟨⟨_, _, history, initialized_execution.1, initialized_execution.2, visible_history _⟩, ?_⟩
  intro s xs t run obs
  rw [visible_history] at obs
  subst xs
  rw [endpoint_unique run initialized_execution]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end DistributedAlgorithms.IOA.TwoProcessAddition

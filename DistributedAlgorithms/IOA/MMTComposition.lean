import DistributedAlgorithms.IOA.MMT

/-! Binary composition of compatible MMT timed I/O automata, following Lynch,
*Distributed Algorithms*, §23.1.

This module builds the binary MMT product over `IOA.product` with task index
`Fin (n + m)`, packages the clock/configuration projections and pairing, proves
exact component-local task enablement, initial, terminal finite-task, single-step
(via idle steps on absent actions), finite execution, and `Nat`-indexed infinite
aligned-run correspondences with exact time-divergence equivalence, and provides
retiming across absent steps to ordinary local executions. -/
namespace DistributedAlgorithms.IOA.MMT

universe u

/-! ### Sum-index helpers for `Fin (n + m)` -/

private abbrev addCases {n m : Nat} {α : Sort u}
    (left : Fin n → α) (right : Fin m → α) (c : Fin (n + m)) : α :=
  Fin.addCases (motive := fun _ => α) left right c

private theorem addCases_castAdd {n m : Nat} {α : Sort u}
    (left : Fin n → α) (right : Fin m → α) (i : Fin n) :
    addCases left right (Fin.castAdd m i) = left i :=
  Fin.addCases_left (motive := fun _ => α) i

private theorem addCases_natAdd {n m : Nat} {α : Sort u}
    (left : Fin n → α) (right : Fin m → α) (j : Fin m) :
    addCases left right (Fin.natAdd n j) = right j :=
  Fin.addCases_right (motive := fun _ => α) j

theorem castAdd_injective {n m : Nat} {i₁ i₂ : Fin n}
    (h : Fin.castAdd m i₁ = Fin.castAdd m i₂) : i₁ = i₂ :=
  Fin.ext (congrArg (Fin.val : Fin (n + m) → Nat) h)

theorem natAdd_injective {n m : Nat} {j₁ j₂ : Fin m}
    (h : Fin.natAdd n j₁ = Fin.natAdd n j₂) : j₁ = j₂ := by
  apply Fin.ext
  have hv : n + j₁.val = n + j₂.val := congrArg Fin.val h
  omega

theorem castAdd_ne_natAdd {n m : Nat} (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have hv : i.val = n + j.val := congrArg Fin.val h
  have hi : i.val < n := i.isLt
  omega

/-! ### Role and signature helpers -/

theorem combinedRole_ne_absent_iff (r₁ r₂ : IOA.Role) :
    IOA.combinedRole r₁ r₂ ≠ .absent ↔ r₁ ≠ .absent ∨ r₂ ≠ .absent := by
  cases r₁ <;> cases r₂ <;> simp [IOA.combinedRole]

theorem combinedRole_local_iff (r₁ r₂ : IOA.Role) :
    (IOA.combinedRole r₁ r₂ = .output ∨ IOA.combinedRole r₁ r₂ = .internal) ↔
      (r₁ = .output ∨ r₁ = .internal) ∨ (r₂ = .output ∨ r₂ = .internal) := by
  cases r₁ <;> cases r₂ <;> simp [IOA.combinedRole]

theorem signature_eq_true_iff {State Action : Type}
    (A : IOA.Automaton State Action) (a : Action) :
    IOA.signature A a = true ↔ A.role a ≠ .absent := by
  cases h : A.role a <;> simp [IOA.signature, h]

theorem signature_eq_false_iff {State Action : Type}
    (A : IOA.Automaton State Action) (a : Action) :
    IOA.signature A a = false ↔ A.role a = .absent := by
  cases h : A.role a <;> simp [IOA.signature, h]

theorem role_ne_absent_of_task {State Action : Type} {n : Nat}
    (M : Automaton State Action n) {a : Action} {c : Fin n}
    (h : M.task a = some c) : M.base.role a ≠ .absent := by
  intro habs
  have hnone := task_none_of_absent M habs
  rw [h] at hnone
  cases hnone

/-! ### Compatible binary MMT product -/

/-- Two MMT automata are compatible iff their underlying I/O automata are compatible. -/
abbrev Compatible {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) : Prop :=
  IOA.Compatible A.base B.base

theorem task_right_none_of_left_some {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} (compat : Compatible A B)
    {a : Act} {c : Fin n} (hA : A.task a = some c) : B.task a = none := by
  have hlocA := role_local_of_task A hA
  have hc := compat a
  cases hB : B.task a with
  | none => rfl
  | some d =>
    have hlocB := role_local_of_task B hB
    cases hlocA with
    | inl hAo =>
      cases hlocB with
      | inl hBo => exact False.elim (hc.1 hAo hBo)
      | inr hBi =>
        have hAa := hc.2.2 hBi
        rw [hAo] at hAa
        cases hAa
    | inr hAi =>
      have hBa := hc.2.1 hAi
      cases hlocB with
      | inl hBo =>
        rw [hBo] at hBa
        cases hBa
      | inr hBi =>
        rw [hBi] at hBa
        cases hBa

theorem task_left_none_of_right_some {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} (compat : Compatible A B)
    {a : Act} {d : Fin m} (hB : B.task a = some d) : A.task a = none := by
  cases hA : A.task a with
  | none => rfl
  | some c =>
    have hnone := task_right_none_of_left_some compat hA
    rw [hB] at hnone
    cases hnone

theorem task_disjoint {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} (compat : Compatible A B)
    (a : Act) : ¬ (A.task a ≠ none ∧ B.task a ≠ none) := by
  intro h
  cases hA : A.task a with
  | none => exact h.1 hA
  | some c => exact h.2 (task_right_none_of_left_some compat hA)

/-- Task assignment for the binary product: left tasks map via `Fin.castAdd m`,
right tasks map via `Fin.natAdd n`. Compatibility guarantees disjoint ownership. -/
def productTask {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (a : Act) : Option (Fin (n + m)) :=
  match A.task a, B.task a with
  | some c, _ => some (Fin.castAdd m c)
  | none, some d => some (Fin.natAdd n d)
  | none, none => none

theorem productTask_eq_castAdd_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (a : Act) (c : Fin n) :
    productTask A B a = some (Fin.castAdd m c) ↔ A.task a = some c := by
  unfold productTask
  cases hA : A.task a with
  | some c' =>
    constructor
    · intro h
      exact congrArg some (castAdd_injective (Option.some.inj h))
    · intro h
      rw [Option.some.inj h]
  | none =>
    cases hB : B.task a with
    | some d =>
      constructor
      · intro h
        exact False.elim (castAdd_ne_natAdd c d (Option.some.inj h).symm)
      · intro h; cases h
    | none =>
      constructor
      · intro h; cases h
      · intro h; cases h

theorem productTask_eq_natAdd_iff {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} (compat : Compatible A B)
    (a : Act) (d : Fin m) :
    productTask A B a = some (Fin.natAdd n d) ↔ B.task a = some d := by
  unfold productTask
  cases hA : A.task a with
  | some c =>
    constructor
    · intro h
      exact False.elim (castAdd_ne_natAdd c d (Option.some.inj h))
    · intro hB
      have hnone := task_left_none_of_right_some compat hB
      rw [hA] at hnone
      cases hnone
  | none =>
    cases hB : B.task a with
    | some d' =>
      constructor
      · intro h
        exact congrArg some (natAdd_injective (Option.some.inj h))
      · intro h
        rw [Option.some.inj h]
    | none =>
      constructor
      · intro h; cases h
      · intro h; cases h

theorem productTask_none_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (a : Act) :
    productTask A B a = none ↔ A.task a = none ∧ B.task a = none := by
  unfold productTask
  cases hA : A.task a with
  | some c =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | none =>
    cases hB : B.task a with
    | some d =>
      constructor
      · intro h; cases h
      · intro h; cases h.2
    | none =>
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Compatible binary product of MMT automata, reusing `IOA.product` and indexing
tasks by `Fin (n + m)` with each component's exact lower and upper bounds. -/
def product {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B) :
    Automaton (S × T) Act (n + m) where
  base := IOA.product A.base B.base compat
  task := productTask A B
  task_local := by
    intro a
    change (∃ k, productTask A B a = some k) ↔
      (IOA.combinedRole (A.base.role a) (B.base.role a) = .output ∨
        IOA.combinedRole (A.base.role a) (B.base.role a) = .internal)
    rw [combinedRole_local_iff]
    rw [← A.task_local a, ← B.task_local a]
    unfold productTask
    cases hA : A.task a with
    | some cA =>
      constructor
      · intro _; exact Or.inl ⟨cA, rfl⟩
      · intro _; exact ⟨Fin.castAdd m cA, rfl⟩
    | none =>
      cases hB : B.task a with
      | some dB =>
        constructor
        · intro _; exact Or.inr ⟨dB, rfl⟩
        · intro _; exact ⟨Fin.natAdd n dB, rfl⟩
      | none =>
        constructor
        · intro h
          cases h with
          | intro k hk => cases hk
        · intro h
          cases h with
          | inl hL =>
            cases hL with
            | intro c hc => cases hc
          | inr hR =>
            cases hR with
            | intro d hd => cases hd
  lower := addCases A.lower B.lower
  upper := addCases A.upper B.upper
  lower_nonneg := by
    intro k
    induction k using Fin.addCases with
    | left c =>
      rw [addCases_castAdd]
      exact A.lower_nonneg c
    | right d =>
      rw [addCases_natAdd]
      exact B.lower_nonneg d
  upper_pos := by
    intro k u hu
    revert hu
    induction k using Fin.addCases with
    | left c =>
      intro hu
      rw [addCases_castAdd] at hu
      exact A.upper_pos c u hu
    | right d =>
      intro hu
      rw [addCases_natAdd] at hu
      exact B.upper_pos d u hu
  lower_le_upper := by
    intro k u hu
    revert hu
    induction k using Fin.addCases with
    | left c =>
      intro hu
      rw [addCases_castAdd] at hu
      rw [addCases_castAdd]
      exact A.lower_le_upper c u hu
    | right d =>
      intro hu
      rw [addCases_natAdd] at hu
      rw [addCases_natAdd]
      exact B.lower_le_upper d u hu

theorem product_base {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B) :
    (product A B compat).base = IOA.product A.base B.base compat := rfl

theorem product_lower_left {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (c : Fin n) :
    (product A B compat).lower (Fin.castAdd m c) = A.lower c :=
  addCases_castAdd A.lower B.lower c

theorem product_lower_right {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (d : Fin m) :
    (product A B compat).lower (Fin.natAdd n d) = B.lower d :=
  addCases_natAdd A.lower B.lower d

theorem product_upper_left {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (c : Fin n) :
    (product A B compat).upper (Fin.castAdd m c) = A.upper c :=
  addCases_castAdd A.upper B.upper c

theorem product_upper_right {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (d : Fin m) :
    (product A B compat).upper (Fin.natAdd n d) = B.upper d :=
  addCases_natAdd A.upper B.upper d

/-- Unique ownership of product tasks: any action mapped to a product task `k`
belongs exclusively to a left task of `A` or exclusively to a right task of `B`. -/
theorem product_task_unique_owner {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    {a : Act} {k : Fin (n + m)} (h : (product A B compat).task a = some k) :
    (∃ c : Fin n, k = Fin.castAdd m c ∧ A.task a = some c ∧ B.task a = none) ∨
    (∃ d : Fin m, k = Fin.natAdd n d ∧ B.task a = some d ∧ A.task a = none) := by
  revert h
  induction k using Fin.addCases with
  | left c =>
    intro h
    have hA : A.task a = some c := (productTask_eq_castAdd_iff A B a c).mp h
    exact Or.inl ⟨c, rfl, hA, task_right_none_of_left_some compat hA⟩
  | right d =>
    intro h
    have hB : B.task a = some d := (productTask_eq_natAdd_iff compat a d).mp h
    exact Or.inr ⟨d, rfl, hB, task_left_none_of_right_some compat hB⟩

/-! ### Component-local task enablement and terminal finite-task equivalence -/

/-- A left task is enabled in the product iff it is enabled in the left component.
Uses `B.base.input_enabled` and role compatibility when an output of `A` is an input of `B`. -/
theorem taskEnabled_left_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (s : S × T) (c : Fin n) :
    taskEnabled (product A B compat) s (Fin.castAdd m c) ↔ taskEnabled A s.1 c := by
  constructor
  · intro h
    obtain ⟨a, s', htask, hstep⟩ := h
    have hAtask : A.task a = some c := (productTask_eq_castAdd_iff A B a c).mp htask
    have hAne : A.base.role a ≠ .absent := role_ne_absent_of_task A hAtask
    have hAstep : A.base.step s.1 a s'.1 := by
      simpa [product, IOA.product, IOA.Participates, hAne] using hstep.2.1
    exact ⟨a, s'.1, hAtask, hAstep⟩
  · intro h
    obtain ⟨a, s₁', hAtask, hAstep⟩ := h
    have htask : (product A B compat).task a = some (Fin.castAdd m c) :=
      (productTask_eq_castAdd_iff A B a c).mpr hAtask
    have hlocA : A.base.role a = .output ∨ A.base.role a = .internal := role_local_of_task A hAtask
    have hAne : A.base.role a ≠ .absent := role_ne_absent_of_task A hAtask
    have hcomb : IOA.combinedRole (A.base.role a) (B.base.role a) ≠ .absent :=
      (combinedRole_ne_absent_iff _ _).mpr (Or.inl hAne)
    have hpartA : IOA.Participates A.base s.1 a s₁' := by
      simp [IOA.Participates, hAne, hAstep]
    have hc := compat a
    cases hBr : B.base.role a with
    | input =>
      obtain ⟨s₂', hBstep⟩ := B.base.input_enabled s.2 a hBr
      have hpartB : IOA.Participates B.base s.2 a s₂' := by
        simp [IOA.Participates, hBr, hBstep]
      exact ⟨a, (s₁', s₂'), htask, hcomb, hpartA, hpartB⟩
    | absent =>
      have hpartB : IOA.Participates B.base s.2 a s.2 := by
        simp [IOA.Participates, hBr]
      exact ⟨a, (s₁', s.2), htask, hcomb, hpartA, hpartB⟩
    | output =>
      cases hlocA with
      | inl hAo => exact False.elim (hc.1 hAo hBr)
      | inr hAi =>
        have hBa := hc.2.1 hAi
        rw [hBr] at hBa
        cases hBa
    | internal =>
      exact False.elim (hAne (hc.2.2 hBr))

/-- A right task is enabled in the product iff it is enabled in the right component.
Uses `A.base.input_enabled` and role compatibility when an output of `B` is an input of `A`. -/
theorem taskEnabled_right_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (s : S × T) (d : Fin m) :
    taskEnabled (product A B compat) s (Fin.natAdd n d) ↔ taskEnabled B s.2 d := by
  constructor
  · intro h
    obtain ⟨a, s', htask, hstep⟩ := h
    have hBtask : B.task a = some d := (productTask_eq_natAdd_iff compat a d).mp htask
    have hBne : B.base.role a ≠ .absent := role_ne_absent_of_task B hBtask
    have hBstep : B.base.step s.2 a s'.2 := by
      simpa [product, IOA.product, IOA.Participates, hBne] using hstep.2.2
    exact ⟨a, s'.2, hBtask, hBstep⟩
  · intro h
    obtain ⟨a, s₂', hBtask, hBstep⟩ := h
    have htask : (product A B compat).task a = some (Fin.natAdd n d) :=
      (productTask_eq_natAdd_iff compat a d).mpr hBtask
    have hlocB : B.base.role a = .output ∨ B.base.role a = .internal := role_local_of_task B hBtask
    have hBne : B.base.role a ≠ .absent := role_ne_absent_of_task B hBtask
    have hcomb : IOA.combinedRole (A.base.role a) (B.base.role a) ≠ .absent :=
      (combinedRole_ne_absent_iff _ _).mpr (Or.inr hBne)
    have hpartB : IOA.Participates B.base s.2 a s₂' := by
      simp [IOA.Participates, hBne, hBstep]
    have hc := compat a
    cases hAr : A.base.role a with
    | input =>
      obtain ⟨s₁', hAstep⟩ := A.base.input_enabled s.1 a hAr
      have hpartA : IOA.Participates A.base s.1 a s₁' := by
        simp [IOA.Participates, hAr, hAstep]
      exact ⟨a, (s₁', s₂'), htask, hcomb, hpartA, hpartB⟩
    | absent =>
      have hpartA : IOA.Participates A.base s.1 a s.1 := by
        simp [IOA.Participates, hAr]
      exact ⟨a, (s.1, s₂'), htask, hcomb, hpartA, hpartB⟩
    | output =>
      cases hlocB with
      | inl hBo => exact False.elim (hc.1 hAr hBo)
      | inr hBi =>
        have hAa := hc.2.2 hBi
        rw [hAr] at hAa
        cases hAa
    | internal =>
      exact False.elim (hBne (hc.2.1 hAr))

/-- Terminal finite-task equivalence: the product has an enabled finite-upper task
iff at least one component does. -/
theorem hasEnabledFiniteTask_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (s : S × T) :
    HasEnabledFiniteTask (product A B compat) s ↔
      HasEnabledFiniteTask A s.1 ∨ HasEnabledFiniteTask B s.2 := by
  constructor
  · intro h
    obtain ⟨k, u, hen, hu⟩ := h
    revert hen hu
    induction k using Fin.addCases with
    | left c =>
      intro hen hu
      rw [product_upper_left] at hu
      exact Or.inl ⟨c, u, (taskEnabled_left_iff A B compat s c).mp hen, hu⟩
    | right d =>
      intro hen hu
      rw [product_upper_right] at hu
      exact Or.inr ⟨d, u, (taskEnabled_right_iff A B compat s d).mp hen, hu⟩
  · intro h
    cases h with
    | inl hA =>
      obtain ⟨c, u, hen, hu⟩ := hA
      refine ⟨Fin.castAdd m c, u, (taskEnabled_left_iff A B compat s c).mpr hen, ?_⟩
      rw [product_upper_left]
      exact hu
    | inr hB =>
      obtain ⟨d, u, hen, hu⟩ := hB
      refine ⟨Fin.natAdd n d, u, (taskEnabled_right_iff A B compat s d).mpr hen, ?_⟩
      rw [product_upper_right]
      exact hu

theorem not_hasEnabledFiniteTask_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (s : S × T) :
    ¬ HasEnabledFiniteTask (product A B compat) s ↔
      ¬ HasEnabledFiniteTask A s.1 ∧ ¬ HasEnabledFiniteTask B s.2 := by
  rw [hasEnabledFiniteTask_iff]
  constructor
  · intro h
    exact ⟨fun hA => h (Or.inl hA), fun hB => h (Or.inr hB)⟩
  · intro h hor
    cases hor with
    | inl hA => exact h.1 hA
    | inr hB => exact h.2 hB

/-! ### Clock and configuration projections -/

theorem Config.ext {State : Type} {n : Nat} {c₁ c₂ : Config State n}
    (hs : c₁.state = c₂.state) (ht : c₁.time = c₂.time)
    (hstart : ∀ k, c₁.start k = c₂.start k) : c₁ = c₂ := by
  cases c₁ with
  | mk s₁ t₁ f₁ =>
    cases c₂ with
    | mk s₂ t₂ f₂ =>
      dsimp at hs ht hstart
      subst hs
      subst ht
      have hf : f₁ = f₂ := funext hstart
      subst hf
      rfl

/-- Project the left component's task start-time clocks from a product clock vector. -/
def startLeft {n m : Nat} (f : Fin (n + m) → Real) : Fin n → Real :=
  fun c => f (Fin.castAdd m c)

/-- Project the right component's task start-time clocks from a product clock vector. -/
def startRight {n m : Nat} (f : Fin (n + m) → Real) : Fin m → Real :=
  fun d => f (Fin.natAdd n d)

/-- Combine left and right task start-time clocks into a product clock vector. -/
def startPair {n m : Nat} (fA : Fin n → Real) (fB : Fin m → Real) : Fin (n + m) → Real :=
  addCases fA fB

theorem startLeft_pair {n m : Nat} (fA : Fin n → Real) (fB : Fin m → Real) :
    startLeft (startPair fA fB) = fA :=
  funext (fun c => addCases_castAdd fA fB c)

theorem startRight_pair {n m : Nat} (fA : Fin n → Real) (fB : Fin m → Real) :
    startRight (startPair fA fB) = fB :=
  funext (fun d => addCases_natAdd fA fB d)

theorem startPair_proj {n m : Nat} (f : Fin (n + m) → Real) :
    startPair (startLeft f) (startRight f) = f := by
  apply funext
  intro k
  induction k using Fin.addCases with
  | left c =>
    exact addCases_castAdd (startLeft f) (startRight f) c
  | right d =>
    exact addCases_natAdd (startLeft f) (startRight f) d

/-- Project a product timed configuration onto the left component. -/
def Config.projLeft {S T : Type} {n m : Nat} (cfg : Config (S × T) (n + m)) : Config S n where
  state := cfg.state.1
  time := cfg.time
  start := startLeft cfg.start

/-- Project a product timed configuration onto the right component. -/
def Config.projRight {S T : Type} {n m : Nat} (cfg : Config (S × T) (n + m)) : Config T m where
  state := cfg.state.2
  time := cfg.time
  start := startRight cfg.start

/-- Pair two component timed configurations into a product configuration,
taking the shared time from the left configuration. -/
def Config.pair {S T : Type} {n m : Nat} (cfgA : Config S n) (cfgB : Config T m) :
    Config (S × T) (n + m) where
  state := (cfgA.state, cfgB.state)
  time := cfgA.time
  start := startPair cfgA.start cfgB.start

theorem Config.projLeft_pair {S T : Type} {n m : Nat}
    (cfgA : Config S n) (cfgB : Config T m) :
    (Config.pair cfgA cfgB).projLeft = cfgA :=
  Config.ext rfl rfl (fun c => addCases_castAdd cfgA.start cfgB.start c)

theorem Config.projRight_pair {S T : Type} {n m : Nat}
    {cfgA : Config S n} {cfgB : Config T m} (ht : cfgA.time = cfgB.time) :
    (Config.pair cfgA cfgB).projRight = cfgB :=
  Config.ext rfl ht (fun d => addCases_natAdd cfgA.start cfgB.start d)

theorem Config.pair_proj {S T : Type} {n m : Nat} (cfg : Config (S × T) (n + m)) :
    Config.pair cfg.projLeft cfg.projRight = cfg := by
  apply Config.ext
  · rfl
  · rfl
  · intro k
    induction k using Fin.addCases with
    | left c =>
      exact addCases_castAdd (startLeft cfg.start) (startRight cfg.start) c
    | right d =>
      exact addCases_natAdd (startLeft cfg.start) (startRight cfg.start) d

theorem Config.proj_ext {S T : Type} {n m : Nat} {cfg₁ cfg₂ : Config (S × T) (n + m)}
    (hL : cfg₁.projLeft = cfg₂.projLeft) (hR : cfg₁.projRight = cfg₂.projRight) :
    cfg₁ = cfg₂ := by
  rw [← Config.pair_proj cfg₁, ← Config.pair_proj cfg₂, hL, hR]

theorem Config.projLeft_mkInitial {S T : Type} (s : S) (t : T) (n m : Nat) :
    (Config.mkInitial (s, t) (n + m)).projLeft = Config.mkInitial s n := rfl

theorem Config.projRight_mkInitial {S T : Type} (s : S) (t : T) (n m : Nat) :
    (Config.mkInitial (s, t) (n + m)).projRight = Config.mkInitial t m := rfl

theorem Config.pair_mkInitial {S T : Type} (s : S) (t : T) (n m : Nat) :
    Config.pair (Config.mkInitial s n) (Config.mkInitial t m) =
      Config.mkInitial (s, t) (n + m) := by
  refine Config.ext (by rfl) (by rfl) ?_
  intro k
  induction k using Fin.addCases with
  | left c =>
    exact addCases_castAdd (fun _ => (0 : Real)) (fun _ => (0 : Real)) c
  | right d =>
    exact addCases_natAdd (fun _ => (0 : Real)) (fun _ => (0 : Real)) d

/-! ### Initial configuration equivalence -/

theorem initial_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg : Config (S × T) (n + m)) :
    Initial (product A B compat) cfg ↔
      Initial A cfg.projLeft ∧ Initial B cfg.projRight := by
  constructor
  · intro h
    refine ⟨⟨h.1.1, h.2.1, fun c hen => ?_⟩, ⟨h.1.2, h.2.1, fun d hen => ?_⟩⟩
    · exact h.2.2 (Fin.castAdd m c) ((taskEnabled_left_iff A B compat cfg.state c).mpr hen)
    · exact h.2.2 (Fin.natAdd n d) ((taskEnabled_right_iff A B compat cfg.state d).mpr hen)
  · intro h
    obtain ⟨hA, hB⟩ := h
    refine ⟨⟨hA.1, hB.1⟩, hA.2.1, fun k hen => ?_⟩
    revert hen
    induction k using Fin.addCases with
    | left c =>
      intro hen
      exact hA.2.2 c ((taskEnabled_left_iff A B compat cfg.state c).mp hen)
    | right d =>
      intro hen
      exact hB.2.2 d ((taskEnabled_right_iff A B compat cfg.state d).mp hen)

theorem initial_pair {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    {cfgA : Config S n} {cfgB : Config T m}
    (hA : Initial A cfgA) (hB : Initial B cfgB) :
    Initial (product A B compat) (Config.pair cfgA cfgB) := by
  rw [initial_iff]
  have ht : cfgA.time = cfgB.time := Eq.trans hA.2.1 hB.2.1.symm
  rw [Config.projLeft_pair, Config.projRight_pair ht]
  exact ⟨hA, hB⟩

theorem initial_pair_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    {cfgA : Config S n} {cfgB : Config T m} (ht : cfgA.time = cfgB.time) :
    Initial (product A B compat) (Config.pair cfgA cfgB) ↔
      Initial A cfgA ∧ Initial B cfgB := by
  rw [initial_iff, Config.projLeft_pair, Config.projRight_pair ht]

/-! ### Idle steps and exact step projection/pasting -/

/-- An idle (time-passage) step of an MMT automaton during an absent action at time `t`:
the base state is preserved, time advances monotonically to `t`, every enabled task's
finite upper bound is respected at `t`, and every enabled task preserves its episode
start time. Disabled tasks' start times are left unconstrained, matching `MMT.Step`. -/
structure IdleStep {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (t : Real) (cfg' : Config State n) : Prop where
  state_eq : cfg'.state = cfg.state
  time_ge : cfg.time ≤ t
  time_eq : cfg'.time = t
  upper_bound : ∀ c u, taskEnabled M cfg.state c → M.upper c = some u →
    t ≤ cfg.start c + u
  start_preserve : ∀ c, taskEnabled M cfg.state c → cfg'.start c = cfg.start c

theorem IdleStep.time_le {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {t : Real}
    (h : IdleStep M cfg t cfg') : cfg.time ≤ cfg'.time := by
  rw [h.time_eq]
  exact h.time_ge

theorem IdleStep.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {t : Real}
    (h : IdleStep M cfg t cfg')
    (hinv : ∀ c, taskEnabled M cfg.state c → cfg.start c ≤ cfg.time) :
    ∀ c, taskEnabled M cfg'.state c → cfg'.start c ≤ cfg'.time := by
  intro c hen'
  have hen : taskEnabled M cfg.state c := by
    rw [← h.state_eq]
    exact hen'
  rw [h.start_preserve c hen, h.time_eq]
  exact le_trans (hinv c hen) h.time_ge

/-- Consecutive idle steps compose into a single idle step. -/
theorem IdleStep.trans {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg₀ cfg₁ cfg₂ : Config State n} {t₁ t₂ : Real}
    (h₁ : IdleStep M cfg₀ t₁ cfg₁) (h₂ : IdleStep M cfg₁ t₂ cfg₂) :
    IdleStep M cfg₀ t₂ cfg₂ where
  state_eq := Eq.trans h₂.state_eq h₁.state_eq
  time_ge := le_trans h₁.time_le h₂.time_ge
  time_eq := h₂.time_eq
  upper_bound := by
    intro c u hen₀ hu
    have hen₁ : taskEnabled M cfg₁.state c := by
      rw [h₁.state_eq]
      exact hen₀
    have hub := h₂.upper_bound c u hen₁ hu
    rw [h₁.start_preserve c hen₀] at hub
    exact hub
  start_preserve := by
    intro c hen₀
    have hen₁ : taskEnabled M cfg₁.state c := by
      rw [h₁.state_eq]
      exact hen₀
    exact Eq.trans (h₂.start_preserve c hen₁) (h₁.start_preserve c hen₀)

/-- Retiming across a single absent step: an idle step followed by a real MMT step
collapses directly into a single real MMT step. -/
theorem IdleStep.trans_step {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg₀ cfg₁ cfg₂ : Config State n}
    {t₁ : Real} {e : TimedAction Action}
    (h₁ : IdleStep M cfg₀ t₁ cfg₁) (h₂ : Step M cfg₁ e cfg₂) :
    Step M cfg₀ e cfg₂ where
  base_step := by
    rw [← h₁.state_eq]
    exact h₂.base_step
  time_ge := le_trans h₁.time_le h₂.time_ge
  time_eq := h₂.time_eq
  lower_bound := by
    intro c htask
    have hen₁ : taskEnabled M cfg₁.state c := taskEnabled_of_step M h₂.base_step htask
    have hen₀ : taskEnabled M cfg₀.state c := by
      rw [← h₁.state_eq]
      exact hen₁
    have hlb := h₂.lower_bound c htask
    rw [h₁.start_preserve c hen₀] at hlb
    exact hlb
  upper_bound := by
    intro c u hen₀ hu
    have hen₁ : taskEnabled M cfg₁.state c := by
      rw [h₁.state_eq]
      exact hen₀
    have hub := h₂.upper_bound c u hen₁ hu
    rw [h₁.start_preserve c hen₀] at hub
    exact hub
  start_reset := by
    intro c hen₂ hdisj
    have hdisj₁ : ¬ taskEnabled M cfg₁.state c ∨ M.task e.action = some c := by
      rw [h₁.state_eq]
      exact hdisj
    exact h₂.start_reset c hen₂ hdisj₁
  start_preserve := by
    intro c hen₀ hen₂ hne
    have hen₁ : taskEnabled M cfg₁.state c := by
      rw [h₁.state_eq]
      exact hen₀
    exact Eq.trans (h₂.start_preserve c hen₁ hen₂ hne) (h₁.start_preserve c hen₀)

/-- Component-level participation in a shared timed event `e`: if `e.action` is absent
from `M`'s signature, `M` performs an `IdleStep` to `e.time`; otherwise `M` performs
an actual `MMT.Step`. -/
def ParticipatesTimed {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (e : TimedAction Action) (cfg' : Config State n) : Prop :=
  if M.base.role e.action = .absent then
    IdleStep M cfg e.time cfg'
  else
    Step M cfg e cfg'

theorem ParticipatesTimed.idle_of_absent {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg') (ha : M.base.role e.action = .absent) :
    IdleStep M cfg e.time cfg' := by
  unfold ParticipatesTimed at h
  rw [ite_eq_left ha] at h
  exact h

theorem ParticipatesTimed.step_of_ne_absent {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg') (ha : M.base.role e.action ≠ .absent) :
    Step M cfg e cfg' := by
  unfold ParticipatesTimed at h
  rw [ite_eq_right ha] at h
  exact h

theorem ParticipatesTimed.of_idle {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (ha : M.base.role e.action = .absent) (h : IdleStep M cfg e.time cfg') :
    ParticipatesTimed M cfg e cfg' := by
  unfold ParticipatesTimed
  rw [ite_eq_left ha]
  exact h

theorem ParticipatesTimed.of_step {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : Step M cfg e cfg') : ParticipatesTimed M cfg e cfg' := by
  unfold ParticipatesTimed
  have hne : M.base.role e.action ≠ .absent := M.base.step_labeled h.base_step
  rw [ite_eq_right hne]
  exact h

theorem ParticipatesTimed.untimed {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg') :
    IOA.Participates M.base cfg.state e.action cfg'.state := by
  unfold IOA.Participates
  by_cases ha : M.base.role e.action = .absent
  · rw [ite_eq_left ha]
    exact (h.idle_of_absent ha).state_eq
  · rw [ite_eq_right ha]
    exact (h.step_of_ne_absent ha).base_step

theorem ParticipatesTimed.time_ge {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg') : cfg.time ≤ e.time := by
  by_cases ha : M.base.role e.action = .absent
  · exact (h.idle_of_absent ha).time_ge
  · exact (h.step_of_ne_absent ha).time_ge

theorem ParticipatesTimed.time_eq {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg') : cfg'.time = e.time := by
  by_cases ha : M.base.role e.action = .absent
  · exact (h.idle_of_absent ha).time_eq
  · exact (h.step_of_ne_absent ha).time_eq

theorem ParticipatesTimed.time_le {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg') : cfg.time ≤ cfg'.time := by
  rw [h.time_eq]
  exact h.time_ge

theorem ParticipatesTimed.upper_bound {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg')
    (c : Fin n) (u : Real) (hen : taskEnabled M cfg.state c) (hu : M.upper c = some u) :
    e.time ≤ cfg.start c + u := by
  by_cases ha : M.base.role e.action = .absent
  · exact (h.idle_of_absent ha).upper_bound c u hen hu
  · exact (h.step_of_ne_absent ha).upper_bound c u hen hu

theorem ParticipatesTimed.start_reset {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg')
    (c : Fin n) (hen' : taskEnabled M cfg'.state c)
    (hdisj : ¬ taskEnabled M cfg.state c ∨ M.task e.action = some c) :
    cfg'.start c = e.time := by
  by_cases ha : M.base.role e.action = .absent
  · have hidle := h.idle_of_absent ha
    cases hdisj with
    | inl hnot =>
      rw [hidle.state_eq] at hen'
      exact False.elim (hnot hen')
    | inr htask =>
      have hnone := task_none_of_absent M ha
      rw [htask] at hnone
      cases hnone
  · exact (h.step_of_ne_absent ha).start_reset c hen' hdisj

theorem ParticipatesTimed.start_preserve {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg')
    (c : Fin n) (hen : taskEnabled M cfg.state c) (hen' : taskEnabled M cfg'.state c)
    (hne : M.task e.action ≠ some c) :
    cfg'.start c = cfg.start c := by
  by_cases ha : M.base.role e.action = .absent
  · exact (h.idle_of_absent ha).start_preserve c hen
  · exact (h.step_of_ne_absent ha).start_preserve c hen hen' hne

theorem ParticipatesTimed.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg')
    (hinv : ∀ c, taskEnabled M cfg.state c → cfg.start c ≤ cfg.time) :
    ∀ c, taskEnabled M cfg'.state c → cfg'.start c ≤ cfg'.time := by
  by_cases ha : M.base.role e.action = .absent
  · exact (h.idle_of_absent ha).start_le_time hinv
  · exact (h.step_of_ne_absent ha).start_le_time hinv

/-- Exact single-step projection and pasting for the binary MMT product:
a product `Step` holds iff the action belongs to at least one component's signature
and each component satisfies `Step` when the action is in its signature or `IdleStep`
when the action is absent. -/
theorem step_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (e : TimedAction Act) :
    Step (product A B compat) cfg e cfg' ↔
      IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent ∧
      ParticipatesTimed A cfg.projLeft e cfg'.projLeft ∧
      ParticipatesTimed B cfg.projRight e cfg'.projRight := by
  constructor
  · intro h
    have hcomb : IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent :=
      h.base_step.1
    refine ⟨hcomb, ?_, ?_⟩
    · by_cases ha : A.base.role e.action = .absent
      · apply ParticipatesTimed.of_idle ha
        have hst : cfg'.state.1 = cfg.state.1 := by
          simpa [product, IOA.product, IOA.Participates, ha] using h.base_step.2.1
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_⟩
        · intro c u hen hu
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have huP : (product A B compat).upper (Fin.castAdd m c) = some u := by
            rw [product_upper_left]; exact hu
          exact h.upper_bound (Fin.castAdd m c) u henP huP
        · intro c hen
          have hen' : taskEnabled A cfg'.state.1 c := by rw [hst]; exact hen
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have henP' := (taskEnabled_left_iff A B compat cfg'.state c).mpr hen'
          have hne : (product A B compat).task e.action ≠ some (Fin.castAdd m c) := by
            intro htask
            have hAtask := (productTask_eq_castAdd_iff A B e.action c).mp htask
            have hnone := task_none_of_absent A ha
            rw [hAtask] at hnone
            cases hnone
          exact h.start_preserve (Fin.castAdd m c) henP henP' hne
      · unfold ParticipatesTimed
        rw [ite_eq_right ha]
        have hst : A.base.step cfg.state.1 e.action cfg'.state.1 := by
          simpa [product, IOA.product, IOA.Participates, ha] using h.base_step.2.1
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_, ?_, ?_⟩
        · intro c hAtask
          have htask := (productTask_eq_castAdd_iff A B e.action c).mpr hAtask
          have hlb := h.lower_bound (Fin.castAdd m c) htask
          rw [product_lower_left] at hlb
          exact hlb
        · intro c u hen hu
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have huP : (product A B compat).upper (Fin.castAdd m c) = some u := by
            rw [product_upper_left]; exact hu
          exact h.upper_bound (Fin.castAdd m c) u henP huP
        · intro c hen' hdisj
          have henP' := (taskEnabled_left_iff A B compat cfg'.state c).mpr hen'
          have hdisjP : ¬ taskEnabled (product A B compat) cfg.state (Fin.castAdd m c) ∨
              (product A B compat).task e.action = some (Fin.castAdd m c) := by
            cases hdisj with
            | inl hnot =>
              exact Or.inl (fun henP => hnot ((taskEnabled_left_iff A B compat cfg.state c).mp henP))
            | inr hAtask =>
              exact Or.inr ((productTask_eq_castAdd_iff A B e.action c).mpr hAtask)
          exact h.start_reset (Fin.castAdd m c) henP' hdisjP
        · intro c hen hen' hne
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have henP' := (taskEnabled_left_iff A B compat cfg'.state c).mpr hen'
          have hneP : (product A B compat).task e.action ≠ some (Fin.castAdd m c) :=
            fun htask => hne ((productTask_eq_castAdd_iff A B e.action c).mp htask)
          exact h.start_preserve (Fin.castAdd m c) henP henP' hneP
    · by_cases hb : B.base.role e.action = .absent
      · apply ParticipatesTimed.of_idle hb
        have hst : cfg'.state.2 = cfg.state.2 := by
          simpa [product, IOA.product, IOA.Participates, hb] using h.base_step.2.2
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_⟩
        · intro d u hen hu
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have huP : (product A B compat).upper (Fin.natAdd n d) = some u := by
            rw [product_upper_right]; exact hu
          exact h.upper_bound (Fin.natAdd n d) u henP huP
        · intro d hen
          have hen' : taskEnabled B cfg'.state.2 d := by rw [hst]; exact hen
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have henP' := (taskEnabled_right_iff A B compat cfg'.state d).mpr hen'
          have hne : (product A B compat).task e.action ≠ some (Fin.natAdd n d) := by
            intro htask
            have hBtask := (productTask_eq_natAdd_iff compat e.action d).mp htask
            have hnone := task_none_of_absent B hb
            rw [hBtask] at hnone
            cases hnone
          exact h.start_preserve (Fin.natAdd n d) henP henP' hne
      · unfold ParticipatesTimed
        rw [ite_eq_right hb]
        have hst : B.base.step cfg.state.2 e.action cfg'.state.2 := by
          simpa [product, IOA.product, IOA.Participates, hb] using h.base_step.2.2
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_, ?_, ?_⟩
        · intro d hBtask
          have htask := (productTask_eq_natAdd_iff compat e.action d).mpr hBtask
          have hlb := h.lower_bound (Fin.natAdd n d) htask
          rw [product_lower_right] at hlb
          exact hlb
        · intro d u hen hu
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have huP : (product A B compat).upper (Fin.natAdd n d) = some u := by
            rw [product_upper_right]; exact hu
          exact h.upper_bound (Fin.natAdd n d) u henP huP
        · intro d hen' hdisj
          have henP' := (taskEnabled_right_iff A B compat cfg'.state d).mpr hen'
          have hdisjP : ¬ taskEnabled (product A B compat) cfg.state (Fin.natAdd n d) ∨
              (product A B compat).task e.action = some (Fin.natAdd n d) := by
            cases hdisj with
            | inl hnot =>
              exact Or.inl (fun henP => hnot ((taskEnabled_right_iff A B compat cfg.state d).mp henP))
            | inr hBtask =>
              exact Or.inr ((productTask_eq_natAdd_iff compat e.action d).mpr hBtask)
          exact h.start_reset (Fin.natAdd n d) henP' hdisjP
        · intro d hen hen' hne
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have henP' := (taskEnabled_right_iff A B compat cfg'.state d).mpr hen'
          have hneP : (product A B compat).task e.action ≠ some (Fin.natAdd n d) :=
            fun htask => hne ((productTask_eq_natAdd_iff compat e.action d).mp htask)
          exact h.start_preserve (Fin.natAdd n d) henP henP' hneP
  · intro h
    obtain ⟨hcomb, hA, hB⟩ := h
    refine ⟨⟨hcomb, hA.untimed, hB.untimed⟩, hA.time_ge, hA.time_eq, ?_, ?_, ?_, ?_⟩
    · intro k htask
      revert htask
      induction k using Fin.addCases with
      | left c =>
        intro htask
        have hAtask := (productTask_eq_castAdd_iff A B e.action c).mp htask
        have hAne := role_ne_absent_of_task A hAtask
        rw [product_lower_left]
        exact (hA.step_of_ne_absent hAne).lower_bound c hAtask
      | right d =>
        intro htask
        have hBtask := (productTask_eq_natAdd_iff compat e.action d).mp htask
        have hBne := role_ne_absent_of_task B hBtask
        rw [product_lower_right]
        exact (hB.step_of_ne_absent hBne).lower_bound d hBtask
    · intro k u hen hu
      revert hen hu
      induction k using Fin.addCases with
      | left c =>
        intro hen hu
        have henA := (taskEnabled_left_iff A B compat cfg.state c).mp hen
        rw [product_upper_left] at hu
        exact hA.upper_bound c u henA hu
      | right d =>
        intro hen hu
        have henB := (taskEnabled_right_iff A B compat cfg.state d).mp hen
        rw [product_upper_right] at hu
        exact hB.upper_bound d u henB hu
    · intro k hen' hdisj
      revert hen' hdisj
      induction k using Fin.addCases with
      | left c =>
        intro hen' hdisj
        have henA' := (taskEnabled_left_iff A B compat cfg'.state c).mp hen'
        have hdisjA : ¬ taskEnabled A cfg.state.1 c ∨ A.task e.action = some c := by
          cases hdisj with
          | inl hnot =>
            exact Or.inl (fun henA => hnot ((taskEnabled_left_iff A B compat cfg.state c).mpr henA))
          | inr htask =>
            exact Or.inr ((productTask_eq_castAdd_iff A B e.action c).mp htask)
        exact hA.start_reset c henA' hdisjA
      | right d =>
        intro hen' hdisj
        have henB' := (taskEnabled_right_iff A B compat cfg'.state d).mp hen'
        have hdisjB : ¬ taskEnabled B cfg.state.2 d ∨ B.task e.action = some d := by
          cases hdisj with
          | inl hnot =>
            exact Or.inl (fun henB => hnot ((taskEnabled_right_iff A B compat cfg.state d).mpr henB))
          | inr htask =>
            exact Or.inr ((productTask_eq_natAdd_iff compat e.action d).mp htask)
        exact hB.start_reset d henB' hdisjB
    · intro k hen hen' hne
      revert hen hen' hne
      induction k using Fin.addCases with
      | left c =>
        intro hen hen' hne
        have henA := (taskEnabled_left_iff A B compat cfg.state c).mp hen
        have henA' := (taskEnabled_left_iff A B compat cfg'.state c).mp hen'
        have hneA : A.task e.action ≠ some c :=
          fun hAtask => hne ((productTask_eq_castAdd_iff A B e.action c).mpr hAtask)
        exact hA.start_preserve c henA henA' hneA
      | right d =>
        intro hen hen' hne
        have henB := (taskEnabled_right_iff A B compat cfg.state d).mp hen
        have henB' := (taskEnabled_right_iff A B compat cfg'.state d).mp hen'
        have hneB : B.task e.action ≠ some d :=
          fun hBtask => hne ((productTask_eq_natAdd_iff compat e.action d).mpr hBtask)
        exact hB.start_preserve d henB henB' hneB

theorem step_iff_signature {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (e : TimedAction Act) :
    Step (product A B compat) cfg e cfg' ↔
      (A.base.role e.action ≠ .absent ∨ B.base.role e.action ≠ .absent) ∧
      ParticipatesTimed A cfg.projLeft e cfg'.projLeft ∧
      ParticipatesTimed B cfg.projRight e cfg'.projRight := by
  rw [step_iff, combinedRole_ne_absent_iff]

theorem Step.projLeft {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {e : TimedAction Act}
    (h : Step (product A B compat) cfg e cfg') :
    ParticipatesTimed A cfg.projLeft e cfg'.projLeft :=
  ((step_iff A B compat cfg cfg' e).mp h).2.1

theorem Step.projRight {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {e : TimedAction Act}
    (h : Step (product A B compat) cfg e cfg') :
    ParticipatesTimed B cfg.projRight e cfg'.projRight :=
  ((step_iff A B compat cfg cfg' e).mp h).2.2

theorem Step.pair {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} (compat : Compatible A B)
    {cfgA cfgA' : Config S n} {cfgB cfgB' : Config T m} {e : TimedAction Act}
    (ht : cfgA.time = cfgB.time)
    (hcomb : IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent)
    (hA : ParticipatesTimed A cfgA e cfgA')
    (hB : ParticipatesTimed B cfgB e cfgB') :
    Step (product A B compat) (Config.pair cfgA cfgB) e (Config.pair cfgA' cfgB') := by
  have ht' : cfgA'.time = cfgB'.time := Eq.trans hA.time_eq hB.time_eq.symm
  rw [step_iff]
  refine ⟨hcomb, ?_, ?_⟩
  · rw [Config.projLeft_pair, Config.projLeft_pair]
    exact hA
  · rw [Config.projRight_pair ht, Config.projRight_pair ht']
    exact hB

/-! ### Finite shared-time aligned executions and correspondence -/

/-- A finite execution of an MMT component aligned to a shared timed schedule:
actions in the component's signature take `Step`, while absent actions take `IdleStep`. -/
inductive AlignedExecution {State Action : Type} {n : Nat}
    (M : Automaton State Action n) :
    Config State n → List (TimedAction Action) → Config State n → Prop where
  | nil (cfg : Config State n) : AlignedExecution M cfg [] cfg
  | cons {cfg cfg₁ cfg₂ : Config State n} {e : TimedAction Action}
      {es : List (TimedAction Action)} :
      ParticipatesTimed M cfg e cfg₁ →
      AlignedExecution M cfg₁ es cfg₂ →
      AlignedExecution M cfg (e :: es) cfg₂

theorem AlignedExecution.single {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {e : TimedAction Action}
    (h : ParticipatesTimed M cfg e cfg') : AlignedExecution M cfg [e] cfg' :=
  AlignedExecution.cons h (AlignedExecution.nil cfg')

theorem AlignedExecution.append {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg₁ cfg₂ cfg₃ : Config State n}
    {es₁ es₂ : List (TimedAction Action)} :
    AlignedExecution M cfg₁ es₁ cfg₂ →
    AlignedExecution M cfg₂ es₂ cfg₃ →
    AlignedExecution M cfg₁ (es₁ ++ es₂) cfg₃
  | .nil _, h₂ => h₂
  | .cons hpart hrest, h₂ => AlignedExecution.cons hpart (AlignedExecution.append hrest h₂)

theorem AlignedExecution.time_mono {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} :
    AlignedExecution M cfg es cfg' → cfg.time ≤ cfg'.time
  | .nil cfg => le_refl cfg.time
  | .cons hpart hrest => le_trans hpart.time_le (AlignedExecution.time_mono hrest)

theorem AlignedExecution.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} :
    AlignedExecution M cfg es cfg' →
    (∀ c, taskEnabled M cfg.state c → cfg.start c ≤ cfg.time) →
    ∀ c, taskEnabled M cfg'.state c → cfg'.start c ≤ cfg'.time
  | .nil _, hinv => hinv
  | .cons hpart hrest, hinv => AlignedExecution.start_le_time hrest (hpart.start_le_time hinv)

theorem AlignedExecution.of_timedExecution {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} :
    TimedExecution M cfg es cfg' → AlignedExecution M cfg es cfg'
  | .nil cfg => AlignedExecution.nil cfg
  | .cons hstep hrest =>
    AlignedExecution.cons (ParticipatesTimed.of_step hstep)
      (AlignedExecution.of_timedExecution hrest)

/-- A finite aligned prefix beginning from an initial configuration. -/
def AlignedFiniteRun {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (es : List (TimedAction Action)) (cfg' : Config State n) : Prop :=
  Initial M cfg ∧ AlignedExecution M cfg es cfg'

/-- A finite aligned prefix is admissible iff no finite-upper task is enabled at its end. -/
def AlignedFiniteAdmissible {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (es : List (TimedAction Action)) (cfg' : Config State n) : Prop :=
  AlignedFiniteRun M cfg es cfg' ∧ ¬ HasEnabledFiniteTask M cfg'.state

theorem AlignedFiniteRun.time_nonneg {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} (h : AlignedFiniteRun M cfg es cfg') :
    0 ≤ cfg'.time := by
  have hle := h.2.time_mono
  rw [h.1.2.1] at hle
  exact hle

theorem AlignedFiniteRun.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)} (h : AlignedFiniteRun M cfg es cfg') :
    ∀ c, taskEnabled M cfg'.state c → cfg'.start c ≤ cfg'.time :=
  h.2.start_le_time (initial_start_le_time h.1)

theorem AlignedExecution.pair {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} (compat : Compatible A B)
    {cfgA cfgA' : Config S n} {cfgB cfgB' : Config T m}
    {es : List (TimedAction Act)}
    (ht : cfgA.time = cfgB.time)
    (hsig : ∀ e ∈ es, IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent) :
    AlignedExecution A cfgA es cfgA' →
    AlignedExecution B cfgB es cfgB' →
    TimedExecution (product A B compat) (Config.pair cfgA cfgB) es (Config.pair cfgA' cfgB')
  | .nil _, .nil _ => TimedExecution.nil (Config.pair cfgA cfgB)
  | .cons (cfg₁ := cfgA₁) (e := e) (es := es') hpartA hrestA,
    .cons (cfg₁ := cfgB₁) hpartB hrestB => by
    have ht₁ : cfgA₁.time = cfgB₁.time := Eq.trans hpartA.time_eq hpartB.time_eq.symm
    have hcomb : IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent :=
      hsig e (List.mem_cons.mpr (Or.inl rfl))
    have hstep := Step.pair compat ht hcomb hpartA hpartB
    have htail := AlignedExecution.pair compat ht₁
      (fun x hx => hsig x (List.mem_cons.mpr (Or.inr hx))) hrestA hrestB
    exact TimedExecution.cons hstep htail

/-- Exact finite execution correspondence for the binary MMT product on a shared
timed action schedule. -/
theorem timedExecution_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (es : List (TimedAction Act)) :
    TimedExecution (product A B compat) cfg es cfg' ↔
      (∀ e ∈ es, IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent) ∧
      AlignedExecution A cfg.projLeft es cfg'.projLeft ∧
      AlignedExecution B cfg.projRight es cfg'.projRight := by
  constructor
  · intro h
    induction h with
    | nil cfg =>
      exact ⟨(fun _ hx => False.elim (List.not_mem_nil hx)), AlignedExecution.nil _, AlignedExecution.nil _⟩
    | @cons cfg cfg₁ cfg₂ e es hstep hrest ih =>
      have hparts := (step_iff A B compat cfg cfg₁ e).mp hstep
      refine ⟨?_, AlignedExecution.cons hparts.2.1 ih.2.1, AlignedExecution.cons hparts.2.2 ih.2.2⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl heq => rw [heq]; exact hparts.1
      | inr hmem => exact ih.1 x hmem
  · intro h
    obtain ⟨hsig, hA, hB⟩ := h
    have hp := AlignedExecution.pair compat (rfl : cfg.projLeft.time = cfg.projRight.time) hsig hA hB
    rw [Config.pair_proj, Config.pair_proj] at hp
    exact hp

theorem TimedExecution.projLeft {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {es : List (TimedAction Act)}
    (h : TimedExecution (product A B compat) cfg es cfg') :
    AlignedExecution A cfg.projLeft es cfg'.projLeft :=
  ((timedExecution_iff A B compat cfg cfg' es).mp h).2.1

theorem TimedExecution.projRight {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {es : List (TimedAction Act)}
    (h : TimedExecution (product A B compat) cfg es cfg') :
    AlignedExecution B cfg.projRight es cfg'.projRight :=
  ((timedExecution_iff A B compat cfg cfg' es).mp h).2.2

/-- Exact finite run correspondence (combining initial and execution equivalence). -/
theorem finiteRun_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (es : List (TimedAction Act)) :
    FiniteRun (product A B compat) cfg es cfg' ↔
      (∀ e ∈ es, IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent) ∧
      AlignedFiniteRun A cfg.projLeft es cfg'.projLeft ∧
      AlignedFiniteRun B cfg.projRight es cfg'.projRight := by
  unfold FiniteRun AlignedFiniteRun
  rw [initial_iff, timedExecution_iff]
  constructor
  · intro h
    exact ⟨h.2.1, ⟨h.1.1, h.2.2.1⟩, ⟨h.1.2, h.2.2.2⟩⟩
  · intro h
    exact ⟨⟨h.2.1.1, h.2.2.1⟩, h.1, h.2.1.2, h.2.2.2⟩

/-- Exact finite admissibility correspondence (combining initial, execution, and
terminal finite-task equivalence). -/
theorem finiteAdmissible_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (es : List (TimedAction Act)) :
    FiniteAdmissible (product A B compat) cfg es cfg' ↔
      (∀ e ∈ es, IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent) ∧
      AlignedFiniteAdmissible A cfg.projLeft es cfg'.projLeft ∧
      AlignedFiniteAdmissible B cfg.projRight es cfg'.projRight := by
  unfold FiniteAdmissible AlignedFiniteAdmissible
  rw [finiteRun_iff, not_hasEnabledFiniteTask_iff]
  constructor
  · intro h
    exact ⟨h.1.1, ⟨h.1.2.1, h.2.1⟩, ⟨h.1.2.2, h.2.2⟩⟩
  · intro h
    exact ⟨⟨h.1, h.2.1.1, h.2.2.1⟩, h.2.1.2, h.2.2.2⟩

/-- Timed trace projection onto the left component. -/
theorem timedTrace_project_left {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (es : List (TimedAction Act)) :
    (timedTrace (product A B compat) es).filter (fun e => IOA.external A.base e.action) =
      timedTrace A (es.filter (fun e => IOA.signature A.base e.action)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hc := compat e.action
    cases ha : A.base.role e.action <;> cases hb : B.base.role e.action <;>
      simp_all [timedTrace, product, IOA.product, IOA.external, IOA.signature, IOA.combinedRole]

/-- Timed trace projection onto the right component. -/
theorem timedTrace_project_right {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (es : List (TimedAction Act)) :
    (timedTrace (product A B compat) es).filter (fun e => IOA.external B.base e.action) =
      timedTrace B (es.filter (fun e => IOA.signature B.base e.action)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hc := compat e.action
    cases ha : A.base.role e.action <;> cases hb : B.base.role e.action <;>
      simp_all [timedTrace, product, IOA.product, IOA.external, IOA.signature, IOA.combinedRole]

/-! ### Retiming across absent steps for finite executions -/

/-- Zero or more idle steps from `cfg` to `cfg'`: either `cfg' = cfg`, or a single
composed `IdleStep` advances time from `cfg` to `cfg'`. -/
def IdleTail {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (cfg cfg' : Config State n) : Prop :=
  cfg' = cfg ∨ IdleStep M cfg cfg'.time cfg'

theorem IdleTail.refl {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg : Config State n} :
    IdleTail M cfg cfg :=
  Or.inl rfl

theorem IdleTail.of_idle {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n} {t : Real}
    (h : IdleStep M cfg t cfg') : IdleTail M cfg cfg' := by
  refine Or.inr ?_
  rw [h.time_eq]
  exact h

theorem IdleTail.state_eq {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    (h : IdleTail M cfg cfg') : cfg'.state = cfg.state := by
  cases h with
  | inl heq => rw [heq]
  | inr hidle => exact hidle.state_eq

theorem IdleTail.time_le {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    (h : IdleTail M cfg cfg') : cfg.time ≤ cfg'.time := by
  cases h with
  | inl heq => rw [heq]
  | inr hidle => exact hidle.time_le

theorem IdleTail.start_preserve {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    (h : IdleTail M cfg cfg') (c : Fin n) (hen : taskEnabled M cfg.state c) :
    cfg'.start c = cfg.start c := by
  cases h with
  | inl heq => rw [heq]
  | inr hidle => exact hidle.start_preserve c hen

theorem IdleTail.trans_idle {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg₀ cfg₁ cfg₂ : Config State n} {t : Real}
    (h₁ : IdleTail M cfg₀ cfg₁) (h₂ : IdleStep M cfg₁ t cfg₂) :
    IdleTail M cfg₀ cfg₂ := by
  cases h₁ with
  | inl heq =>
    rw [heq] at h₂
    exact IdleTail.of_idle h₂
  | inr hidle =>
    exact IdleTail.of_idle (hidle.trans h₂)

theorem IdleTail.trans_step {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg₀ cfg₁ cfg₂ : Config State n} {e : TimedAction Action}
    (h₁ : IdleTail M cfg₀ cfg₁) (h₂ : Step M cfg₁ e cfg₂) :
    Step M cfg₀ e cfg₂ := by
  cases h₁ with
  | inl heq =>
    rw [heq] at h₂
    exact h₂
  | inr hidle =>
    exact hidle.trans_step h₂

/-- Retiming a finite aligned execution across all absent steps into an ordinary
local `TimedExecution` on `es.filter (signature M)` followed by an `IdleTail`. -/
theorem AlignedExecution.project_local_from_idle {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg₀ cfg₁ cfg₂ : Config State n}
    {es : List (TimedAction Action)}
    (hidle : IdleTail M cfg₀ cfg₁) :
    AlignedExecution M cfg₁ es cfg₂ →
    ∃ cfgMid,
      TimedExecution M cfg₀ (es.filter (fun e => IOA.signature M.base e.action)) cfgMid ∧
      IdleTail M cfgMid cfg₂
  | .nil _ => ⟨cfg₀, TimedExecution.nil cfg₀, hidle⟩
  | .cons (cfg₁ := cfg') (e := e) (es := es') hpart hrest => by
    by_cases ha : M.base.role e.action = .absent
    · have hsig : IOA.signature M.base e.action = false :=
        (signature_eq_false_iff M.base e.action).mpr ha
      have hidle' : IdleTail M cfg₀ cfg' := hidle.trans_idle (hpart.idle_of_absent ha)
      simpa [List.filter_cons, hsig] using
        AlignedExecution.project_local_from_idle hidle' hrest
    · have hsig : IOA.signature M.base e.action = true :=
        (signature_eq_true_iff M.base e.action).mpr ha
      have hstep : Step M cfg₀ e cfg' := hidle.trans_step (hpart.step_of_ne_absent ha)
      obtain ⟨cfgMid, hexec, htail⟩ :=
        AlignedExecution.project_local_from_idle IdleTail.refl hrest
      refine ⟨cfgMid, ?_, htail⟩
      simpa [List.filter_cons, hsig] using TimedExecution.cons hstep hexec

theorem AlignedExecution.project_local {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (h : AlignedExecution M cfg es cfg') :
    ∃ cfgMid,
      TimedExecution M cfg (es.filter (fun e => IOA.signature M.base e.action)) cfgMid ∧
      IdleTail M cfgMid cfg' :=
  AlignedExecution.project_local_from_idle IdleTail.refl h

theorem AlignedExecution.untimed {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (h : AlignedExecution M cfg es cfg') :
    IOA.Execution M.base cfg.state
      (untime (es.filter (fun e => IOA.signature M.base e.action))) cfg'.state := by
  obtain ⟨cfgMid, hexec, htail⟩ := h.project_local
  rw [htail.state_eq]
  exact hexec.untimed

theorem AlignedFiniteRun.project_local {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (h : AlignedFiniteRun M cfg es cfg') :
    ∃ cfgMid,
      FiniteRun M cfg (es.filter (fun e => IOA.signature M.base e.action)) cfgMid ∧
      IdleTail M cfgMid cfg' := by
  obtain ⟨cfgMid, hexec, htail⟩ := h.2.project_local
  exact ⟨cfgMid, ⟨h.1, hexec⟩, htail⟩

theorem AlignedFiniteAdmissible.project_local {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {cfg cfg' : Config State n}
    {es : List (TimedAction Action)}
    (h : AlignedFiniteAdmissible M cfg es cfg') :
    ∃ cfgMid,
      FiniteAdmissible M cfg (es.filter (fun e => IOA.signature M.base e.action)) cfgMid ∧
      IdleTail M cfgMid cfg' := by
  obtain ⟨cfgMid, hrun, htail⟩ := h.1.project_local
  refine ⟨cfgMid, ⟨hrun, ?_⟩, htail⟩
  rw [← htail.state_eq]
  exact h.2

theorem TimedExecution.project_local_left {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {es : List (TimedAction Act)}
    (h : TimedExecution (product A B compat) cfg es cfg') :
    ∃ cfgMid,
      TimedExecution A cfg.projLeft (es.filter (fun e => IOA.signature A.base e.action)) cfgMid ∧
      IdleTail A cfgMid cfg'.projLeft :=
  h.projLeft.project_local

theorem TimedExecution.project_local_right {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {es : List (TimedAction Act)}
    (h : TimedExecution (product A B compat) cfg es cfg') :
    ∃ cfgMid,
      TimedExecution B cfg.projRight (es.filter (fun e => IOA.signature B.base e.action)) cfgMid ∧
      IdleTail B cfgMid cfg'.projRight :=
  h.projRight.project_local

theorem FiniteAdmissible.project_local_left {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {es : List (TimedAction Act)}
    (h : FiniteAdmissible (product A B compat) cfg es cfg') :
    ∃ cfgMid,
      FiniteAdmissible A cfg.projLeft (es.filter (fun e => IOA.signature A.base e.action)) cfgMid ∧
      IdleTail A cfgMid cfg'.projLeft :=
  (((finiteAdmissible_iff A B compat cfg cfg' es).mp h).2.1).project_local

theorem FiniteAdmissible.project_local_right {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m} {compat : Compatible A B}
    {cfg cfg' : Config (S × T) (n + m)} {es : List (TimedAction Act)}
    (h : FiniteAdmissible (product A B compat) cfg es cfg') :
    ∃ cfgMid,
      FiniteAdmissible B cfg.projRight (es.filter (fun e => IOA.signature B.base e.action)) cfgMid ∧
      IdleTail B cfgMid cfg'.projRight :=
  (((finiteAdmissible_iff A B compat cfg cfg' es).mp h).2.2).project_local

/-! ### `Nat`-indexed infinite aligned runs and exact time-divergence equivalence -/

/-- A `Nat`-indexed infinite run of an MMT component aligned to a shared timed
action schedule: actions in `M`'s signature execute `Step`, while absent actions
execute `IdleStep` (never pretending an absent action is a local event of `M`). -/
structure AlignedInfiniteRun {State Action : Type} {n : Nat}
    (M : Automaton State Action n) where
  cfg : Nat → Config State n
  event : Nat → TimedAction Action
  initial_ok : Initial M (cfg 0)
  step_ok : ∀ k, ParticipatesTimed M (cfg k) (event k) (cfg (k + 1))

theorem InfiniteRun.ext {State Action : Type} {n : Nat} {M : Automaton State Action n}
    {r₁ r₂ : InfiniteRun M}
    (hcfg : ∀ k, r₁.cfg k = r₂.cfg k) (hevent : ∀ k, r₁.event k = r₂.event k) :
    r₁ = r₂ := by
  cases r₁ with
  | mk c₁ e₁ _ _ =>
    cases r₂ with
    | mk c₂ e₂ _ _ =>
      dsimp at hcfg hevent
      have hc : c₁ = c₂ := funext hcfg
      have he : e₁ = e₂ := funext hevent
      subst hc
      subst he
      rfl

theorem AlignedInfiniteRun.ext {State Action : Type} {n : Nat} {M : Automaton State Action n}
    {r₁ r₂ : AlignedInfiniteRun M}
    (hcfg : ∀ k, r₁.cfg k = r₂.cfg k) (hevent : ∀ k, r₁.event k = r₂.event k) :
    r₁ = r₂ := by
  cases r₁ with
  | mk c₁ e₁ _ _ =>
    cases r₂ with
    | mk c₂ e₂ _ _ =>
      dsimp at hcfg hevent
      have hc : c₁ = c₂ := funext hcfg
      have he : e₁ = e₂ := funext hevent
      subst hc
      subst he
      rfl

/-- Time-divergence admissibility for an aligned infinite run. -/
def AlignedInfiniteRun.Admissible {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) : Prop :=
  ∀ bound : Real, ∃ k : Nat, bound < (r.cfg k).time

def AlignedInfiniteRun.of_infiniteRun {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) : AlignedInfiniteRun M where
  cfg := r.cfg
  event := r.event
  initial_ok := r.initial_ok
  step_ok k := ParticipatesTimed.of_step (r.step_ok k)

theorem AlignedInfiniteRun.of_infiniteRun_admissible_iff {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M) :
    (AlignedInfiniteRun.of_infiniteRun r).Admissible ↔ r.Admissible := Iff.rfl

def AlignedInfiniteRun.prefixFrom {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) :
    Nat → Nat → List (TimedAction Action)
  | _, 0 => []
  | k, len + 1 => r.event k :: r.prefixFrom (k + 1) len

def AlignedInfiniteRun.prefixEvents {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) (m : Nat) :
    List (TimedAction Action) :=
  r.prefixFrom 0 m

theorem AlignedInfiniteRun.prefixFrom_exec {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) :
    ∀ (len k : Nat),
      AlignedExecution M (r.cfg k) (r.prefixFrom k len) (r.cfg (k + len))
  | 0, k => AlignedExecution.nil (r.cfg k)
  | len + 1, k => by
    have h1 : ParticipatesTimed M (r.cfg k) (r.event k) (r.cfg (k + 1)) := r.step_ok k
    have h2 : AlignedExecution M (r.cfg (k + 1)) (r.prefixFrom (k + 1) len) (r.cfg (k + 1 + len)) :=
      r.prefixFrom_exec len (k + 1)
    rw [Nat.succ_add k len] at h2
    exact AlignedExecution.cons h1 h2

theorem AlignedInfiniteRun.prefix_alignedFiniteRun {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) (m : Nat) :
    AlignedFiniteRun M (r.cfg 0) (r.prefixEvents m) (r.cfg m) := by
  refine ⟨r.initial_ok, ?_⟩
  have hex := r.prefixFrom_exec m 0
  rw [Nat.zero_add m] at hex
  exact hex

theorem AlignedInfiniteRun.time_mono {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M)
    {i j : Nat} (h : i ≤ j) : (r.cfg i).time ≤ (r.cfg j).time := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih =>
    exact le_trans ih (r.step_ok m).time_le

theorem AlignedInfiniteRun.time_nonneg {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) (k : Nat) :
    0 ≤ (r.cfg k).time :=
  AlignedFiniteRun.time_nonneg (r.prefix_alignedFiniteRun k)

theorem AlignedInfiniteRun.start_le_time {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) (k : Nat) :
    ∀ c, taskEnabled M (r.cfg k).state c → (r.cfg k).start c ≤ (r.cfg k).time :=
  AlignedFiniteRun.start_le_time (r.prefix_alignedFiniteRun k)

theorem AlignedInfiniteRun.admissible_iff_not_bounded {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) :
    r.Admissible ↔ ¬ ∃ bound : Real, ∀ k : Nat, (r.cfg k).time ≤ bound := by
  constructor
  · intro hadm hbdd
    obtain ⟨bound, hB⟩ := hbdd
    obtain ⟨k, hk⟩ := hadm bound
    exact lt_irrefl _ (lt_of_lt_of_le hk (hB k))
  · intro hunbdd bound
    apply Classical.byContradiction
    intro hno
    apply hunbdd
    refine ⟨bound, fun k => ?_⟩
    exact not_lt.mp (fun hlt => hno ⟨k, hlt⟩)

theorem AlignedInfiniteRun.admissible_iff_events_divergent {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) :
    r.Admissible ↔ ∀ bound : Real, ∃ k : Nat, bound < (r.event k).time := by
  constructor
  · intro hadm bound
    obtain ⟨k, hk⟩ := hadm bound
    exact ⟨k, lt_of_lt_of_le hk (r.step_ok k).time_ge⟩
  · intro hev bound
    obtain ⟨k, hk⟩ := hev bound
    refine ⟨k + 1, ?_⟩
    rw [(r.step_ok k).time_eq]
    exact hk

theorem AlignedInfiniteRun.admissible_iff_eventually_gt {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) :
    r.Admissible ↔ ∀ bound : Real, ∃ k : Nat, ∀ j, k ≤ j → bound < (r.cfg j).time := by
  constructor
  · intro hadm bound
    obtain ⟨k, hk⟩ := hadm bound
    exact ⟨k, fun j hkj => lt_of_lt_of_le hk (r.time_mono hkj)⟩
  · intro hev bound
    obtain ⟨k, hk⟩ := hev bound
    exact ⟨k, hk k (Nat.le_refl k)⟩

/-- Project an infinite product run onto the left component as an aligned infinite run. -/
def projLeftInfiniteRun {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) : AlignedInfiniteRun A where
  cfg k := (r.cfg k).projLeft
  event k := r.event k
  initial_ok := ((initial_iff A B compat (r.cfg 0)).mp r.initial_ok).1
  step_ok k := ((step_iff A B compat (r.cfg k) (r.cfg (k + 1)) (r.event k)).mp (r.step_ok k)).2.1

/-- Project an infinite product run onto the right component as an aligned infinite run. -/
def projRightInfiniteRun {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) : AlignedInfiniteRun B where
  cfg k := (r.cfg k).projRight
  event k := r.event k
  initial_ok := ((initial_iff A B compat (r.cfg 0)).mp r.initial_ok).2
  step_ok k := ((step_iff A B compat (r.cfg k) (r.cfg (k + 1)) (r.event k)).mp (r.step_ok k)).2.2

/-- Two aligned infinite runs sharing the same event stream automatically have identical
configuration timestamps at every index. -/
theorem aligned_sync_time_eq {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m}
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k) :
    ∀ k, (rA.cfg k).time = (rB.cfg k).time
  | 0 => Eq.trans rA.initial_ok.2.1 rB.initial_ok.2.1.symm
  | k + 1 => by
    rw [(rA.step_ok k).time_eq, (rB.step_ok k).time_eq, hsync k]

/-- Paste two synchronized aligned infinite runs on a combined-signature schedule into
an `InfiniteRun` of `product A B compat`. -/
def pairInfiniteRun {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k)
    (hsig : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
      (B.base.role (rA.event k).action) ≠ .absent) :
    InfiniteRun (product A B compat) where
  cfg k := Config.pair (rA.cfg k) (rB.cfg k)
  event k := rA.event k
  initial_ok := initial_pair A B compat rA.initial_ok rB.initial_ok
  step_ok k := by
    have hBstep : ParticipatesTimed B (rB.cfg k) (rA.event k) (rB.cfg (k + 1)) := by
      rw [hsync k]
      exact rB.step_ok k
    exact Step.pair compat (aligned_sync_time_eq rA rB hsync k) (hsig k) (rA.step_ok k) hBstep

theorem projLeft_pairInfiniteRun {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k)
    (hsig : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
      (B.base.role (rA.event k).action) ≠ .absent) :
    projLeftInfiniteRun A B compat (pairInfiniteRun A B compat rA rB hsync hsig) = rA :=
  AlignedInfiniteRun.ext (fun k => Config.projLeft_pair (rA.cfg k) (rB.cfg k)) (fun _ => rfl)

theorem projRight_pairInfiniteRun {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k)
    (hsig : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
      (B.base.role (rA.event k).action) ≠ .absent) :
    projRightInfiniteRun A B compat (pairInfiniteRun A B compat rA rB hsync hsig) = rB :=
  AlignedInfiniteRun.ext
    (fun k => Config.projRight_pair (aligned_sync_time_eq rA rB hsync k))
    (fun k => hsync k)

theorem pairInfiniteRun_proj {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) :
    pairInfiniteRun A B compat
      (projLeftInfiniteRun A B compat r)
      (projRightInfiniteRun A B compat r)
      (fun _ => rfl)
      (fun k => (r.step_ok k).base_step.1) = r :=
  InfiniteRun.ext (fun k => Config.pair_proj (r.cfg k)) (fun _ => rfl)

/-- Exact time-divergence equivalence between a product infinite run and its left
aligned projection. -/
theorem admissible_iff_projLeft {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) :
    r.Admissible ↔ (projLeftInfiniteRun A B compat r).Admissible := Iff.rfl

/-- Exact time-divergence equivalence between a product infinite run and its right
aligned projection. -/
theorem admissible_iff_projRight {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) :
    r.Admissible ↔ (projRightInfiniteRun A B compat r).Admissible := Iff.rfl

/-- Exact time-divergence equivalence between a product infinite run and both of
its aligned projections. -/
theorem admissible_iff_proj {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) :
    r.Admissible ↔
      (projLeftInfiniteRun A B compat r).Admissible ∧
      (projRightInfiniteRun A B compat r).Admissible :=
  ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

/-- Synchronized aligned infinite runs have equivalent time-divergence admissibility. -/
theorem aligned_sync_admissible_iff {S T Act : Type} {n m : Nat}
    {A : Automaton S Act n} {B : Automaton T Act m}
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k) :
    rA.Admissible ↔ rB.Admissible := by
  unfold AlignedInfiniteRun.Admissible
  constructor
  · intro h bound
    obtain ⟨k, hk⟩ := h bound
    rw [aligned_sync_time_eq rA rB hsync k] at hk
    exact ⟨k, hk⟩
  · intro h bound
    obtain ⟨k, hk⟩ := h bound
    rw [← aligned_sync_time_eq rA rB hsync k] at hk
    exact ⟨k, hk⟩

theorem pairInfiniteRun_admissible_iff_left {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k)
    (hsig : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
      (B.base.role (rA.event k).action) ≠ .absent) :
    (pairInfiniteRun A B compat rA rB hsync hsig).Admissible ↔ rA.Admissible := Iff.rfl

theorem pairInfiniteRun_admissible_iff_right {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k)
    (hsig : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
      (B.base.role (rA.event k).action) ≠ .absent) :
    (pairInfiniteRun A B compat rA rB hsync hsig).Admissible ↔ rB.Admissible :=
  aligned_sync_admissible_iff rA rB hsync

theorem pairInfiniteRun_admissible_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (rA : AlignedInfiniteRun A) (rB : AlignedInfiniteRun B)
    (hsync : ∀ k, rA.event k = rB.event k)
    (hsig : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
      (B.base.role (rA.event k).action) ≠ .absent) :
    (pairInfiniteRun A B compat rA rB hsync hsig).Admissible ↔
      rA.Admissible ∧ rB.Admissible :=
  ⟨fun h => ⟨h, (aligned_sync_admissible_iff rA rB hsync).mp h⟩, fun h => h.1⟩

/-- Shared-time schedule correspondence for infinite runs. -/
theorem infiniteRun_schedule_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (ev : Nat → TimedAction Act) :
    (∃ r : InfiniteRun (product A B compat), r.event = ev) ↔
      (∀ k, IOA.combinedRole (A.base.role (ev k).action) (B.base.role (ev k).action) ≠ .absent) ∧
      (∃ rA : AlignedInfiniteRun A, rA.event = ev) ∧
      (∃ rB : AlignedInfiniteRun B, rB.event = ev) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h
    refine ⟨?_, ⟨projLeftInfiniteRun A B compat r, hr⟩, ⟨projRightInfiniteRun A B compat r, hr⟩⟩
    intro k
    rw [← hr]
    exact (r.step_ok k).base_step.1
  · intro h
    obtain ⟨hsig, ⟨rA, hrA⟩, ⟨rB, hrB⟩⟩ := h
    have hsync : ∀ k, rA.event k = rB.event k := fun k => by rw [hrA, hrB]
    have hsig' : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
        (B.base.role (rA.event k).action) ≠ .absent := fun k => by rw [hrA]; exact hsig k
    exact ⟨pairInfiniteRun A B compat rA rB hsync hsig', hrA⟩

/-- Shared-time schedule correspondence for time-divergent (admissible) infinite runs. -/
theorem admissible_infiniteRun_schedule_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (ev : Nat → TimedAction Act) :
    (∃ r : InfiniteRun (product A B compat), r.event = ev ∧ r.Admissible) ↔
      (∀ k, IOA.combinedRole (A.base.role (ev k).action) (B.base.role (ev k).action) ≠ .absent) ∧
      (∃ rA : AlignedInfiniteRun A, rA.event = ev ∧ rA.Admissible) ∧
      (∃ rB : AlignedInfiniteRun B, rB.event = ev ∧ rB.Admissible) := by
  constructor
  · intro h
    obtain ⟨r, hr, hadm⟩ := h
    refine ⟨?_,
      ⟨projLeftInfiniteRun A B compat r, hr, (admissible_iff_projLeft A B compat r).mp hadm⟩,
      ⟨projRightInfiniteRun A B compat r, hr, (admissible_iff_projRight A B compat r).mp hadm⟩⟩
    intro k
    rw [← hr]
    exact (r.step_ok k).base_step.1
  · intro h
    obtain ⟨hsig, ⟨rA, hrA, hadmA⟩, ⟨rB, hrB, _⟩⟩ := h
    have hsync : ∀ k, rA.event k = rB.event k := fun k => by rw [hrA, hrB]
    have hsig' : ∀ k, IOA.combinedRole (A.base.role (rA.event k).action)
        (B.base.role (rA.event k).action) ≠ .absent := fun k => by rw [hrA]; exact hsig k
    exact ⟨pairInfiniteRun A B compat rA rB hsync hsig', hrA, hadmA⟩

/-! ### Retiming across absent steps and ordinary local projection for infinite runs -/

private theorem exists_least_le {P : Nat → Prop} :
    ∀ n, (∃ k ≤ n, P k) → ∃ m, P m ∧ ∀ j < m, ¬ P j
  | 0, ⟨k, hk, hPk⟩ => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨0, hPk, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | n + 1, ⟨k, hk, hPk⟩ => by
    cases Classical.em (∃ j ≤ n, P j) with
    | inl h => exact exists_least_le n h
    | inr h =>
      have hkn : ¬ k ≤ n := fun hle => h ⟨k, hle, hPk⟩
      have hkeq : k = n + 1 := by omega
      subst hkeq
      refine ⟨n + 1, hPk, fun j hj hPj => h ⟨j, by omega, hPj⟩⟩

private theorem exists_least_of_exists {P : Nat → Prop} (h : ∃ k, P k) :
    ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  obtain ⟨k, hPk⟩ := h
  exact exists_least_le k ⟨k, Nat.le_refl k, hPk⟩

/-- A contiguous block `[i, k)` of absent actions in an aligned infinite run collapses
into an `IdleTail` from `r.cfg i` to `r.cfg k`. -/
theorem AlignedInfiniteRun.idleTail_of_absent_range {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M)
    {i k : Nat} (hik : i ≤ k)
    (habs : ∀ j, i ≤ j → j < k → M.base.role (r.event j).action = .absent) :
    IdleTail M (r.cfg i) (r.cfg k) := by
  induction hik with
  | refl => exact IdleTail.refl
  | @step m him ih =>
    have hprev : IdleTail M (r.cfg i) (r.cfg m) :=
      ih (fun j hij hjm => habs j hij (Nat.lt_succ_of_lt hjm))
    have hm_abs : M.base.role (r.event m).action = .absent :=
      habs m him (Nat.lt_succ_self m)
    have hidle : IdleStep M (r.cfg m) (r.event m).time (r.cfg (m + 1)) :=
      (r.step_ok m).idle_of_absent hm_abs
    exact hprev.trans_idle hidle

/-- Ordinary local projection when an aligned infinite run has infinitely many local
actions: retiming across every absent interval yields an ordinary `InfiniteRun M`
whose event stream enumerates all local events in order and whose admissibility is
equivalent to `r.Admissible`. -/
theorem AlignedInfiniteRun.project_infinite_of_infinitely_many_local
    {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M)
    (hinf : ∀ k₀, ∃ k, k₀ ≤ k ∧ M.base.role (r.event k).action ≠ .absent) :
    ∃ (rLoc : InfiniteRun M) (idx : Nat → Nat),
      rLoc.cfg 0 = r.cfg 0 ∧
      (∀ m, idx m < idx (m + 1)) ∧
      (∀ m, M.base.role (r.event (idx m)).action ≠ .absent) ∧
      (∀ k, M.base.role (r.event k).action ≠ .absent → ∃ m, idx m = k) ∧
      (∀ m, rLoc.event m = r.event (idx m)) ∧
      (rLoc.Admissible ↔ r.Admissible) := by
  let nextLocal : Nat → Nat := fun k₀ =>
    Classical.choose
      (exists_least_of_exists
        (P := fun k => k₀ ≤ k ∧ M.base.role (r.event k).action ≠ .absent)
        (hinf k₀))
  have hnext_spec : ∀ k₀,
      (k₀ ≤ nextLocal k₀ ∧ M.base.role (r.event (nextLocal k₀)).action ≠ .absent) ∧
      ∀ j < nextLocal k₀, ¬ (k₀ ≤ j ∧ M.base.role (r.event j).action ≠ .absent) :=
    fun k₀ => Classical.choose_spec
      (exists_least_of_exists
        (P := fun k => k₀ ≤ k ∧ M.base.role (r.event k).action ≠ .absent)
        (hinf k₀))
  let idx : Nat → Nat := fun m =>
    Nat.rec (nextLocal 0) (fun _ prev => nextLocal (prev + 1)) m
  have hidx_local : ∀ m, M.base.role (r.event (idx m)).action ≠ .absent := by
    intro m
    cases m with
    | zero => exact (hnext_spec 0).1.2
    | succ m' => exact (hnext_spec (idx m' + 1)).1.2
  have hidx_absent_init : ∀ j, 0 ≤ j → j < idx 0 → M.base.role (r.event j).action = .absent := by
    intro j hj0 hj
    apply Classical.byContradiction
    intro hne
    exact (hnext_spec 0).2 j hj ⟨hj0, hne⟩
  have hidx_absent_between : ∀ m j,
      idx m + 1 ≤ j → j < idx (m + 1) → M.base.role (r.event j).action = .absent := by
    intro m j hlo hhi
    apply Classical.byContradiction
    intro hne
    exact (hnext_spec (idx m + 1)).2 j hhi ⟨hlo, hne⟩
  have hidx_mono : ∀ m, idx m < idx (m + 1) := by
    intro m
    have hle : idx m + 1 ≤ idx (m + 1) := (hnext_spec (idx m + 1)).1.1
    omega
  have hidx_ge : ∀ m, m ≤ idx m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m' ih =>
      have hlt := hidx_mono m'
      omega
  have hidx_surj : ∀ k, M.base.role (r.event k).action ≠ .absent → ∃ m, idx m = k := by
    intro k hne
    obtain ⟨m, hkm, hmin⟩ :=
      exists_least_le (P := fun m => k ≤ idx m) k ⟨k, Nat.le_refl k, hidx_ge k⟩
    cases m with
    | zero =>
      cases Classical.em (k < idx 0) with
      | inl hlt => exact False.elim (hne (hidx_absent_init k (Nat.zero_le k) hlt))
      | inr hnot => exact ⟨0, by omega⟩
    | succ m' =>
      have hnot_prev : ¬ k ≤ idx m' := hmin m' (Nat.lt_succ_self m')
      cases Classical.em (k < idx (m' + 1)) with
      | inl hlt =>
        exact False.elim (hne (hidx_absent_between m' k (by omega) hlt))
      | inr hnot => exact ⟨m' + 1, by omega⟩
  let rLoc : InfiniteRun M := {
    cfg := fun m => match m with
      | 0 => r.cfg 0
      | m' + 1 => r.cfg (idx m' + 1)
    event := fun m => r.event (idx m)
    initial_ok := r.initial_ok
    step_ok := fun m => by
      cases m with
      | zero =>
        have htail : IdleTail M (r.cfg 0) (r.cfg (idx 0)) :=
          r.idleTail_of_absent_range (Nat.zero_le (idx 0)) hidx_absent_init
        have hstep : Step M (r.cfg (idx 0)) (r.event (idx 0)) (r.cfg (idx 0 + 1)) :=
          (r.step_ok (idx 0)).step_of_ne_absent (hidx_local 0)
        exact htail.trans_step hstep
      | succ m' =>
        have hle : idx m' + 1 ≤ idx (m' + 1) := (hnext_spec (idx m' + 1)).1.1
        have htail : IdleTail M (r.cfg (idx m' + 1)) (r.cfg (idx (m' + 1))) :=
          r.idleTail_of_absent_range hle (hidx_absent_between m')
        have hstep : Step M (r.cfg (idx (m' + 1))) (r.event (idx (m' + 1)))
            (r.cfg (idx (m' + 1) + 1)) :=
          (r.step_ok (idx (m' + 1))).step_of_ne_absent (hidx_local (m' + 1))
        exact htail.trans_step hstep
  }
  refine ⟨rLoc, idx, rfl, hidx_mono, hidx_local, hidx_surj, fun _ => rfl, ?_⟩
  constructor
  · intro hadm bound
    obtain ⟨m, hm⟩ := hadm bound
    cases m with
    | zero => exact ⟨0, hm⟩
    | succ m' => exact ⟨idx m' + 1, hm⟩
  · intro hadm bound
    obtain ⟨k, hk⟩ := hadm bound
    refine ⟨k + 1, ?_⟩
    have hle : k ≤ idx k + 1 := Nat.le_succ_of_le (hidx_ge k)
    exact lt_of_lt_of_le hk (r.time_mono hle)

/-- Ordinary local projection when an aligned infinite run has only finitely many local
actions (all events from `k₀` onward are absent from `M`): retiming the prefix yields
an ordinary finite run up to `k₀` with an `IdleTail` to `r.cfg k₀`, and time divergence
of `r` implies that this finite local run is `FiniteAdmissible`.

Limitation: in this finite-tail regime, `FiniteAdmissible` is necessary for `r.Admissible`
and guarantees (via `finiteAdmissible_iff_unbounded_idling`) that `M` permits unbounded
idling, but does not by itself force the partner's infinite absent schedule to diverge. -/
theorem AlignedInfiniteRun.project_finite_tail {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M)
    {k₀ : Nat} (habs : ∀ k, k₀ ≤ k → M.base.role (r.event k).action = .absent) :
    ∃ cfgMid,
      FiniteRun M (r.cfg 0)
        ((r.prefixEvents k₀).filter (fun e => IOA.signature M.base e.action)) cfgMid ∧
      IdleTail M cfgMid (r.cfg k₀) ∧
      (r.Admissible →
        FiniteAdmissible M (r.cfg 0)
          ((r.prefixEvents k₀).filter (fun e => IOA.signature M.base e.action)) cfgMid) := by
  obtain ⟨cfgMid, hrun, htail⟩ := (r.prefix_alignedFiniteRun k₀).project_local
  refine ⟨cfgMid, hrun, htail, ?_⟩
  intro hadm
  refine ⟨hrun, ?_⟩
  intro hfin
  obtain ⟨c, u, henMid, hu⟩ := hfin
  have hen₀ : taskEnabled M (r.cfg k₀).state c := by
    rw [htail.state_eq]
    exact henMid
  obtain ⟨m, hm⟩ := hadm ((r.cfg k₀).start c + u)
  let j : Nat := k₀ + m
  have hkj : k₀ ≤ j := Nat.le_add_right k₀ m
  have hmj : m ≤ j + 1 := Nat.le_succ_of_le (Nat.le_add_left m k₀)
  have htail_j : IdleTail M (r.cfg k₀) (r.cfg j) :=
    r.idleTail_of_absent_range hkj (fun i hi _ => habs i hi)
  have hen_j : taskEnabled M (r.cfg j).state c := by
    rw [htail_j.state_eq]
    exact hen₀
  have hstart_j : (r.cfg j).start c = (r.cfg k₀).start c :=
    htail_j.start_preserve c hen₀
  have hidle_j : IdleStep M (r.cfg j) (r.event j).time (r.cfg (j + 1)) :=
    (r.step_ok j).idle_of_absent (habs j hkj)
  have hub : (r.event j).time ≤ (r.cfg j).start c + u :=
    hidle_j.upper_bound c u hen_j hu
  rw [hstart_j] at hub
  have htime : (r.cfg k₀).start c + u < (r.event j).time := by
    rw [← hidle_j.time_eq]
    exact lt_of_lt_of_le hm (r.time_mono hmj)
  exact lt_irrefl _ (lt_of_lt_of_le htime hub)

/-- Ordinary local projection dichotomy for any aligned infinite run:
either `M` executes infinitely many local actions and projects to an ordinary
`InfiniteRun M` with equivalent time-divergence admissibility, or `M` executes only
finitely many local actions and projects to an ordinary finite run that is
`FiniteAdmissible` whenever `r.Admissible` holds. -/
theorem AlignedInfiniteRun.project_dichotomy {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : AlignedInfiniteRun M) :
    (∃ (rLoc : InfiniteRun M) (idx : Nat → Nat),
      rLoc.cfg 0 = r.cfg 0 ∧
      (∀ m, idx m < idx (m + 1)) ∧
      (∀ m, M.base.role (r.event (idx m)).action ≠ .absent) ∧
      (∀ k, M.base.role (r.event k).action ≠ .absent → ∃ m, idx m = k) ∧
      (∀ m, rLoc.event m = r.event (idx m)) ∧
      (rLoc.Admissible ↔ r.Admissible)) ∨
    (∃ (k₀ : Nat) (cfgMid : Config State n),
      (∀ k, k₀ ≤ k → M.base.role (r.event k).action = .absent) ∧
      FiniteRun M (r.cfg 0)
        ((r.prefixEvents k₀).filter (fun e => IOA.signature M.base e.action)) cfgMid ∧
      IdleTail M cfgMid (r.cfg k₀) ∧
      (r.Admissible →
        FiniteAdmissible M (r.cfg 0)
          ((r.prefixEvents k₀).filter (fun e => IOA.signature M.base e.action)) cfgMid)) := by
  cases Classical.em (∀ k₀, ∃ k, k₀ ≤ k ∧ M.base.role (r.event k).action ≠ .absent) with
  | inl hinf =>
    exact Or.inl (r.project_infinite_of_infinitely_many_local hinf)
  | inr hnot =>
    refine Or.inr ?_
    have hfin : ∃ k₀, ∀ k, k₀ ≤ k → M.base.role (r.event k).action = .absent := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro k₀
      apply Classical.byContradiction
      intro hnone
      apply hno
      refine ⟨k₀, fun k hk => ?_⟩
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨k, hk, hne⟩
    obtain ⟨k₀, habs⟩ := hfin
    obtain ⟨cfgMid, hrun, htail, hadm⟩ := r.project_finite_tail habs
    exact ⟨k₀, cfgMid, habs, hrun, htail, hadm⟩

/-- Product-level ordinary local projection dichotomy for the left component. -/
theorem InfiniteRun.project_local_left {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) :
    (∃ (rLoc : InfiniteRun A) (idx : Nat → Nat),
      rLoc.cfg 0 = (r.cfg 0).projLeft ∧
      (∀ i, idx i < idx (i + 1)) ∧
      (∀ i, A.base.role (r.event (idx i)).action ≠ .absent) ∧
      (∀ k, A.base.role (r.event k).action ≠ .absent → ∃ i, idx i = k) ∧
      (∀ i, rLoc.event i = r.event (idx i)) ∧
      (rLoc.Admissible ↔ r.Admissible)) ∨
    (∃ (k₀ : Nat) (cfgMid : Config S n),
      (∀ k, k₀ ≤ k → A.base.role (r.event k).action = .absent) ∧
      FiniteRun A (r.cfg 0).projLeft
        (((projLeftInfiniteRun A B compat r).prefixEvents k₀).filter
          (fun e => IOA.signature A.base e.action)) cfgMid ∧
      IdleTail A cfgMid (r.cfg k₀).projLeft ∧
      (r.Admissible →
        FiniteAdmissible A (r.cfg 0).projLeft
          (((projLeftInfiniteRun A B compat r).prefixEvents k₀).filter
            (fun e => IOA.signature A.base e.action)) cfgMid)) :=
  (projLeftInfiniteRun A B compat r).project_dichotomy

/-- Product-level ordinary local projection dichotomy for the right component. -/
theorem InfiniteRun.project_local_right {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (r : InfiniteRun (product A B compat)) :
    (∃ (rLoc : InfiniteRun B) (idx : Nat → Nat),
      rLoc.cfg 0 = (r.cfg 0).projRight ∧
      (∀ i, idx i < idx (i + 1)) ∧
      (∀ i, B.base.role (r.event (idx i)).action ≠ .absent) ∧
      (∀ k, B.base.role (r.event k).action ≠ .absent → ∃ i, idx i = k) ∧
      (∀ i, rLoc.event i = r.event (idx i)) ∧
      (rLoc.Admissible ↔ r.Admissible)) ∨
    (∃ (k₀ : Nat) (cfgMid : Config T m),
      (∀ k, k₀ ≤ k → B.base.role (r.event k).action = .absent) ∧
      FiniteRun B (r.cfg 0).projRight
        (((projRightInfiniteRun A B compat r).prefixEvents k₀).filter
          (fun e => IOA.signature B.base e.action)) cfgMid ∧
      IdleTail B cfgMid (r.cfg k₀).projRight ∧
      (r.Admissible →
        FiniteAdmissible B (r.cfg 0).projRight
          (((projRightInfiniteRun A B compat r).prefixEvents k₀).filter
            (fun e => IOA.signature B.base e.action)) cfgMid)) :=
  (projRightInfiniteRun A B compat r).project_dichotomy

end DistributedAlgorithms.IOA.MMT

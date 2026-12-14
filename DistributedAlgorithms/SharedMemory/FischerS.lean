import Mathlib.Tactic

/-!
# Timing-Independent Safety and Well-Formedness for `FischerS` and Inner `S`

This standalone Lean 4 module formalizes the untimed atomic operational semantics
for:
1. The standalone two-register inner protocol `S` (`x : Option (Fin n)` initially
   arbitrary, `y : Bool` initially `false`).
2. The three-register combined protocol `FischerS` (`turn : Option (Fin n)`
   initially `none`, `x : Option (Fin n)` initially arbitrary, `y : Bool`
   initially `false`).

For arbitrary `n : Nat` (including `n = 0`), arbitrary initial `x`, and arbitrary
finite prefixes without timing, fairness, or contender bounds, we prove:
* Inductive safety invariants and timing-independent mutual exclusion for `S`.
* A step-by-step projection/replay simulation from `FischerS` onto `S`, yielding
  the inductive safety invariant and timing-independent mutual exclusion for
  `FischerS`, together with an outer `turn`-ownership invariant.
* Observable region well-formedness (`R --req--> T --enter--> C --exit--> E --ret--> R`,
  cyclic) for every process on arbitrary finite prefixes of both `S` and `FischerS`,
  showing internal steps preserve the visible region.
* Explicit phase/program-counter classification and step lemmas suitable for a
  later timed wrapper.
* A continuation-closed livelock/deadlock trap and named two-process negative
  witness in `FischerS` (and its projection in `S`), showing that without timing
  constraints two participants can reach a state where both remain trying, `y`
  stays `true`, nobody can enter critical under any continuation, and nobody can
  reset `y`.
-/

namespace DistributedAlgorithms.SharedMemory.FischerS

/-! ## Section 1: Common Utilities, Regions, and Observable Sequences -/

section Common

/-- Pointwise function update on `Fin n`. -/
def update {α : Type*} {n : Nat} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

@[simp] theorem update_same {α : Type*} {n : Nat} (f : Fin n → α) (i : Fin n) (a : α) :
    update f i a i = a := by
  simp [update]

@[simp] theorem update_ne {α : Type*} {n : Nat} (f : Fin n → α) (i j : Fin n) (a : α)
    (h : j ≠ i) : update f i a j = f j := by
  simp only [update, ite_eq_right h]

theorem update_eq_self {α : Type*} {n : Nat} (f : Fin n → α) (i : Fin n) :
    update f i (f i) = f := by
  funext j
  by_cases h : j = i
  · subst h
    simp [update]
  · simp only [update, ite_eq_right h]

private theorem comp_update {α β : Type*} {n : Nat} (g : α → β) (f : Fin n → α)
    (i : Fin n) (a : α) :
    (fun j => g (update f i a j)) = update (fun j => g (f j)) i (g a) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [update]
  · simp only [update, ite_eq_right h]

private theorem comp_update_of_eq {α β : Type*} {n : Nat} (g : α → β) (f : Fin n → α)
    (i : Fin n) (a : α) (heq : g a = g (f i)) :
    (fun j => g (update f i a j)) = (fun j => g (f j)) := by
  funext j
  by_cases h : j = i
  · subst h
    simpa [update] using heq
  · simp only [update, ite_eq_right h]

/-- User-visible protocol region of a process:
`R` (remainder), `T` (trying), `C` (critical), `E` (exit). -/
inductive Region where
  | R
  | T
  | C
  | E
  deriving DecidableEq, Repr

/-- Per-process observable input/output boundary events. -/
inductive ObsEvent where
  | req
  | enter
  | exit
  | ret
  deriving DecidableEq, Repr

/-- The unique observable event allowed from a given region. -/
@[simp] def Region.nextEvent : Region → ObsEvent
  | .R => .req
  | .T => .enter
  | .C => .exit
  | .E => .ret

/-- The unique successor region after taking the allowed observable event. -/
@[simp] def Region.nextRegion : Region → Region
  | .R => .T
  | .T => .C
  | .C => .E
  | .E => .R

/-- Per-step observable region transition relation (`R → T → C → E → R`). -/
inductive RegionStep : Region → ObsEvent → Region → Prop where
  | req : RegionStep .R .req .T
  | enter : RegionStep .T .enter .C
  | exit : RegionStep .C .exit .E
  | ret : RegionStep .E .ret .R

theorem RegionStep.eq_next {r₁ r₂ : Region} {e : ObsEvent} (h : RegionStep r₁ e r₂) :
    e = r₁.nextEvent ∧ r₂ = r₁.nextRegion := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem RegionStep.deterministic {r r₁ r₂ : Region} {e₁ e₂ : ObsEvent}
    (h₁ : RegionStep r e₁ r₁) (h₂ : RegionStep r e₂ r₂) :
    e₁ = e₂ ∧ r₁ = r₂ := by
  have ⟨he₁, hr₁⟩ := h₁.eq_next
  have ⟨he₂, hr₂⟩ := h₂.eq_next
  exact ⟨he₁.trans he₂.symm, hr₁.trans hr₂.symm⟩

/-- Finite observable sequence following the cyclic region automaton. -/
inductive ValidObsSeq : Region → List ObsEvent → Region → Prop where
  | nil (r : Region) : ValidObsSeq r [] r
  | cons {r₁ r₂ r₃ : Region} {e : ObsEvent} {es : List ObsEvent} :
      RegionStep r₁ e r₂ → ValidObsSeq r₂ es r₃ → ValidObsSeq r₁ (e :: es) r₃

/-- Exact expected cyclic observable sequence of length `k` starting from `r`. -/
def expectedSeq : Region → Nat → List ObsEvent
  | _, 0 => []
  | r, k + 1 => r.nextEvent :: expectedSeq r.nextRegion k

/-- Exact region reached after `k` cyclic observable events from `r`. -/
def advanceRegion : Region → Nat → Region
  | r, 0 => r
  | r, k + 1 => advanceRegion r.nextRegion k

theorem ValidObsSeq.append {r₁ r₂ r₃ : Region} {es₁ es₂ : List ObsEvent}
    (h₁ : ValidObsSeq r₁ es₁ r₂) (h₂ : ValidObsSeq r₂ es₂ r₃) :
    ValidObsSeq r₁ (es₁ ++ es₂) r₃ :=
  match h₁ with
  | .nil _ => h₂
  | .cons hstep hrest => ValidObsSeq.cons hstep (ValidObsSeq.append hrest h₂)

theorem ValidObsSeq.snoc {r₁ r₂ r₃ : Region} {es : List ObsEvent} {e : ObsEvent}
    (h₁ : ValidObsSeq r₁ es r₂) (h₂ : RegionStep r₂ e r₃) :
    ValidObsSeq r₁ (es ++ [e]) r₃ :=
  ValidObsSeq.append h₁ (ValidObsSeq.cons h₂ (ValidObsSeq.nil r₃))

/-- Every valid finite observable sequence starting from `r` is the exact cyclic
prefix `expectedSeq r es.length` ending at `advanceRegion r es.length`. -/
theorem ValidObsSeq.eq_expectedSeq {r r' : Region} {es : List ObsEvent}
    (h : ValidObsSeq r es r') :
    es = expectedSeq r es.length ∧ r' = advanceRegion r es.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .cons hstep hrest => by
      have ⟨he, hr⟩ := hstep.eq_next
      have ⟨hes, hr'⟩ := hrest.eq_expectedSeq
      subst he
      subst hr
      exact ⟨congrArg (List.cons _) hes, hr'⟩

theorem ValidObsSeq.deterministic {r r₁ r₂ : Region} {es : List ObsEvent}
    (h₁ : ValidObsSeq r es r₁) (h₂ : ValidObsSeq r es r₂) : r₁ = r₂ := by
  have ⟨_, hr₁⟩ := h₁.eq_expectedSeq
  have ⟨_, hr₂⟩ := h₂.eq_expectedSeq
  exact hr₁.trans hr₂.symm

end Common

/-! ## Section 2: Standalone Inner Two-Register Protocol `S` -/

section InnerProtocol

/-- Local program counter of a process in the standalone two-register protocol `S`. -/
inductive InnerPC where
  | rem
  | writeX
  | readY
  | setY
  | checkX
  | ready
  | crit
  | clearY
  | returning
  deriving DecidableEq, Repr

/-- Visible region associated with each `InnerPC`. -/
@[simp] def InnerPC.region : InnerPC → Region
  | .rem => .R
  | .writeX => .T
  | .readY => .T
  | .setY => .T
  | .checkX => .T
  | .ready => .T
  | .crit => .C
  | .clearY => .E
  | .returning => .E

/-- Protocol-controlled phases (trying and exit); `rem` and `crit` are user-controlled. -/
@[simp] def InnerPC.isControlled : InnerPC → Prop
  | .rem => False
  | .writeX => True
  | .readY => True
  | .setY => True
  | .checkX => True
  | .ready => True
  | .crit => False
  | .clearY => True
  | .returning => True

/-- Authenticated owner phases protected by the safety invariant (`ready`, `crit`, `clearY`). -/
@[simp] def InnerPC.isProtected : InnerPC → Prop
  | .rem => False
  | .writeX => False
  | .readY => False
  | .setY => False
  | .checkX => False
  | .ready => True
  | .crit => True
  | .clearY => True
  | .returning => False

/-- Trying region phases in `S`. -/
@[simp] def InnerPC.isTrying : InnerPC → Prop
  | .rem => False
  | .writeX => True
  | .readY => True
  | .setY => True
  | .checkX => True
  | .ready => True
  | .crit => False
  | .clearY => False
  | .returning => False

/-- Exit region phases in `S`. -/
@[simp] def InnerPC.isExit : InnerPC → Prop
  | .rem => False
  | .writeX => False
  | .readY => False
  | .setY => False
  | .checkX => False
  | .ready => False
  | .crit => False
  | .clearY => True
  | .returning => True

/-- Post-`readY` phases poised to set `y := true` or check `x`. -/
@[simp] def InnerPC.isPoised : InnerPC → Prop
  | .rem => False
  | .writeX => False
  | .readY => False
  | .setY => True
  | .checkX => True
  | .ready => False
  | .crit => False
  | .clearY => False
  | .returning => False

/-- Phases from which a process cannot pass `readY` once `y = true` and cannot clear `y`. -/
@[simp] def InnerPC.isTrapPhase : InnerPC → Prop
  | .rem => True
  | .writeX => True
  | .readY => True
  | .setY => False
  | .checkX => False
  | .ready => False
  | .crit => False
  | .clearY => False
  | .returning => False

/-- Inner retry loop phases (`writeX` and `readY`). -/
@[simp] def InnerPC.isInnerRetryPhase : InnerPC → Prop
  | .rem => False
  | .writeX => True
  | .readY => True
  | .setY => False
  | .checkX => False
  | .ready => False
  | .crit => False
  | .clearY => False
  | .returning => False

theorem InnerPC.isTrying_iff_region (p : InnerPC) : p.isTrying ↔ p.region = .T := by
  cases p <;> simp

theorem InnerPC.isExit_iff_region (p : InnerPC) : p.isExit ↔ p.region = .E := by
  cases p <;> simp

theorem InnerPC.isControlled_iff_region (p : InnerPC) :
    p.isControlled ↔ p.region = .T ∨ p.region = .E := by
  cases p <;> simp

theorem InnerPC.isControlled_iff_ne (p : InnerPC) :
    p.isControlled ↔ p ≠ .rem ∧ p ≠ .crit := by
  cases p <;> simp

theorem InnerPC.isTrying_of_isInnerRetryPhase {p : InnerPC} (h : p.isInnerRetryPhase) :
    p.isTrying := by
  cases p <;> simp at h ⊢

/-- Atomic local actions of standalone protocol `S`. -/
inductive InnerAction where
  | req
  | writeX
  | readYFree
  | readYBusy
  | setY
  | checkXOk
  | checkXFail
  | enter
  | exit
  | clearY
  | ret
  deriving DecidableEq, Repr

/-- Source program counter required for each `InnerAction`. -/
@[simp] def InnerAction.srcPC : InnerAction → InnerPC
  | .req => .rem
  | .writeX => .writeX
  | .readYFree => .readY
  | .readYBusy => .readY
  | .setY => .setY
  | .checkXOk => .checkX
  | .checkXFail => .checkX
  | .enter => .ready
  | .exit => .crit
  | .clearY => .clearY
  | .ret => .returning

/-- Target program counter produced by each `InnerAction`. -/
@[simp] def InnerAction.dstPC : InnerAction → InnerPC
  | .req => .writeX
  | .writeX => .readY
  | .readYFree => .setY
  | .readYBusy => .writeX
  | .setY => .checkX
  | .checkXOk => .ready
  | .checkXFail => .writeX
  | .enter => .crit
  | .exit => .clearY
  | .clearY => .returning
  | .ret => .rem

/-- Observable boundary event associated with an `InnerAction` (`none` for internal steps). -/
@[simp] def InnerAction.obsEvent : InnerAction → Option ObsEvent
  | .req => some .req
  | .writeX => none
  | .readYFree => none
  | .readYBusy => none
  | .setY => none
  | .checkXOk => none
  | .checkXFail => none
  | .enter => some .enter
  | .exit => some .exit
  | .clearY => none
  | .ret => some .ret

/-- Protocol-controlled actions (everything except user inputs `req` and `exit`). -/
@[simp] def InnerAction.isControlled : InnerAction → Prop
  | .req => False
  | .writeX => True
  | .readYFree => True
  | .readYBusy => True
  | .setY => True
  | .checkXOk => True
  | .checkXFail => True
  | .enter => True
  | .exit => False
  | .clearY => True
  | .ret => True

theorem InnerAction.isControlled_iff_srcPC (a : InnerAction) :
    a.isControlled ↔ a.srcPC.isControlled := by
  cases a <;> simp

/-- State of standalone protocol `S`: arbitrary-init `x`, Boolean `y`, and per-process PCs. -/
structure InnerState (n : Nat) where
  x : Option (Fin n)
  y : Bool
  pc : Fin n → InnerPC

/-- Initial-state predicate for `S`: `x` is completely unconstrained, `y = false`,
and every process starts in remainder. -/
def InnerInit {n : Nat} (s : InnerState n) : Prop :=
  s.y = false ∧ ∀ i : Fin n, s.pc i = .rem

/-- Explicit initial state of `S` parameterized by an arbitrary initial value `x0`. -/
def InnerState.initWith (n : Nat) (x0 : Option (Fin n)) : InnerState n where
  x := x0
  y := false
  pc := fun _ => .rem

theorem InnerState.initWith_isInit (n : Nat) (x0 : Option (Fin n)) :
    InnerInit (InnerState.initWith n x0) :=
  ⟨rfl, fun _ => rfl⟩

/-- The unique local action enabled for process `i` in state `s` of `S`. -/
def innerLocalAction {n : Nat} (s : InnerState n) (i : Fin n) : InnerAction :=
  match s.pc i with
  | .rem => .req
  | .writeX => .writeX
  | .readY =>
      match s.y with
      | false => .readYFree
      | true => .readYBusy
  | .setY => .setY
  | .checkX => if s.x = some i then .checkXOk else .checkXFail
  | .ready => .enter
  | .crit => .exit
  | .clearY => .clearY
  | .returning => .ret

/-- Deterministic next state when process `i` takes its enabled action in `S`. -/
def innerStepState {n : Nat} (s : InnerState n) (i : Fin n) : InnerState n :=
  match s.pc i with
  | .rem => { s with pc := update s.pc i .writeX }
  | .writeX => { s with x := some i, pc := update s.pc i .readY }
  | .readY =>
      match s.y with
      | false => { s with pc := update s.pc i .setY }
      | true => { s with pc := update s.pc i .writeX }
  | .setY => { s with y := true, pc := update s.pc i .checkX }
  | .checkX =>
      if s.x = some i then
        { s with pc := update s.pc i .ready }
      else
        { s with pc := update s.pc i .writeX }
  | .ready => { s with pc := update s.pc i .crit }
  | .crit => { s with pc := update s.pc i .clearY }
  | .clearY => { s with y := false, pc := update s.pc i .returning }
  | .returning => { s with pc := update s.pc i .rem }

/-- Atomic operational semantics of standalone inner protocol `S`. -/
inductive InnerStep {n : Nat} :
    InnerState n → Fin n → InnerAction → InnerState n → Prop where
  | req {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .rem) :
      InnerStep s i .req { s with pc := update s.pc i .writeX }
  | writeX {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .writeX) :
      InnerStep s i .writeX { s with x := some i, pc := update s.pc i .readY }
  | readYFree {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .readY) (hy : s.y = false) :
      InnerStep s i .readYFree { s with pc := update s.pc i .setY }
  | readYBusy {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .readY) (hy : s.y = true) :
      InnerStep s i .readYBusy { s with pc := update s.pc i .writeX }
  | setY {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .setY) :
      InnerStep s i .setY { s with y := true, pc := update s.pc i .checkX }
  | checkXOk {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .checkX) (hx : s.x = some i) :
      InnerStep s i .checkXOk { s with pc := update s.pc i .ready }
  | checkXFail {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .checkX) (hx : s.x ≠ some i) :
      InnerStep s i .checkXFail { s with pc := update s.pc i .writeX }
  | enter {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .ready) :
      InnerStep s i .enter { s with pc := update s.pc i .crit }
  | exit {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .crit) :
      InnerStep s i .exit { s with pc := update s.pc i .clearY }
  | clearY {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .clearY) :
      InnerStep s i .clearY { s with y := false, pc := update s.pc i .returning }
  | ret {s : InnerState n} {i : Fin n}
      (hpc : s.pc i = .returning) :
      InnerStep s i .ret { s with pc := update s.pc i .rem }

theorem innerStep_iff {n : Nat} (s : InnerState n) (i : Fin n) (a : InnerAction)
    (s' : InnerState n) :
    InnerStep s i a s' ↔ a = innerLocalAction s i ∧ s' = innerStepState s i := by
  constructor
  · intro hstep
    cases hstep with
    | req hpc => simp [innerLocalAction, innerStepState, hpc]
    | writeX hpc => simp [innerLocalAction, innerStepState, hpc]
    | readYFree hpc hy => simp [innerLocalAction, innerStepState, hpc, hy]
    | readYBusy hpc hy => simp [innerLocalAction, innerStepState, hpc, hy]
    | setY hpc => simp [innerLocalAction, innerStepState, hpc]
    | checkXOk hpc hx =>
        simp [innerLocalAction, innerStepState, hpc, ite_eq_left hx]
    | checkXFail hpc hx =>
        simp [innerLocalAction, innerStepState, hpc, ite_eq_right hx]
    | enter hpc => simp [innerLocalAction, innerStepState, hpc]
    | exit hpc => simp [innerLocalAction, innerStepState, hpc]
    | clearY hpc => simp [innerLocalAction, innerStepState, hpc]
    | ret hpc => simp [innerLocalAction, innerStepState, hpc]
  · intro ⟨ha, hs'⟩
    subst ha
    subst hs'
    cases hpc : s.pc i with
    | rem =>
        simp only [innerLocalAction, innerStepState, hpc]
        exact InnerStep.req hpc
    | writeX =>
        simp only [innerLocalAction, innerStepState, hpc]
        exact InnerStep.writeX hpc
    | readY =>
        cases hy : s.y with
        | false =>
            simp only [innerLocalAction, innerStepState, hpc, hy]
            simpa only [hy] using InnerStep.readYFree hpc hy
        | true =>
            simp only [innerLocalAction, innerStepState, hpc, hy]
            simpa only [hy] using InnerStep.readYBusy hpc hy
    | setY =>
        simp only [innerLocalAction, innerStepState, hpc]
        exact InnerStep.setY hpc
    | checkX =>
        by_cases hx : s.x = some i
        · simp only [innerLocalAction, innerStepState, hpc, ite_eq_left hx]
          exact InnerStep.checkXOk hpc hx
        · simp only [innerLocalAction, innerStepState, hpc, ite_eq_right hx]
          exact InnerStep.checkXFail hpc hx
    | ready =>
        simp only [innerLocalAction, innerStepState, hpc]
        exact InnerStep.enter hpc
    | crit =>
        simp only [innerLocalAction, innerStepState, hpc]
        exact InnerStep.exit hpc
    | clearY =>
        simp only [innerLocalAction, innerStepState, hpc]
        exact InnerStep.clearY hpc
    | returning =>
        simp only [innerLocalAction, innerStepState, hpc]
        exact InnerStep.ret hpc

theorem innerStep_enabled {n : Nat} (s : InnerState n) (i : Fin n) :
    ∃ a s', InnerStep s i a s' :=
  ⟨innerLocalAction s i, innerStepState s i, (innerStep_iff s i _ _).mpr ⟨rfl, rfl⟩⟩

theorem innerStep_deterministic {n : Nat} {s s₁ s₂ : InnerState n} {i : Fin n}
    {a₁ a₂ : InnerAction}
    (h₁ : InnerStep s i a₁ s₁) (h₂ : InnerStep s i a₂ s₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  have ⟨ha₁, hs₁⟩ := (innerStep_iff s i a₁ s₁).mp h₁
  have ⟨ha₂, hs₂⟩ := (innerStep_iff s i a₂ s₂).mp h₂
  exact ⟨ha₁.trans ha₂.symm, hs₁.trans hs₂.symm⟩

theorem innerStep_pc_src {n : Nat} {s s' : InnerState n} {i : Fin n} {a : InnerAction}
    (hstep : InnerStep s i a s') : s.pc i = a.srcPC := by
  cases hstep <;> assumption

theorem innerStep_pc_dst {n : Nat} {s s' : InnerState n} {i : Fin n} {a : InnerAction}
    (hstep : InnerStep s i a s') : s'.pc i = a.dstPC := by
  cases hstep <;> simp

theorem innerStep_pc_eq_update {n : Nat} {s s' : InnerState n} {i : Fin n} {a : InnerAction}
    (hstep : InnerStep s i a s') : s'.pc = update s.pc i a.dstPC := by
  cases hstep <;> rfl

theorem innerStep_pc_ne {n : Nat} {s s' : InnerState n} {i j : Fin n} {a : InnerAction}
    (hstep : InnerStep s j a s') (hne : i ≠ j) : s'.pc i = s.pc i := by
  rw [innerStep_pc_eq_update hstep, update_ne s.pc j i a.dstPC hne]

theorem innerStep_x_eq_of_ne_writeX {n : Nat} {s s' : InnerState n} {i : Fin n}
    {a : InnerAction} (hstep : InnerStep s i a s') (hne : a ≠ .writeX) :
    s'.x = s.x := by
  cases hstep with
  | writeX => exact absurd rfl hne
  | _ => rfl

theorem innerStep_y_eq_of_not_set_clear {n : Nat} {s s' : InnerState n} {i : Fin n}
    {a : InnerAction} (hstep : InnerStep s i a s') (h1 : a ≠ .setY) (h2 : a ≠ .clearY) :
    s'.y = s.y := by
  cases hstep with
  | setY => exact absurd rfl h1
  | clearY => exact absurd rfl h2
  | _ => rfl

/-- Internal steps of `S` preserve the acting process's visible region. -/
theorem innerStep_region_internal {n : Nat} {s s' : InnerState n} {i : Fin n}
    {a : InnerAction} (hstep : InnerStep s i a s') (hobs : a.obsEvent = none) :
    (s.pc i).region = (s'.pc i).region := by
  cases hstep <;> simp at hobs ⊢
  all_goals simp [*]

/-- Observable steps of `S` follow `RegionStep`. -/
theorem innerStep_region_obs {n : Nat} {s s' : InnerState n} {i : Fin n}
    {a : InnerAction} {e : ObsEvent}
    (hstep : InnerStep s i a s') (hobs : a.obsEvent = some e) :
    RegionStep (s.pc i).region e (s'.pc i).region := by
  cases hstep with
  | req hpc =>
      cases hobs
      simp only [hpc, update_same, InnerPC.region]
      exact RegionStep.req
  | enter hpc =>
      cases hobs
      simp only [hpc, update_same, InnerPC.region]
      exact RegionStep.enter
  | exit hpc =>
      cases hobs
      simp only [hpc, update_same, InnerPC.region]
      exact RegionStep.exit
  | ret hpc =>
      cases hobs
      simp only [hpc, update_same, InnerPC.region]
      exact RegionStep.ret
  | writeX | readYFree | readYBusy | setY | checkXOk | checkXFail | clearY =>
      cases hobs

/-- Finite execution trace of standalone protocol `S`. -/
inductive InnerExec {n : Nat} :
    InnerState n → List (Fin n × InnerAction) → InnerState n → Prop where
  | nil (s : InnerState n) : InnerExec s [] s
  | cons {s₁ s₂ s₃ : InnerState n} {j : Fin n} {a : InnerAction}
      {tr : List (Fin n × InnerAction)} :
      InnerStep s₁ j a s₂ → InnerExec s₂ tr s₃ → InnerExec s₁ ((j, a) :: tr) s₃

theorem InnerExec.trans {n : Nat} {s₁ s₂ s₃ : InnerState n}
    {tr₁ tr₂ : List (Fin n × InnerAction)}
    (h₁ : InnerExec s₁ tr₁ s₂) (h₂ : InnerExec s₂ tr₂ s₃) :
    InnerExec s₁ (tr₁ ++ tr₂) s₃ :=
  match h₁ with
  | .nil _ => h₂
  | .cons hstep hrest => InnerExec.cons hstep (InnerExec.trans hrest h₂)

theorem InnerExec.snoc {n : Nat} {s₁ s₂ s₃ : InnerState n}
    {tr : List (Fin n × InnerAction)} {j : Fin n} {a : InnerAction}
    (h₁ : InnerExec s₁ tr s₂) (h₂ : InnerStep s₂ j a s₃) :
    InnerExec s₁ (tr ++ [(j, a)]) s₃ :=
  InnerExec.trans h₁ (InnerExec.cons h₂ (InnerExec.nil s₃))

/-- Reachable states of standalone protocol `S` (from any initial state with arbitrary `x`). -/
def InnerReachable {n : Nat} (s : InnerState n) : Prop :=
  ∃ s₀ tr, InnerInit s₀ ∧ InnerExec s₀ tr s

theorem InnerReachable.init {n : Nat} {s₀ : InnerState n} (hinit : InnerInit s₀) :
    InnerReachable s₀ :=
  ⟨s₀, [], hinit, InnerExec.nil s₀⟩

theorem InnerReachable.step {n : Nat} {s s' : InnerState n} {j : Fin n} {a : InnerAction}
    (hr : InnerReachable s) (hstep : InnerStep s j a s') :
    InnerReachable s' := by
  have ⟨s₀, tr, hinit, hexec⟩ := hr
  exact ⟨s₀, tr ++ [(j, a)], hinit, hexec.snoc hstep⟩

/-- Extract the observable event sequence of process `i` from a trace of `S`. -/
def innerObsTraceOf {n : Nat} (i : Fin n) : List (Fin n × InnerAction) → List ObsEvent
  | [] => []
  | (j, a) :: tr =>
      if j = i then
        match a.obsEvent with
        | none => innerObsTraceOf i tr
        | some e => e :: innerObsTraceOf i tr
      else
        innerObsTraceOf i tr

theorem innerObsTraceOf_append {n : Nat} (i : Fin n)
    (tr₁ tr₂ : List (Fin n × InnerAction)) :
    innerObsTraceOf i (tr₁ ++ tr₂) = innerObsTraceOf i tr₁ ++ innerObsTraceOf i tr₂ := by
  induction tr₁ with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk j a =>
          simp only [List.cons_append, innerObsTraceOf]
          by_cases hji : j = i
          · rw [ite_eq_left hji, ite_eq_left hji]
            cases a.obsEvent with
            | none => exact ih
            | some e => exact congrArg (List.cons e) ih
          · rw [ite_eq_right hji, ite_eq_right hji]
            exact ih

/-! ### Inductive Safety Invariant and Mutual Exclusion for `S` -/

/-- Inductive timing-independent safety invariant for standalone protocol `S`.
Note that `x` is explicitly allowed to change while a process is protected (e.g., in `crit`),
because any new writer moves to `readY` rather than a poised phase (`setY` / `checkX`). -/
structure InnerInv {n : Nat} (s : InnerState n) : Prop where
  atMostOneProtected : ∀ i j, (s.pc i).isProtected → (s.pc j).isProtected → i = j
  yTrueOfProtected : ∀ i, (s.pc i).isProtected → s.y = true
  noPoisedOwnerOfProtected : ∀ i j, (s.pc i).isProtected → (s.pc j).isPoised → s.x ≠ some j
  yTrueOfCheckXOwner : ∀ i, s.pc i = .checkX → s.x = some i → s.y = true

theorem innerInv_init {n : Nat} {s : InnerState n} (hinit : InnerInit s) : InnerInv s :=
  { atMostOneProtected := fun i _ hi _ => by rw [hinit.2 i] at hi; exact False.elim hi
    yTrueOfProtected := fun i hi => by rw [hinit.2 i] at hi; exact False.elim hi
    noPoisedOwnerOfProtected := fun i _ hi _ => by rw [hinit.2 i] at hi; exact False.elim hi
    yTrueOfCheckXOwner := fun i hci _ => by rw [hinit.2 i] at hci; cases hci }

private theorem innerInv_of_subset {n : Nat} {s s' : InnerState n}
    (hinv : InnerInv s)
    (hx : s'.x = s.x) (hy : s'.y = s.y)
    (hprot : ∀ i, (s'.pc i).isProtected → (s.pc i).isProtected)
    (hpoised : ∀ i, (s'.pc i).isPoised → (s.pc i).isPoised)
    (hcheck : ∀ i, s'.pc i = .checkX → s.pc i = .checkX) :
    InnerInv s' :=
  { atMostOneProtected := fun i j hi hj =>
      hinv.atMostOneProtected i j (hprot i hi) (hprot j hj)
    yTrueOfProtected := fun i hi =>
      hy.trans (hinv.yTrueOfProtected i (hprot i hi))
    noPoisedOwnerOfProtected := fun i j hi hj heq =>
      hinv.noPoisedOwnerOfProtected i j (hprot i hi) (hpoised j hj) (hx.symm.trans heq)
    yTrueOfCheckXOwner := fun i hci hxi =>
      hy.trans (hinv.yTrueOfCheckXOwner i (hcheck i hci) (hx.symm.trans hxi)) }

theorem innerInv_step {n : Nat} {s s' : InnerState n} {k : Fin n} {a : InnerAction}
    (hinv : InnerInv s) (hstep : InnerStep s k a s') : InnerInv s' := by
  cases hstep with
  | req hpc =>
      refine innerInv_of_subset hinv rfl rfl ?_ ?_ ?_
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
  | writeX hpc =>
      have hprot : ∀ i, (update s.pc k .readY i).isProtected → (s.pc i).isProtected := by
        intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hi hj
        exact hinv.atMostOneProtected i j (hprot i hi) (hprot j hj)
      · intro i hi
        exact hinv.yTrueOfProtected i (hprot i hi)
      · intro i j _ hj heq
        injection heq with hkj
        subst hkj
        simp at hj
      · intro i hci heq
        injection heq with hki
        subst hki
        simp at hci
  | readYFree hpc hy =>
      have hnoProt : ∀ i, ¬ (update s.pc k .setY i).isProtected := by
        intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simp only [update_ne _ _ _ _ hik] at hi
          have ht := hinv.yTrueOfProtected i hi
          rw [hy] at ht
          cases ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i _ hi _
        exact False.elim (hnoProt i hi)
      · intro i hi
        exact False.elim (hnoProt i hi)
      · intro i _ hi _
        exact False.elim (hnoProt i hi)
      · intro i hci hxi
        by_cases hik : i = k
        · subst hik; simp at hci
        · simp only [update_ne _ _ _ _ hik] at hci
          exact hinv.yTrueOfCheckXOwner i hci hxi
  | readYBusy hpc hy =>
      refine innerInv_of_subset hinv rfl rfl ?_ ?_ ?_
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
  | setY hpc =>
      have hprot : ∀ i, (update s.pc k .checkX i).isProtected → (s.pc i).isProtected := by
        intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      have hpoised : ∀ i, (update s.pc k .checkX i).isPoised → (s.pc i).isPoised := by
        intro i hi
        by_cases hik : i = k
        · subst hik; rw [hpc]; trivial
        · simpa only [update_ne _ _ _ _ hik] using hi
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hi hj
        exact hinv.atMostOneProtected i j (hprot i hi) (hprot j hj)
      · intro _ _
        rfl
      · intro i j hi hj
        exact hinv.noPoisedOwnerOfProtected i j (hprot i hi) (hpoised j hj)
      · intro _ _ _
        rfl
  | checkXOk hpc hx =>
      have hnoOldProt : ∀ i, ¬ (s.pc i).isProtected := by
        intro i hi
        have hkPoised : (s.pc k).isPoised := by rw [hpc]; trivial
        exact hinv.noPoisedOwnerOfProtected i k hi hkPoised hx
      have hprotEqK : ∀ i, (update s.pc k .ready i).isProtected → i = k := by
        intro i hi
        by_cases hik : i = k
        · exact hik
        · simp only [update_ne _ _ _ _ hik] at hi
          exact False.elim (hnoOldProt i hi)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hi hj
        exact (hprotEqK i hi).trans (hprotEqK j hj).symm
      · intro _ _
        exact hinv.yTrueOfCheckXOwner k hpc hx
      · intro _ j _ hj heq
        have hkj : k = j := Option.some.inj (hx.symm.trans heq)
        subst hkj
        simp at hj
      · intro i hci hxi
        have hki : k = i := Option.some.inj (hx.symm.trans hxi)
        subst hki
        simp at hci
  | checkXFail hpc hx =>
      refine innerInv_of_subset hinv rfl rfl ?_ ?_ ?_
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
  | enter hpc =>
      refine innerInv_of_subset hinv rfl rfl ?_ ?_ ?_
      · intro i hi
        by_cases hik : i = k
        · subst hik; rw [hpc]; trivial
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
  | exit hpc =>
      refine innerInv_of_subset hinv rfl rfl ?_ ?_ ?_
      · intro i hi
        by_cases hik : i = k
        · subst hik; rw [hpc]; trivial
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
  | clearY hpc =>
      have hkProt : (s.pc k).isProtected := by rw [hpc]; trivial
      have hnoProt : ∀ i, ¬ (update s.pc k .returning i).isProtected := by
        intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simp only [update_ne _ _ _ _ hik] at hi
          exact hik (hinv.atMostOneProtected i k hi hkProt)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i _ hi _
        exact False.elim (hnoProt i hi)
      · intro i hi
        exact False.elim (hnoProt i hi)
      · intro i _ hi _
        exact False.elim (hnoProt i hi)
      · intro i hci hxi
        by_cases hik : i = k
        · subst hik; simp at hci
        · simp only [update_ne _ _ _ _ hik] at hci
          have hiPoised : (s.pc i).isPoised := by rw [hci]; trivial
          exact False.elim (hinv.noPoisedOwnerOfProtected k i hkProt hiPoised hxi)
  | ret hpc =>
      refine innerInv_of_subset hinv rfl rfl ?_ ?_ ?_
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp at hi
        · simpa only [update_ne _ _ _ _ hik] using hi

theorem innerInv_exec {n : Nat} {s₁ s₂ : InnerState n} {tr : List (Fin n × InnerAction)}
    (hinv : InnerInv s₁) (hexec : InnerExec s₁ tr s₂) : InnerInv s₂ :=
  match hexec with
  | .nil _ => hinv
  | .cons hstep hrest => innerInv_exec (innerInv_step hinv hstep) hrest

/-- The safety invariant holds in every reachable state of standalone protocol `S`. -/
theorem innerInv_reachable {n : Nat} {s : InnerState n} (hr : InnerReachable s) :
    InnerInv s := by
  have ⟨_, _, hinit, hexec⟩ := hr
  exact innerInv_exec (innerInv_init hinit) hexec

/-- At most one process can be in a protected phase (`ready`, `crit`, `clearY`) in `S`. -/
theorem inner_atMostOneProtected {n : Nat} {s : InnerState n} (hr : InnerReachable s)
    {i j : Fin n} (hi : (s.pc i).isProtected) (hj : (s.pc j).isProtected) :
    i = j :=
  (innerInv_reachable hr).atMostOneProtected i j hi hj

/-- Timing-independent mutual exclusion for standalone inner protocol `S`. -/
theorem inner_mutual_exclusion {n : Nat} {s : InnerState n} (hr : InnerReachable s)
    {i j : Fin n} (hi : s.pc i = .crit) (hj : s.pc j = .crit) :
    i = j :=
  inner_atMostOneProtected hr (by rw [hi]; trivial) (by rw [hj]; trivial)

/-! ### Observable Well-Formedness for `S` -/

/-- Every finite execution of `S` produces a valid per-process observable sequence
matching the region transition relation from start region to end region. -/
theorem innerExec_validObsSeq {n : Nat} {s₁ s₂ : InnerState n}
    {tr : List (Fin n × InnerAction)}
    (hexec : InnerExec s₁ tr s₂) (i : Fin n) :
    ValidObsSeq (s₁.pc i).region (innerObsTraceOf i tr) (s₂.pc i).region :=
  match hexec with
  | .nil s => ValidObsSeq.nil (s.pc i).region
  | .cons (j := j) (a := a) hstep hrest => by
      have ih := innerExec_validObsSeq hrest i
      simp only [innerObsTraceOf]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl]
        cases hobs : a.obsEvent with
        | none =>
            dsimp only
            rw [innerStep_region_internal hstep hobs]
            exact ih
        | some e =>
            dsimp only
            exact ValidObsSeq.cons (innerStep_region_obs hstep hobs) ih
      · rw [ite_eq_right hji]
        rw [← innerStep_pc_ne hstep (Ne.symm hji)]
        exact ih

/-- On any finite prefix of `S` starting from an initial state, every process's
observable sequence is a cyclic `req → enter → exit → ret` prefix from `R`
and matches its final region. -/
theorem innerExec_wellFormed_from_init {n : Nat} {s₀ s : InnerState n}
    {tr : List (Fin n × InnerAction)}
    (hinit : InnerInit s₀) (hexec : InnerExec s₀ tr s) (i : Fin n) :
    ValidObsSeq .R (innerObsTraceOf i tr) (s.pc i).region ∧
      innerObsTraceOf i tr = expectedSeq .R (innerObsTraceOf i tr).length ∧
      (s.pc i).region = advanceRegion .R (innerObsTraceOf i tr).length := by
  have hvalid : ValidObsSeq .R (innerObsTraceOf i tr) (s.pc i).region := by
    have h := innerExec_validObsSeq hexec i
    rw [hinit.2 i] at h
    exact h
  have ⟨hseq, hreg⟩ := hvalid.eq_expectedSeq
  exact ⟨hvalid, hseq, hreg⟩

end InnerProtocol

/-! ## Section 3: Three-Register Combined Protocol `FischerS` -/

section CombinedProtocol

/-- Local program counter of a process in the three-register `FischerS` protocol. -/
inductive PC where
  | rem
  | pollTurn
  | writeTurn
  | checkTurn
  | writeX
  | readY
  | setY
  | checkX
  | ready
  | crit
  | clearY
  | clearTurn
  | returning
  deriving DecidableEq, Repr

/-- Visible region associated with each `FischerS` program counter. -/
@[simp] def PC.region : PC → Region
  | .rem => .R
  | .pollTurn => .T
  | .writeTurn => .T
  | .checkTurn => .T
  | .writeX => .T
  | .readY => .T
  | .setY => .T
  | .checkX => .T
  | .ready => .T
  | .crit => .C
  | .clearY => .E
  | .clearTurn => .E
  | .returning => .E

/-- Protocol-controlled phases (trying and exit); `rem` and `crit` are user-controlled. -/
@[simp] def PC.isControlled : PC → Prop
  | .rem => False
  | .pollTurn => True
  | .writeTurn => True
  | .checkTurn => True
  | .writeX => True
  | .readY => True
  | .setY => True
  | .checkX => True
  | .ready => True
  | .crit => False
  | .clearY => True
  | .clearTurn => True
  | .returning => True

/-- Authenticated owner phases protected by the safety invariant (`ready`, `crit`, `clearY`). -/
@[simp] def PC.isProtected : PC → Prop
  | .rem => False
  | .pollTurn => False
  | .writeTurn => False
  | .checkTurn => False
  | .writeX => False
  | .readY => False
  | .setY => False
  | .checkX => False
  | .ready => True
  | .crit => True
  | .clearY => True
  | .clearTurn => False
  | .returning => False

/-- Trying region phases in `FischerS` (outer gate attempts, inner attempts, and `ready`). -/
@[simp] def PC.isTrying : PC → Prop
  | .rem => False
  | .pollTurn => True
  | .writeTurn => True
  | .checkTurn => True
  | .writeX => True
  | .readY => True
  | .setY => True
  | .checkX => True
  | .ready => True
  | .crit => False
  | .clearY => False
  | .clearTurn => False
  | .returning => False

/-- Exit region phases in `FischerS` (`clearY`, `clearTurn`, `returning`). -/
@[simp] def PC.isExit : PC → Prop
  | .rem => False
  | .pollTurn => False
  | .writeTurn => False
  | .checkTurn => False
  | .writeX => False
  | .readY => False
  | .setY => False
  | .checkX => False
  | .ready => False
  | .crit => False
  | .clearY => True
  | .clearTurn => True
  | .returning => True

/-- Outer Fischer gate phases prior to entering inner `S`. -/
@[simp] def PC.isOuter : PC → Prop
  | .rem => False
  | .pollTurn => True
  | .writeTurn => True
  | .checkTurn => True
  | .writeX => False
  | .readY => False
  | .setY => False
  | .checkX => False
  | .ready => False
  | .crit => False
  | .clearY => False
  | .clearTurn => False
  | .returning => False

/-- Active inner protocol phases (from `writeX` through `clearY`). -/
@[simp] def PC.isInner : PC → Prop
  | .rem => False
  | .pollTurn => False
  | .writeTurn => False
  | .checkTurn => False
  | .writeX => True
  | .readY => True
  | .setY => True
  | .checkX => True
  | .ready => True
  | .crit => True
  | .clearY => True
  | .clearTurn => False
  | .returning => False

/-- Post-`readY` phases poised to set `y := true` or check `x`. -/
@[simp] def PC.isPoised : PC → Prop
  | .rem => False
  | .pollTurn => False
  | .writeTurn => False
  | .checkTurn => False
  | .writeX => False
  | .readY => False
  | .setY => True
  | .checkX => True
  | .ready => False
  | .crit => False
  | .clearY => False
  | .clearTurn => False
  | .returning => False

/-- Phases in which a process may currently be named by the outer register `turn`. -/
@[simp] def PC.canOwnTurn : PC → Prop
  | .rem => False
  | .pollTurn => False
  | .writeTurn => False
  | .checkTurn => True
  | .writeX => True
  | .readY => True
  | .setY => True
  | .checkX => True
  | .ready => True
  | .crit => True
  | .clearY => True
  | .clearTurn => True
  | .returning => False

/-- Phases from which no process can pass `readY` once `y = true` and none can clear `y`. -/
@[simp] def PC.isTrapPhase : PC → Prop
  | .rem => True
  | .pollTurn => True
  | .writeTurn => True
  | .checkTurn => True
  | .writeX => True
  | .readY => True
  | .setY => False
  | .checkX => False
  | .ready => False
  | .crit => False
  | .clearY => False
  | .clearTurn => False
  | .returning => False

/-- Inner retry loop phases (`writeX` and `readY`). -/
@[simp] def PC.isInnerRetryPhase : PC → Prop
  | .rem => False
  | .pollTurn => False
  | .writeTurn => False
  | .checkTurn => False
  | .writeX => True
  | .readY => True
  | .setY => False
  | .checkX => False
  | .ready => False
  | .crit => False
  | .clearY => False
  | .clearTurn => False
  | .returning => False

theorem PC.isTrying_iff_region (p : PC) : p.isTrying ↔ p.region = .T := by
  cases p <;> simp

theorem PC.isExit_iff_region (p : PC) : p.isExit ↔ p.region = .E := by
  cases p <;> simp

theorem PC.isControlled_iff_region (p : PC) :
    p.isControlled ↔ p.region = .T ∨ p.region = .E := by
  cases p <;> simp

theorem PC.isControlled_iff_ne (p : PC) :
    p.isControlled ↔ p ≠ .rem ∧ p ≠ .crit := by
  cases p <;> simp

theorem PC.isTrying_of_isInnerRetryPhase {p : PC} (h : p.isInnerRetryPhase) :
    p.isTrying := by
  cases p <;> simp at h ⊢

/-- Atomic local actions of the three-register `FischerS` protocol. -/
inductive Action where
  | req
  | pollTurnEmpty
  | pollTurnBusy
  | writeTurn
  | checkTurnOk
  | checkTurnFail
  | writeX
  | readYFree
  | readYBusy
  | setY
  | checkXOk
  | checkXFail
  | enter
  | exit
  | clearY
  | clearTurn
  | ret
  deriving DecidableEq, Repr

/-- Source program counter required for each `FischerS` action. -/
@[simp] def Action.srcPC : Action → PC
  | .req => .rem
  | .pollTurnEmpty => .pollTurn
  | .pollTurnBusy => .pollTurn
  | .writeTurn => .writeTurn
  | .checkTurnOk => .checkTurn
  | .checkTurnFail => .checkTurn
  | .writeX => .writeX
  | .readYFree => .readY
  | .readYBusy => .readY
  | .setY => .setY
  | .checkXOk => .checkX
  | .checkXFail => .checkX
  | .enter => .ready
  | .exit => .crit
  | .clearY => .clearY
  | .clearTurn => .clearTurn
  | .ret => .returning

/-- Target program counter produced by each `FischerS` action. -/
@[simp] def Action.dstPC : Action → PC
  | .req => .pollTurn
  | .pollTurnEmpty => .writeTurn
  | .pollTurnBusy => .pollTurn
  | .writeTurn => .checkTurn
  | .checkTurnOk => .writeX
  | .checkTurnFail => .pollTurn
  | .writeX => .readY
  | .readYFree => .setY
  | .readYBusy => .writeX
  | .setY => .checkX
  | .checkXOk => .ready
  | .checkXFail => .writeX
  | .enter => .crit
  | .exit => .clearY
  | .clearY => .clearTurn
  | .clearTurn => .returning
  | .ret => .rem

/-- Observable boundary event associated with a `FischerS` action (`none` for internal steps). -/
@[simp] def Action.obsEvent : Action → Option ObsEvent
  | .req => some .req
  | .pollTurnEmpty => none
  | .pollTurnBusy => none
  | .writeTurn => none
  | .checkTurnOk => none
  | .checkTurnFail => none
  | .writeX => none
  | .readYFree => none
  | .readYBusy => none
  | .setY => none
  | .checkXOk => none
  | .checkXFail => none
  | .enter => some .enter
  | .exit => some .exit
  | .clearY => none
  | .clearTurn => none
  | .ret => some .ret

/-- Protocol-controlled actions (everything except user inputs `req` and `exit`). -/
@[simp] def Action.isControlled : Action → Prop
  | .req => False
  | .pollTurnEmpty => True
  | .pollTurnBusy => True
  | .writeTurn => True
  | .checkTurnOk => True
  | .checkTurnFail => True
  | .writeX => True
  | .readYFree => True
  | .readYBusy => True
  | .setY => True
  | .checkXOk => True
  | .checkXFail => True
  | .enter => True
  | .exit => False
  | .clearY => True
  | .clearTurn => True
  | .ret => True

theorem Action.isControlled_iff_srcPC (a : Action) :
    a.isControlled ↔ a.srcPC.isControlled := by
  cases a <;> simp

/-- Untimed state of `FischerS`: outer `turn`, inner `x` and `y`, and per-process PCs. -/
structure State (n : Nat) where
  turn : Option (Fin n)
  x : Option (Fin n)
  y : Bool
  pc : Fin n → PC

/-- Initial-state predicate for `FischerS`: `turn = none`, `y = false`, every process
starts in remainder, and `x` is completely arbitrary. -/
def Init {n : Nat} (s : State n) : Prop :=
  s.turn = none ∧ s.y = false ∧ ∀ i : Fin n, s.pc i = .rem

/-- Explicit initial state of `FischerS` parameterized by an arbitrary initial `x0`. -/
def State.initWith (n : Nat) (x0 : Option (Fin n)) : State n where
  turn := none
  x := x0
  y := false
  pc := fun _ => .rem

theorem State.initWith_isInit (n : Nat) (x0 : Option (Fin n)) :
    Init (State.initWith n x0) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The unique local action enabled for process `i` in untimed `FischerS` state `s`. -/
def localAction {n : Nat} (s : State n) (i : Fin n) : Action :=
  match s.pc i with
  | .rem => .req
  | .pollTurn =>
      match s.turn with
      | none => .pollTurnEmpty
      | some _ => .pollTurnBusy
  | .writeTurn => .writeTurn
  | .checkTurn => if s.turn = some i then .checkTurnOk else .checkTurnFail
  | .writeX => .writeX
  | .readY =>
      match s.y with
      | false => .readYFree
      | true => .readYBusy
  | .setY => .setY
  | .checkX => if s.x = some i then .checkXOk else .checkXFail
  | .ready => .enter
  | .crit => .exit
  | .clearY => .clearY
  | .clearTurn => .clearTurn
  | .returning => .ret

/-- Deterministic next state when process `i` takes its enabled action in `FischerS`. -/
def stepState {n : Nat} (s : State n) (i : Fin n) : State n :=
  match s.pc i with
  | .rem => { s with pc := update s.pc i .pollTurn }
  | .pollTurn =>
      match s.turn with
      | none => { s with pc := update s.pc i .writeTurn }
      | some _ => s
  | .writeTurn => { s with turn := some i, pc := update s.pc i .checkTurn }
  | .checkTurn =>
      if s.turn = some i then
        { s with pc := update s.pc i .writeX }
      else
        { s with pc := update s.pc i .pollTurn }
  | .writeX => { s with x := some i, pc := update s.pc i .readY }
  | .readY =>
      match s.y with
      | false => { s with pc := update s.pc i .setY }
      | true => { s with pc := update s.pc i .writeX }
  | .setY => { s with y := true, pc := update s.pc i .checkX }
  | .checkX =>
      if s.x = some i then
        { s with pc := update s.pc i .ready }
      else
        { s with pc := update s.pc i .writeX }
  | .ready => { s with pc := update s.pc i .crit }
  | .crit => { s with pc := update s.pc i .clearY }
  | .clearY => { s with y := false, pc := update s.pc i .clearTurn }
  | .clearTurn => { s with turn := none, pc := update s.pc i .returning }
  | .returning => { s with pc := update s.pc i .rem }

/-- Atomic operational semantics of the three-register `FischerS` protocol. -/
inductive Step {n : Nat} : State n → Fin n → Action → State n → Prop where
  | req {s : State n} {i : Fin n}
      (hpc : s.pc i = .rem) :
      Step s i .req { s with pc := update s.pc i .pollTurn }
  | pollTurnEmpty {s : State n} {i : Fin n}
      (hpc : s.pc i = .pollTurn) (hturn : s.turn = none) :
      Step s i .pollTurnEmpty { s with pc := update s.pc i .writeTurn }
  | pollTurnBusy {s : State n} {i : Fin n}
      (hpc : s.pc i = .pollTurn) (hturn : s.turn ≠ none) :
      Step s i .pollTurnBusy s
  | writeTurn {s : State n} {i : Fin n}
      (hpc : s.pc i = .writeTurn) :
      Step s i .writeTurn { s with turn := some i, pc := update s.pc i .checkTurn }
  | checkTurnOk {s : State n} {i : Fin n}
      (hpc : s.pc i = .checkTurn) (hturn : s.turn = some i) :
      Step s i .checkTurnOk { s with pc := update s.pc i .writeX }
  | checkTurnFail {s : State n} {i : Fin n}
      (hpc : s.pc i = .checkTurn) (hturn : s.turn ≠ some i) :
      Step s i .checkTurnFail { s with pc := update s.pc i .pollTurn }
  | writeX {s : State n} {i : Fin n}
      (hpc : s.pc i = .writeX) :
      Step s i .writeX { s with x := some i, pc := update s.pc i .readY }
  | readYFree {s : State n} {i : Fin n}
      (hpc : s.pc i = .readY) (hy : s.y = false) :
      Step s i .readYFree { s with pc := update s.pc i .setY }
  | readYBusy {s : State n} {i : Fin n}
      (hpc : s.pc i = .readY) (hy : s.y = true) :
      Step s i .readYBusy { s with pc := update s.pc i .writeX }
  | setY {s : State n} {i : Fin n}
      (hpc : s.pc i = .setY) :
      Step s i .setY { s with y := true, pc := update s.pc i .checkX }
  | checkXOk {s : State n} {i : Fin n}
      (hpc : s.pc i = .checkX) (hx : s.x = some i) :
      Step s i .checkXOk { s with pc := update s.pc i .ready }
  | checkXFail {s : State n} {i : Fin n}
      (hpc : s.pc i = .checkX) (hx : s.x ≠ some i) :
      Step s i .checkXFail { s with pc := update s.pc i .writeX }
  | enter {s : State n} {i : Fin n}
      (hpc : s.pc i = .ready) :
      Step s i .enter { s with pc := update s.pc i .crit }
  | exit {s : State n} {i : Fin n}
      (hpc : s.pc i = .crit) :
      Step s i .exit { s with pc := update s.pc i .clearY }
  | clearY {s : State n} {i : Fin n}
      (hpc : s.pc i = .clearY) :
      Step s i .clearY { s with y := false, pc := update s.pc i .clearTurn }
  | clearTurn {s : State n} {i : Fin n}
      (hpc : s.pc i = .clearTurn) :
      Step s i .clearTurn { s with turn := none, pc := update s.pc i .returning }
  | ret {s : State n} {i : Fin n}
      (hpc : s.pc i = .returning) :
      Step s i .ret { s with pc := update s.pc i .rem }

theorem step_iff {n : Nat} (s : State n) (i : Fin n) (a : Action) (s' : State n) :
    Step s i a s' ↔ a = localAction s i ∧ s' = stepState s i := by
  constructor
  · intro hstep
    cases hstep with
    | req hpc => simp [localAction, stepState, hpc]
    | pollTurnEmpty hpc hturn =>
        simp [localAction, stepState, hpc, hturn]
    | pollTurnBusy hpc hturn =>
        cases h : s.turn with
        | none => exact absurd h hturn
        | some _ => simp [localAction, stepState, hpc, h]
    | writeTurn hpc => simp [localAction, stepState, hpc]
    | checkTurnOk hpc hturn =>
        simp [localAction, stepState, hpc, ite_eq_left hturn]
    | checkTurnFail hpc hturn =>
        simp [localAction, stepState, hpc, ite_eq_right hturn]
    | writeX hpc => simp [localAction, stepState, hpc]
    | readYFree hpc hy => simp [localAction, stepState, hpc, hy]
    | readYBusy hpc hy => simp [localAction, stepState, hpc, hy]
    | setY hpc => simp [localAction, stepState, hpc]
    | checkXOk hpc hx =>
        simp [localAction, stepState, hpc, ite_eq_left hx]
    | checkXFail hpc hx =>
        simp [localAction, stepState, hpc, ite_eq_right hx]
    | enter hpc => simp [localAction, stepState, hpc]
    | exit hpc => simp [localAction, stepState, hpc]
    | clearY hpc => simp [localAction, stepState, hpc]
    | clearTurn hpc => simp [localAction, stepState, hpc]
    | ret hpc => simp [localAction, stepState, hpc]
  · intro ⟨ha, hs'⟩
    subst ha
    subst hs'
    cases hpc : s.pc i with
    | rem =>
        simp only [localAction, stepState, hpc]
        exact Step.req hpc
    | pollTurn =>
        cases hturn : s.turn with
        | none =>
            simp only [localAction, stepState, hpc, hturn]
            simpa only [hturn] using Step.pollTurnEmpty hpc hturn
        | some _ =>
            simp only [localAction, stepState, hpc, hturn]
            exact Step.pollTurnBusy hpc (by rw [hturn]; intro h; cases h)
    | writeTurn =>
        simp only [localAction, stepState, hpc]
        exact Step.writeTurn hpc
    | checkTurn =>
        by_cases hturn : s.turn = some i
        · simp only [localAction, stepState, hpc, ite_eq_left hturn]
          exact Step.checkTurnOk hpc hturn
        · simp only [localAction, stepState, hpc, ite_eq_right hturn]
          exact Step.checkTurnFail hpc hturn
    | writeX =>
        simp only [localAction, stepState, hpc]
        exact Step.writeX hpc
    | readY =>
        cases hy : s.y with
        | false =>
            simp only [localAction, stepState, hpc, hy]
            simpa only [hy] using Step.readYFree hpc hy
        | true =>
            simp only [localAction, stepState, hpc, hy]
            simpa only [hy] using Step.readYBusy hpc hy
    | setY =>
        simp only [localAction, stepState, hpc]
        exact Step.setY hpc
    | checkX =>
        by_cases hx : s.x = some i
        · simp only [localAction, stepState, hpc, ite_eq_left hx]
          exact Step.checkXOk hpc hx
        · simp only [localAction, stepState, hpc, ite_eq_right hx]
          exact Step.checkXFail hpc hx
    | ready =>
        simp only [localAction, stepState, hpc]
        exact Step.enter hpc
    | crit =>
        simp only [localAction, stepState, hpc]
        exact Step.exit hpc
    | clearY =>
        simp only [localAction, stepState, hpc]
        exact Step.clearY hpc
    | clearTurn =>
        simp only [localAction, stepState, hpc]
        exact Step.clearTurn hpc
    | returning =>
        simp only [localAction, stepState, hpc]
        exact Step.ret hpc

theorem step_enabled {n : Nat} (s : State n) (i : Fin n) :
    ∃ a s', Step s i a s' :=
  ⟨localAction s i, stepState s i, (step_iff s i _ _).mpr ⟨rfl, rfl⟩⟩

theorem step_deterministic {n : Nat} {s s₁ s₂ : State n} {i : Fin n} {a₁ a₂ : Action}
    (h₁ : Step s i a₁ s₁) (h₂ : Step s i a₂ s₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  have ⟨ha₁, hs₁⟩ := (step_iff s i a₁ s₁).mp h₁
  have ⟨ha₂, hs₂⟩ := (step_iff s i a₂ s₂).mp h₂
  exact ⟨ha₁.trans ha₂.symm, hs₁.trans hs₂.symm⟩

theorem step_pc_src {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') : s.pc i = a.srcPC := by
  cases hstep <;> assumption

theorem step_pc_dst {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') : s'.pc i = a.dstPC := by
  cases hstep with
  | pollTurnBusy hpc _ => exact hpc
  | _ => simp

theorem step_pc_eq_update {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') : s'.pc = update s.pc i a.dstPC := by
  cases hstep with
  | pollTurnBusy hpc _ =>
      simp only [Action.dstPC]
      rw [← hpc, update_eq_self]
  | _ => rfl

theorem step_pc_ne {n : Nat} {s s' : State n} {i j : Fin n} {a : Action}
    (hstep : Step s j a s') (hne : i ≠ j) : s'.pc i = s.pc i := by
  rw [step_pc_eq_update hstep, update_ne s.pc j i a.dstPC hne]

theorem step_turn_eq_of_not_write_clear {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') (h1 : a ≠ .writeTurn) (h2 : a ≠ .clearTurn) :
    s'.turn = s.turn := by
  cases hstep with
  | writeTurn => exact absurd rfl h1
  | clearTurn => exact absurd rfl h2
  | _ => rfl

theorem step_x_eq_of_ne_writeX {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') (hne : a ≠ .writeX) :
    s'.x = s.x := by
  cases hstep with
  | writeX => exact absurd rfl hne
  | _ => rfl

theorem step_y_eq_of_not_set_clear {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') (h1 : a ≠ .setY) (h2 : a ≠ .clearY) :
    s'.y = s.y := by
  cases hstep with
  | setY => exact absurd rfl h1
  | clearY => exact absurd rfl h2
  | _ => rfl

/-- Explicit branch characterization of the outer `checkTurn` phase (the clock-window
check in a later timed wrapper). -/
theorem step_checkTurn_cases {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') (hpc : s.pc i = .checkTurn) :
    (a = .checkTurnOk ∧ s.turn = some i ∧ s' = { s with pc := update s.pc i .writeX }) ∨
      (a = .checkTurnFail ∧ s.turn ≠ some i ∧ s' = { s with pc := update s.pc i .pollTurn }) := by
  cases hstep with
  | checkTurnOk _ hturn => exact Or.inl ⟨rfl, hturn, rfl⟩
  | checkTurnFail _ hturn => exact Or.inr ⟨rfl, hturn, rfl⟩
  | req h | pollTurnEmpty h _ | pollTurnBusy h _ | writeTurn h | writeX h
  | readYFree h _ | readYBusy h _ | setY h | checkXOk h _ | checkXFail h _
  | enter h | exit h | clearY h | clearTurn h | ret h =>
      rw [hpc] at h
      cases h

/-- Internal steps of `FischerS` preserve the acting process's visible region. -/
theorem step_region_internal {n : Nat} {s s' : State n} {i : Fin n} {a : Action}
    (hstep : Step s i a s') (hobs : a.obsEvent = none) :
    (s.pc i).region = (s'.pc i).region := by
  cases hstep <;> simp at hobs ⊢
  all_goals simp [*]

/-- Observable steps of `FischerS` follow `RegionStep`. -/
theorem step_region_obs {n : Nat} {s s' : State n} {i : Fin n} {a : Action} {e : ObsEvent}
    (hstep : Step s i a s') (hobs : a.obsEvent = some e) :
    RegionStep (s.pc i).region e (s'.pc i).region := by
  cases hstep with
  | req hpc =>
      cases hobs
      simp only [hpc, update_same, PC.region]
      exact RegionStep.req
  | enter hpc =>
      cases hobs
      simp only [hpc, update_same, PC.region]
      exact RegionStep.enter
  | exit hpc =>
      cases hobs
      simp only [hpc, update_same, PC.region]
      exact RegionStep.exit
  | ret hpc =>
      cases hobs
      simp only [hpc, update_same, PC.region]
      exact RegionStep.ret
  | pollTurnEmpty | pollTurnBusy | writeTurn | checkTurnOk | checkTurnFail
  | writeX | readYFree | readYBusy | setY | checkXOk | checkXFail | clearY | clearTurn =>
      cases hobs

/-- Finite execution trace of `FischerS`. -/
inductive Exec {n : Nat} : State n → List (Fin n × Action) → State n → Prop where
  | nil (s : State n) : Exec s [] s
  | cons {s₁ s₂ s₃ : State n} {j : Fin n} {a : Action} {tr : List (Fin n × Action)} :
      Step s₁ j a s₂ → Exec s₂ tr s₃ → Exec s₁ ((j, a) :: tr) s₃

theorem Exec.trans {n : Nat} {s₁ s₂ s₃ : State n} {tr₁ tr₂ : List (Fin n × Action)}
    (h₁ : Exec s₁ tr₁ s₂) (h₂ : Exec s₂ tr₂ s₃) :
    Exec s₁ (tr₁ ++ tr₂) s₃ :=
  match h₁ with
  | .nil _ => h₂
  | .cons hstep hrest => Exec.cons hstep (Exec.trans hrest h₂)

theorem Exec.snoc {n : Nat} {s₁ s₂ s₃ : State n} {tr : List (Fin n × Action)}
    {j : Fin n} {a : Action}
    (h₁ : Exec s₁ tr s₂) (h₂ : Step s₂ j a s₃) :
    Exec s₁ (tr ++ [(j, a)]) s₃ :=
  Exec.trans h₁ (Exec.cons h₂ (Exec.nil s₃))

/-- Reachable states of `FischerS` (from any initial state with arbitrary `x`). -/
def Reachable {n : Nat} (s : State n) : Prop :=
  ∃ s₀ tr, Init s₀ ∧ Exec s₀ tr s

theorem Reachable.init {n : Nat} {s₀ : State n} (hinit : Init s₀) : Reachable s₀ :=
  ⟨s₀, [], hinit, Exec.nil s₀⟩

theorem Reachable.step {n : Nat} {s s' : State n} {j : Fin n} {a : Action}
    (hr : Reachable s) (hstep : Step s j a s') : Reachable s' := by
  have ⟨s₀, tr, hinit, hexec⟩ := hr
  exact ⟨s₀, tr ++ [(j, a)], hinit, hexec.snoc hstep⟩

/-- Extract the observable event sequence of process `i` from a `FischerS` trace. -/
def obsTraceOf {n : Nat} (i : Fin n) : List (Fin n × Action) → List ObsEvent
  | [] => []
  | (j, a) :: tr =>
      if j = i then
        match a.obsEvent with
        | none => obsTraceOf i tr
        | some e => e :: obsTraceOf i tr
      else
        obsTraceOf i tr

theorem obsTraceOf_append {n : Nat} (i : Fin n) (tr₁ tr₂ : List (Fin n × Action)) :
    obsTraceOf i (tr₁ ++ tr₂) = obsTraceOf i tr₁ ++ obsTraceOf i tr₂ := by
  induction tr₁ with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk j a =>
          simp only [List.cons_append, obsTraceOf]
          by_cases hji : j = i
          · rw [ite_eq_left hji, ite_eq_left hji]
            cases a.obsEvent with
            | none => exact ih
            | some e => exact congrArg (List.cons e) ih
          · rw [ite_eq_right hji, ite_eq_right hji]
            exact ih

end CombinedProtocol

/-! ## Section 4: Projection onto `S`, Safety Invariants, and Well-Formedness for `FischerS` -/

section ProjectionAndSafety

/-- Projection of `FischerS` program counters onto standalone inner protocol `S`.
All outer-gate phases project to `.rem`, and `clearTurn` projects to `.returning`. -/
@[simp] def PC.project : PC → InnerPC
  | .rem => .rem
  | .pollTurn => .rem
  | .writeTurn => .rem
  | .checkTurn => .rem
  | .writeX => .writeX
  | .readY => .readY
  | .setY => .setY
  | .checkX => .checkX
  | .ready => .ready
  | .crit => .crit
  | .clearY => .clearY
  | .clearTurn => .returning
  | .returning => .returning

/-- Projection of `FischerS` actions onto `S`:
successful outer `checkTurnOk` maps to `InnerAction.req`, `clearY` to `clearY`,
`ret` to `ret`, and outer-gate actions plus `clearTurn` map to stutters (`none`). -/
@[simp] def Action.project : Action → Option InnerAction
  | .req => none
  | .pollTurnEmpty => none
  | .pollTurnBusy => none
  | .writeTurn => none
  | .checkTurnOk => some .req
  | .checkTurnFail => none
  | .writeX => some .writeX
  | .readYFree => some .readYFree
  | .readYBusy => some .readYBusy
  | .setY => some .setY
  | .checkXOk => some .checkXOk
  | .checkXFail => some .checkXFail
  | .enter => some .enter
  | .exit => some .exit
  | .clearY => some .clearY
  | .clearTurn => none
  | .ret => some .ret

/-- State projection from `FischerS` onto standalone `S`. -/
def projectState {n : Nat} (s : State n) : InnerState n where
  x := s.x
  y := s.y
  pc := fun i => (s.pc i).project

/-- Trace projection from `FischerS` onto standalone `S` (dropping stutter steps). -/
def projectTrace {n : Nat} : List (Fin n × Action) → List (Fin n × InnerAction)
  | [] => []
  | (j, a) :: tr =>
      match a.project with
      | none => projectTrace tr
      | some ia => (j, ia) :: projectTrace tr

theorem PC.project_isProtected_iff (p : PC) : p.project.isProtected ↔ p.isProtected := by
  cases p <;> simp

theorem PC.project_isPoised_iff (p : PC) : p.project.isPoised ↔ p.isPoised := by
  cases p <;> simp

theorem PC.project_eq_crit_iff (p : PC) : p.project = .crit ↔ p = .crit := by
  cases p <;> simp

theorem PC.project_eq_checkX_iff (p : PC) : p.project = .checkX ↔ p = .checkX := by
  cases p <;> simp

theorem PC.project_isTrapPhase_iff (p : PC) : p.project.isTrapPhase ↔ p.isTrapPhase := by
  cases p <;> simp

theorem PC.project_isInnerRetryPhase_iff (p : PC) :
    p.project.isInnerRetryPhase ↔ p.isInnerRetryPhase := by
  cases p <;> simp

theorem init_project {n : Nat} {s : State n} (hinit : Init s) :
    InnerInit (projectState s) :=
  ⟨hinit.2.1, fun i => by simp only [projectState, hinit.2.2 i, PC.project]⟩

private theorem projectState_mk_pc {n : Nat} (s : State n)
    (turn' x' : Option (Fin n)) (y' : Bool) (j : Fin n) (p' : PC) :
    projectState { turn := turn', x := x', y := y', pc := update s.pc j p' } =
      { x := x', y := y', pc := update (projectState s).pc j p'.project } := by
  simp only [projectState, comp_update]

/-- Stuttering `FischerS` steps leave the projected `S` state unchanged. -/
theorem step_project_stutter {n : Nat} {s s' : State n} {j : Fin n} {a : Action}
    (hstep : Step s j a s') (hproj : a.project = none) :
    projectState s = projectState s' := by
  cases hstep with
  | req hpc =>
      simp only [projectState]
      rw [comp_update_of_eq PC.project s.pc j .pollTurn (by rw [hpc]; rfl)]
  | pollTurnEmpty hpc _ =>
      simp only [projectState]
      rw [comp_update_of_eq PC.project s.pc j .writeTurn (by rw [hpc]; rfl)]
  | pollTurnBusy _ _ => rfl
  | writeTurn hpc =>
      simp only [projectState]
      rw [comp_update_of_eq PC.project s.pc j .checkTurn (by rw [hpc]; rfl)]
  | checkTurnFail hpc _ =>
      simp only [projectState]
      rw [comp_update_of_eq PC.project s.pc j .pollTurn (by rw [hpc]; rfl)]
  | clearTurn hpc =>
      simp only [projectState]
      rw [comp_update_of_eq PC.project s.pc j .returning (by rw [hpc]; rfl)]
  | checkTurnOk | writeX | readYFree | readYBusy | setY | checkXOk | checkXFail
  | enter | exit | clearY | ret =>
      cases hproj

/-- Non-stuttering `FischerS` steps simulate exact single atomic steps of `S`. -/
theorem step_project_step {n : Nat} {s s' : State n} {j : Fin n} {a : Action} {ia : InnerAction}
    (hstep : Step s j a s') (hproj : a.project = some ia) :
    InnerStep (projectState s) j ia (projectState s') := by
  cases hstep with
  | checkTurnOk hpc _ =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.req (by simp only [projectState, hpc, PC.project])
  | writeX hpc =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.writeX (by simp only [projectState, hpc, PC.project])
  | readYFree hpc hy =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.readYFree (by simp only [projectState, hpc, PC.project]) hy
  | readYBusy hpc hy =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.readYBusy (by simp only [projectState, hpc, PC.project]) hy
  | setY hpc =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.setY (by simp only [projectState, hpc, PC.project])
  | checkXOk hpc hx =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.checkXOk (by simp only [projectState, hpc, PC.project]) hx
  | checkXFail hpc hx =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.checkXFail (by simp only [projectState, hpc, PC.project]) hx
  | enter hpc =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.enter (by simp only [projectState, hpc, PC.project])
  | exit hpc =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.exit (by simp only [projectState, hpc, PC.project])
  | clearY hpc =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.clearY (by simp only [projectState, hpc, PC.project])
  | ret hpc =>
      cases hproj
      rw [projectState_mk_pc]
      exact InnerStep.ret (by simp only [projectState, hpc, PC.project])
  | req | pollTurnEmpty | pollTurnBusy | writeTurn | checkTurnFail | clearTurn =>
      cases hproj

/-- Finite trace replay theorem: every `FischerS` execution projects to a valid `S` execution. -/
theorem exec_project {n : Nat} {s₁ s₂ : State n} {tr : List (Fin n × Action)}
    (hexec : Exec s₁ tr s₂) :
    InnerExec (projectState s₁) (projectTrace tr) (projectState s₂) :=
  match hexec with
  | .nil s => InnerExec.nil (projectState s)
  | .cons (j := j) (a := a) hstep hrest => by
      have ih := exec_project hrest
      simp only [projectTrace]
      cases hproj : a.project with
      | none =>
          dsimp only
          rw [step_project_stutter hstep hproj]
          exact ih
      | some ia =>
          dsimp only
          exact InnerExec.cons (step_project_step hstep hproj) ih

/-- Every reachable `FischerS` state projects to a reachable `S` state. -/
theorem reachable_project {n : Nat} {s : State n} (hr : Reachable s) :
    InnerReachable (projectState s) := by
  have ⟨s₀, tr, hinit, hexec⟩ := hr
  exact ⟨projectState s₀, projectTrace tr, init_project hinit, exec_project hexec⟩

/-! ### Outer `turn` Ownership Invariant and Combined Safety Invariant -/

/-- Outer-gate invariant: whenever `turn = some i`, process `i` is in a phase `canOwnTurn`. -/
def TurnOwnerInv {n : Nat} (s : State n) : Prop :=
  ∀ i : Fin n, s.turn = some i → (s.pc i).canOwnTurn

theorem turnOwnerInv_init {n : Nat} {s : State n} (hinit : Init s) : TurnOwnerInv s := by
  intro i ht
  rw [hinit.1] at ht
  cases ht

theorem turnOwnerInv_step {n : Nat} {s s' : State n} {k : Fin n} {a : Action}
    (hown : TurnOwnerInv s) (hstep : Step s k a s') : TurnOwnerInv s' := by
  cases hstep with
  | req hpc =>
      intro i ht
      by_cases hik : i = k
      · subst hik
        have hcan := hown i ht
        rw [hpc] at hcan
        exact False.elim hcan
      · simp only [update_ne _ _ _ _ hik]
        exact hown i ht
  | pollTurnEmpty _ hturn =>
      intro i ht
      rw [hturn] at ht
      cases ht
  | pollTurnBusy _ _ => exact hown
  | writeTurn _ =>
      intro i ht
      injection ht with hki
      subst hki
      simp
  | checkTurnOk _ _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | checkTurnFail _ hturn =>
      intro i ht
      by_cases hik : i = k
      · subst hik; exact absurd ht hturn
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | writeX _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | readYFree _ _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | readYBusy _ _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | setY _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | checkXOk _ _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | checkXFail _ _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | enter _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | exit _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | clearY _ =>
      intro i ht
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hown i ht
  | clearTurn _ =>
      intro i ht
      cases ht
  | ret hpc =>
      intro i ht
      by_cases hik : i = k
      · subst hik
        have hcan := hown i ht
        rw [hpc] at hcan
        exact False.elim hcan
      · simp only [update_ne _ _ _ _ hik]
        exact hown i ht

theorem turnOwnerInv_exec {n : Nat} {s₁ s₂ : State n} {tr : List (Fin n × Action)}
    (hown : TurnOwnerInv s₁) (hexec : Exec s₁ tr s₂) : TurnOwnerInv s₂ :=
  match hexec with
  | .nil _ => hown
  | .cons hstep hrest => turnOwnerInv_exec (turnOwnerInv_step hown hstep) hrest

theorem turnOwnerInv_reachable {n : Nat} {s : State n} (hr : Reachable s) : TurnOwnerInv s := by
  have ⟨_, _, hinit, hexec⟩ := hr
  exact turnOwnerInv_exec (turnOwnerInv_init hinit) hexec

/-- Combined inductive safety invariant for `FischerS`: the projected inner safety
invariant together with the outer `turn`-ownership invariant. -/
def Inv {n : Nat} (s : State n) : Prop :=
  InnerInv (projectState s) ∧ TurnOwnerInv s

theorem inv_init {n : Nat} {s : State n} (hinit : Init s) : Inv s :=
  ⟨innerInv_init (init_project hinit), turnOwnerInv_init hinit⟩

theorem inv_step {n : Nat} {s s' : State n} {k : Fin n} {a : Action}
    (hinv : Inv s) (hstep : Step s k a s') : Inv s' := by
  refine ⟨?_, turnOwnerInv_step hinv.2 hstep⟩
  cases hproj : a.project with
  | none =>
      rw [← step_project_stutter hstep hproj]
      exact hinv.1
  | some ia =>
      exact innerInv_step hinv.1 (step_project_step hstep hproj)

theorem inv_reachable {n : Nat} {s : State n} (hr : Reachable s) : Inv s :=
  ⟨innerInv_reachable (reachable_project hr), turnOwnerInv_reachable hr⟩

/-- At most one process can occupy a protected phase (`ready`, `crit`, `clearY`) in `FischerS`. -/
theorem fischerS_atMostOneProtected {n : Nat} {s : State n} (hr : Reachable s)
    {i j : Fin n} (hi : (s.pc i).isProtected) (hj : (s.pc j).isProtected) :
    i = j :=
  inner_atMostOneProtected (reachable_project hr)
    ((PC.project_isProtected_iff (s.pc i)).mpr hi)
    ((PC.project_isProtected_iff (s.pc j)).mpr hj)

/-- Whenever any process is in a protected phase in `FischerS`, `y = true`. -/
theorem fischerS_yTrueOfProtected {n : Nat} {s : State n} (hr : Reachable s)
    {i : Fin n} (hi : (s.pc i).isProtected) :
    s.y = true :=
  (innerInv_reachable (reachable_project hr)).yTrueOfProtected i
    ((PC.project_isProtected_iff (s.pc i)).mpr hi)

/-- While any process is protected in `FischerS`, no poised process (`setY` or `checkX`)
can be the current owner of `x`. -/
theorem fischerS_noPoisedOwnerOfProtected {n : Nat} {s : State n} (hr : Reachable s)
    {i j : Fin n} (hi : (s.pc i).isProtected) (hj : (s.pc j).isPoised) :
    s.x ≠ some j :=
  (innerInv_reachable (reachable_project hr)).noPoisedOwnerOfProtected i j
    ((PC.project_isProtected_iff (s.pc i)).mpr hi)
    ((PC.project_isPoised_iff (s.pc j)).mpr hj)

/-- Timing-independent mutual exclusion for the three-register `FischerS` protocol
for arbitrary `n` (including `0`) and arbitrary initial `x`. -/
theorem fischerS_mutual_exclusion {n : Nat} {s : State n} (hr : Reachable s)
    {i j : Fin n} (hi : s.pc i = .crit) (hj : s.pc j = .crit) :
    i = j :=
  fischerS_atMostOneProtected hr (by rw [hi]; trivial) (by rw [hj]; trivial)

/-! ### Observable Well-Formedness for `FischerS` -/

/-- Every finite execution of `FischerS` produces a valid per-process observable sequence
matching `RegionStep` from start region to end region. -/
theorem exec_validObsSeq {n : Nat} {s₁ s₂ : State n} {tr : List (Fin n × Action)}
    (hexec : Exec s₁ tr s₂) (i : Fin n) :
    ValidObsSeq (s₁.pc i).region (obsTraceOf i tr) (s₂.pc i).region :=
  match hexec with
  | .nil s => ValidObsSeq.nil (s.pc i).region
  | .cons (j := j) (a := a) hstep hrest => by
      have ih := exec_validObsSeq hrest i
      simp only [obsTraceOf]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl]
        cases hobs : a.obsEvent with
        | none =>
            dsimp only
            rw [step_region_internal hstep hobs]
            exact ih
        | some e =>
            dsimp only
            exact ValidObsSeq.cons (step_region_obs hstep hobs) ih
      · rw [ite_eq_right hji]
        rw [← step_pc_ne hstep (Ne.symm hji)]
        exact ih

/-- On any finite prefix of `FischerS` starting from an initial state, every process's
observable sequence is a cyclic `req → enter → exit → ret` prefix from `R`
and matches its final region. -/
theorem exec_wellFormed_from_init {n : Nat} {s₀ s : State n} {tr : List (Fin n × Action)}
    (hinit : Init s₀) (hexec : Exec s₀ tr s) (i : Fin n) :
    ValidObsSeq .R (obsTraceOf i tr) (s.pc i).region ∧
      obsTraceOf i tr = expectedSeq .R (obsTraceOf i tr).length ∧
      (s.pc i).region = advanceRegion .R (obsTraceOf i tr).length := by
  have hvalid : ValidObsSeq .R (obsTraceOf i tr) (s.pc i).region := by
    have h := exec_validObsSeq hexec i
    rw [hinit.2.2 i] at h
    exact h
  have ⟨hseq, hreg⟩ := hvalid.eq_expectedSeq
  exact ⟨hvalid, hseq, hreg⟩

end ProjectionAndSafety

/-! ## Section 5: Continuation-Closed Trap and Two-Process Negative Witness -/

section DeadlockTrap

/-- Continuation-closed trap predicate in `FischerS`:
`y = true` and every process is in a pre-`setY` phase (`rem`, outer gate, `writeX`, or `readY`),
so no process can ever pass `readY`, enter `crit`, or clear `y`. -/
def InTrap {n : Nat} (s : State n) : Prop :=
  s.y = true ∧ ∀ i : Fin n, (s.pc i).isTrapPhase

theorem inTrap_step {n : Nat} {s s' : State n} {k : Fin n} {a : Action}
    (htrap : InTrap s) (hstep : Step s k a s') : InTrap s' := by
  have ⟨hy, hall⟩ := htrap
  have hk := hall k
  cases hstep with
  | req _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | pollTurnEmpty _ _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | pollTurnBusy _ _ => exact ⟨hy, hall⟩
  | writeTurn _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | checkTurnOk _ _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | checkTurnFail _ _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | writeX _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | readYFree _ hyf =>
      rw [hy] at hyf
      cases hyf
  | readYBusy _ _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | setY hpc | checkXOk hpc _ | checkXFail hpc _ | enter hpc | exit hpc
  | clearY hpc | clearTurn hpc | ret hpc =>
      rw [hpc] at hk
      exact False.elim hk

theorem inTrap_exec {n : Nat} {s s' : State n} {tr : List (Fin n × Action)}
    (htrap : InTrap s) (hexec : Exec s tr s') : InTrap s' :=
  match hexec with
  | .nil _ => htrap
  | .cons hstep hrest => inTrap_exec (inTrap_step htrap hstep) hrest

theorem inTrap_retry_step {n : Nat} {s s' : State n} {p k : Fin n} {a : Action}
    (htrap : InTrap s) (hretry : (s.pc p).isInnerRetryPhase)
    (hstep : Step s k a s') : (s'.pc p).isInnerRetryPhase := by
  by_cases hpk : p = k
  · subst hpk
    cases hstep with
    | writeX _ => simp
    | readYFree _ hyf =>
        rw [htrap.1] at hyf
        cases hyf
    | readYBusy _ _ => simp
    | req h | pollTurnEmpty h _ | pollTurnBusy h _ | writeTurn h | checkTurnOk h _
    | checkTurnFail h _ | setY h | checkXOk h _ | checkXFail h _ | enter h | exit h
    | clearY h | clearTurn h | ret h =>
        rw [h] at hretry
        exact False.elim hretry
  · rw [step_pc_ne hstep hpk]
    exact hretry

theorem inTrap_retry_exec {n : Nat} {s s' : State n} {p : Fin n} {tr : List (Fin n × Action)}
    (htrap : InTrap s) (hretry : (s.pc p).isInnerRetryPhase)
    (hexec : Exec s tr s') : (s'.pc p).isInnerRetryPhase :=
  match hexec with
  | .nil _ => hretry
  | .cons hstep hrest =>
      inTrap_retry_exec (inTrap_step htrap hstep) (inTrap_retry_step htrap hretry hstep) hrest

theorem inTrap_no_crit {n : Nat} {s : State n} (htrap : InTrap s) (i : Fin n) :
    s.pc i ≠ .crit := by
  intro hcrit
  have h := htrap.2 i
  rw [hcrit] at h
  exact h

theorem inTrap_no_clearY {n : Nat} {s : State n} (htrap : InTrap s) (i : Fin n) :
    s.pc i ≠ .clearY := by
  intro hclr
  have h := htrap.2 i
  rw [hclr] at h
  exact h

theorem inTrap_no_obs_of_retry {n : Nat} {s s' : State n} {p : Fin n}
    {tr : List (Fin n × Action)}
    (htrap : InTrap s) (hretry : (s.pc p).isInnerRetryPhase)
    (hexec : Exec s tr s') : obsTraceOf p tr = [] :=
  match hexec with
  | .nil _ => rfl
  | .cons (j := j) (a := a) hstep hrest => by
      have ih := inTrap_no_obs_of_retry (inTrap_step htrap hstep)
        (inTrap_retry_step htrap hretry hstep) hrest
      simp only [obsTraceOf]
      by_cases hjp : j = p
      · subst hjp
        rw [ite_eq_left rfl]
        have hsrc : a.srcPC.isInnerRetryPhase := by
          rw [← step_pc_src hstep]
          exact hretry
        have hobs : a.obsEvent = none := by
          cases a <;> simp at hsrc ⊢
        rw [hobs]
        exact ih
      · rw [ite_eq_right hjp]
        exact ih

private theorem Step.of_eq {n : Nat} {s s₁ s₂ : State n} {i : Fin n} {a : Action}
    (h : Step s i a s₁) (heq : s₁ = s₂) : Step s i a s₂ :=
  heq ▸ h

private def twoProcPC {n : Nat} (p0 p1 : Fin n) (c0 c1 : PC) : Fin n → PC :=
  fun i => if i = p0 then c0 else if i = p1 then c1 else .rem

private theorem twoProcPC_left {n : Nat} (p0 p1 : Fin n) (c0 c1 : PC) :
    twoProcPC p0 p1 c0 c1 p0 = c0 := by
  simp [twoProcPC]

private theorem twoProcPC_right {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1) (c0 c1 : PC) :
    twoProcPC p0 p1 c0 c1 p1 = c1 := by
  simp [twoProcPC, hne.symm]

private theorem update_twoProcPC_left {n : Nat} (p0 p1 : Fin n) (c0 c1 c0' : PC) :
    update (twoProcPC p0 p1 c0 c1) p0 c0' = twoProcPC p0 p1 c0' c1 := by
  funext i
  by_cases h0 : i = p0
  · simp only [update, twoProcPC, ite_eq_left h0]
  · simp only [update, twoProcPC, ite_eq_right h0]

private theorem update_twoProcPC_right {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1)
    (c0 c1 c1' : PC) :
    update (twoProcPC p0 p1 c0 c1) p1 c1' = twoProcPC p0 p1 c0 c1' := by
  funext i
  by_cases h1 : i = p1
  · have h0 : i ≠ p0 := fun h => hne (h.symm.trans h1)
    simp only [update, twoProcPC, ite_eq_left h1, ite_eq_right h0]
  · by_cases h0 : i = p0
    · simp only [update, twoProcPC, ite_eq_right h1, ite_eq_left h0]
    · simp only [update, twoProcPC, ite_eq_right h1, ite_eq_right h0]

private theorem twoProcPC_rem {n : Nat} (p0 p1 : Fin n) :
    twoProcPC p0 p1 .rem .rem = fun _ => .rem := by
  funext i
  by_cases h0 : i = p0
  · simp only [twoProcPC, ite_eq_left h0]
  · by_cases h1 : i = p1
    · simp only [twoProcPC, ite_eq_right h0, ite_eq_left h1]
    · simp only [twoProcPC, ite_eq_right h0, ite_eq_right h1]

/-- The reachable trap state for any two distinct participants `p0 ≠ p1`:
`turn = some p1`, `x = some p0`, `y = true`, `p0` at `readY`, `p1` at `writeX`,
and all other processes (if any) in `rem`. -/
def trapState {n : Nat} (p0 p1 : Fin n) : State n where
  turn := some p1
  x := some p0
  y := true
  pc := twoProcPC p0 p1 .readY .writeX

/-- Explicit 17-step trace from an initial state to `trapState p0 p1`. -/
def trapTrace {n : Nat} (p0 p1 : Fin n) : List (Fin n × Action) :=
  [ (p0, .req), (p1, .req),
    (p0, .pollTurnEmpty), (p1, .pollTurnEmpty),
    (p0, .writeTurn), (p0, .checkTurnOk),
    (p1, .writeTurn), (p1, .checkTurnOk),
    (p0, .writeX), (p1, .writeX),
    (p0, .readYFree), (p1, .readYFree),
    (p0, .setY), (p1, .setY),
    (p0, .checkXFail), (p0, .writeX), (p1, .checkXFail) ]

theorem exec_to_trapState {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1)
    (x0 : Option (Fin n)) :
    Exec (State.initWith n x0) (trapTrace p0 p1) (trapState p0 p1) := by
  let s0  : State n := { turn := none,      x := x0,        y := false, pc := twoProcPC p0 p1 .rem       .rem }
  let s1  : State n := { turn := none,      x := x0,        y := false, pc := twoProcPC p0 p1 .pollTurn  .rem }
  let s2  : State n := { turn := none,      x := x0,        y := false, pc := twoProcPC p0 p1 .pollTurn  .pollTurn }
  let s3  : State n := { turn := none,      x := x0,        y := false, pc := twoProcPC p0 p1 .writeTurn .pollTurn }
  let s4  : State n := { turn := none,      x := x0,        y := false, pc := twoProcPC p0 p1 .writeTurn .writeTurn }
  let s5  : State n := { turn := some p0,   x := x0,        y := false, pc := twoProcPC p0 p1 .checkTurn .writeTurn }
  let s6  : State n := { turn := some p0,   x := x0,        y := false, pc := twoProcPC p0 p1 .writeX    .writeTurn }
  let s7  : State n := { turn := some p1,   x := x0,        y := false, pc := twoProcPC p0 p1 .writeX    .checkTurn }
  let s8  : State n := { turn := some p1,   x := x0,        y := false, pc := twoProcPC p0 p1 .writeX    .writeX }
  let s9  : State n := { turn := some p1,   x := some p0,   y := false, pc := twoProcPC p0 p1 .readY     .writeX }
  let s10 : State n := { turn := some p1,   x := some p1,   y := false, pc := twoProcPC p0 p1 .readY     .readY }
  let s11 : State n := { turn := some p1,   x := some p1,   y := false, pc := twoProcPC p0 p1 .setY      .readY }
  let s12 : State n := { turn := some p1,   x := some p1,   y := false, pc := twoProcPC p0 p1 .setY      .setY }
  let s13 : State n := { turn := some p1,   x := some p1,   y := true,  pc := twoProcPC p0 p1 .checkX    .setY }
  let s14 : State n := { turn := some p1,   x := some p1,   y := true,  pc := twoProcPC p0 p1 .checkX    .checkX }
  let s15 : State n := { turn := some p1,   x := some p1,   y := true,  pc := twoProcPC p0 p1 .writeX    .checkX }
  let s16 : State n := { turn := some p1,   x := some p0,   y := true,  pc := twoProcPC p0 p1 .readY     .checkX }
  let s17 : State n := trapState p0 p1
  have hs0 : State.initWith n x0 = s0 := by
    simp only [State.initWith, s0, twoProcPC_rem]
  have h1 : Step s0 p0 .req s1 :=
    (Step.req (s := s0) (i := p0) (twoProcPC_left p0 p1 .rem .rem)).of_eq
      (by dsimp only [s0, s1]; rw [update_twoProcPC_left])
  have h2 : Step s1 p1 .req s2 :=
    (Step.req (s := s1) (i := p1) (twoProcPC_right hne .pollTurn .rem)).of_eq
      (by dsimp only [s1, s2]; rw [update_twoProcPC_right hne])
  have h3 : Step s2 p0 .pollTurnEmpty s3 :=
    (Step.pollTurnEmpty (s := s2) (i := p0) (twoProcPC_left p0 p1 .pollTurn .pollTurn) rfl).of_eq
      (by dsimp only [s2, s3]; rw [update_twoProcPC_left])
  have h4 : Step s3 p1 .pollTurnEmpty s4 :=
    (Step.pollTurnEmpty (s := s3) (i := p1) (twoProcPC_right hne .writeTurn .pollTurn) rfl).of_eq
      (by dsimp only [s3, s4]; rw [update_twoProcPC_right hne])
  have h5 : Step s4 p0 .writeTurn s5 :=
    (Step.writeTurn (s := s4) (i := p0) (twoProcPC_left p0 p1 .writeTurn .writeTurn)).of_eq
      (by dsimp only [s4, s5]; rw [update_twoProcPC_left])
  have h6 : Step s5 p0 .checkTurnOk s6 :=
    (Step.checkTurnOk (s := s5) (i := p0) (twoProcPC_left p0 p1 .checkTurn .writeTurn) rfl).of_eq
      (by dsimp only [s5, s6]; rw [update_twoProcPC_left])
  have h7 : Step s6 p1 .writeTurn s7 :=
    (Step.writeTurn (s := s6) (i := p1) (twoProcPC_right hne .writeX .writeTurn)).of_eq
      (by dsimp only [s6, s7]; rw [update_twoProcPC_right hne])
  have h8 : Step s7 p1 .checkTurnOk s8 :=
    (Step.checkTurnOk (s := s7) (i := p1) (twoProcPC_right hne .writeX .checkTurn) rfl).of_eq
      (by dsimp only [s7, s8]; rw [update_twoProcPC_right hne])
  have h9 : Step s8 p0 .writeX s9 :=
    (Step.writeX (s := s8) (i := p0) (twoProcPC_left p0 p1 .writeX .writeX)).of_eq
      (by dsimp only [s8, s9]; rw [update_twoProcPC_left])
  have h10 : Step s9 p1 .writeX s10 :=
    (Step.writeX (s := s9) (i := p1) (twoProcPC_right hne .readY .writeX)).of_eq
      (by dsimp only [s9, s10]; rw [update_twoProcPC_right hne])
  have h11 : Step s10 p0 .readYFree s11 :=
    (Step.readYFree (s := s10) (i := p0) (twoProcPC_left p0 p1 .readY .readY) rfl).of_eq
      (by dsimp only [s10, s11]; rw [update_twoProcPC_left])
  have h12 : Step s11 p1 .readYFree s12 :=
    (Step.readYFree (s := s11) (i := p1) (twoProcPC_right hne .setY .readY) rfl).of_eq
      (by dsimp only [s11, s12]; rw [update_twoProcPC_right hne])
  have h13 : Step s12 p0 .setY s13 :=
    (Step.setY (s := s12) (i := p0) (twoProcPC_left p0 p1 .setY .setY)).of_eq
      (by dsimp only [s12, s13]; rw [update_twoProcPC_left])
  have h14 : Step s13 p1 .setY s14 :=
    (Step.setY (s := s13) (i := p1) (twoProcPC_right hne .checkX .setY)).of_eq
      (by dsimp only [s13, s14]; rw [update_twoProcPC_right hne])
  have h15 : Step s14 p0 .checkXFail s15 :=
    (Step.checkXFail (s := s14) (i := p0) (twoProcPC_left p0 p1 .checkX .checkX)
      (fun h => hne (Option.some.inj h).symm)).of_eq
      (by dsimp only [s14, s15]; rw [update_twoProcPC_left])
  have h16 : Step s15 p0 .writeX s16 :=
    (Step.writeX (s := s15) (i := p0) (twoProcPC_left p0 p1 .writeX .checkX)).of_eq
      (by dsimp only [s15, s16]; rw [update_twoProcPC_left])
  have h17 : Step s16 p1 .checkXFail s17 :=
    (Step.checkXFail (s := s16) (i := p1) (twoProcPC_right hne .readY .checkX)
      (fun h => hne (Option.some.inj h))).of_eq
      (by dsimp only [s16, s17, trapState]; rw [update_twoProcPC_right hne])
  rw [hs0]
  exact
    Exec.cons h1 (Exec.cons h2 (Exec.cons h3 (Exec.cons h4
      (Exec.cons h5 (Exec.cons h6 (Exec.cons h7 (Exec.cons h8
        (Exec.cons h9 (Exec.cons h10 (Exec.cons h11 (Exec.cons h12
          (Exec.cons h13 (Exec.cons h14 (Exec.cons h15 (Exec.cons h16
            (Exec.cons h17 (Exec.nil s17)))))))))))))))))

theorem trapState_inTrap {n : Nat} (p0 p1 : Fin n) : InTrap (trapState p0 p1) := by
  refine ⟨rfl, fun i => ?_⟩
  dsimp only [trapState, twoProcPC]
  by_cases h0 : i = p0
  · rw [ite_eq_left h0]; trivial
  · rw [ite_eq_right h0]
    by_cases h1 : i = p1
    · rw [ite_eq_left h1]; trivial
    · rw [ite_eq_right h1]; trivial

/-- General negative witness for `FischerS` with any two distinct participants `p0 ≠ p1`
and any initial `x0`: `trapState p0 p1` is reachable from `State.initWith n x0`, both
participants are trying (with enabled internal retry steps), and along every finite
continuation `y` stays `true`, both participants stay trying with no further observable
events, nobody can enter critical, and nobody can reset `y`. -/
theorem deadlock_trap_witness {n : Nat} {p0 p1 : Fin n} (hne : p0 ≠ p1)
    (x0 : Option (Fin n)) :
    Reachable (trapState p0 p1) ∧
      InTrap (trapState p0 p1) ∧
      (∀ (tr : List (Fin n × Action)) (s' : State n),
        Exec (trapState p0 p1) tr s' →
          InTrap s' ∧
            s'.y = true ∧
            (s'.pc p0).isTrying ∧
            (s'.pc p1).isTrying ∧
            (∀ i : Fin n, s'.pc i ≠ .crit) ∧
            (∀ i : Fin n, s'.pc i ≠ .clearY) ∧
            obsTraceOf p0 tr = [] ∧
            obsTraceOf p1 tr = []) := by
  have hreach : Reachable (trapState p0 p1) :=
    ⟨State.initWith n x0, trapTrace p0 p1, State.initWith_isInit n x0, exec_to_trapState hne x0⟩
  have htrap : InTrap (trapState p0 p1) := trapState_inTrap p0 p1
  have hr0 : ((trapState p0 p1).pc p0).isInnerRetryPhase := by
    dsimp only [trapState]
    rw [twoProcPC_left]
    trivial
  have hr1 : ((trapState p0 p1).pc p1).isInnerRetryPhase := by
    dsimp only [trapState]
    rw [twoProcPC_right hne]
    trivial
  refine ⟨hreach, htrap, fun tr s' hexec => ?_⟩
  have htrap' := inTrap_exec htrap hexec
  have hr0' := inTrap_retry_exec htrap hr0 hexec
  have hr1' := inTrap_retry_exec htrap hr1 hexec
  exact
    ⟨htrap',
     htrap'.1,
     PC.isTrying_of_isInnerRetryPhase hr0',
     PC.isTrying_of_isInnerRetryPhase hr1',
     inTrap_no_crit htrap',
     inTrap_no_clearY htrap',
     inTrap_no_obs_of_retry htrap hr0 hexec,
     inTrap_no_obs_of_retry htrap hr1 hexec⟩

/-- Process `0` in the two-process instance `n = 2`. -/
def proc0 : Fin 2 := ⟨0, by decide⟩

/-- Process `1` in the two-process instance `n = 2`. -/
def proc1 : Fin 2 := ⟨1, by decide⟩

theorem proc0_ne_proc1 : proc0 ≠ proc1 := by
  intro h
  have hv : (0 : Nat) = 1 := congrArg Fin.val h
  cases hv

/-- Named two-process negative witness for `FischerS` (`n = 2`, arbitrary initial `x0`). -/
theorem twoProcess_deadlock_trap_witness (x0 : Option (Fin 2)) :
    Reachable (trapState proc0 proc1) ∧
      InTrap (trapState proc0 proc1) ∧
      (∀ (tr : List (Fin 2 × Action)) (s' : State 2),
        Exec (trapState proc0 proc1) tr s' →
          InTrap s' ∧
            s'.y = true ∧
            (s'.pc proc0).isTrying ∧
            (s'.pc proc1).isTrying ∧
            (∀ i : Fin 2, s'.pc i ≠ .crit) ∧
            (∀ i : Fin 2, s'.pc i ≠ .clearY) ∧
            obsTraceOf proc0 tr = [] ∧
            obsTraceOf proc1 tr = []) :=
  deadlock_trap_witness proc0_ne_proc1 x0

/-- Continuation-closed trap predicate for standalone inner protocol `S`. -/
def InnerInTrap {n : Nat} (s : InnerState n) : Prop :=
  s.y = true ∧ ∀ i : Fin n, (s.pc i).isTrapPhase

theorem innerInTrap_step {n : Nat} {s s' : InnerState n} {k : Fin n} {a : InnerAction}
    (htrap : InnerInTrap s) (hstep : InnerStep s k a s') : InnerInTrap s' := by
  have ⟨hy, hall⟩ := htrap
  have hk := hall k
  cases hstep with
  | req _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | writeX _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | readYFree _ hyf =>
      rw [hy] at hyf
      cases hyf
  | readYBusy _ _ =>
      refine ⟨hy, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · simp only [update_ne _ _ _ _ hik]; exact hall i
  | setY hpc | checkXOk hpc _ | checkXFail hpc _ | enter hpc | exit hpc
  | clearY hpc | ret hpc =>
      rw [hpc] at hk
      exact False.elim hk

theorem innerInTrap_exec {n : Nat} {s s' : InnerState n} {tr : List (Fin n × InnerAction)}
    (htrap : InnerInTrap s) (hexec : InnerExec s tr s') : InnerInTrap s' :=
  match hexec with
  | .nil _ => htrap
  | .cons hstep hrest => innerInTrap_exec (innerInTrap_step htrap hstep) hrest

theorem innerInTrap_retry_step {n : Nat} {s s' : InnerState n} {p k : Fin n} {a : InnerAction}
    (htrap : InnerInTrap s) (hretry : (s.pc p).isInnerRetryPhase)
    (hstep : InnerStep s k a s') : (s'.pc p).isInnerRetryPhase := by
  by_cases hpk : p = k
  · subst hpk
    cases hstep with
    | writeX _ => simp
    | readYFree _ hyf =>
        rw [htrap.1] at hyf
        cases hyf
    | readYBusy _ _ => simp
    | req h | setY h | checkXOk h _ | checkXFail h _ | enter h | exit h | clearY h | ret h =>
        rw [h] at hretry
        exact False.elim hretry
  · rw [innerStep_pc_ne hstep hpk]
    exact hretry

theorem innerInTrap_retry_exec {n : Nat} {s s' : InnerState n} {p : Fin n}
    {tr : List (Fin n × InnerAction)}
    (htrap : InnerInTrap s) (hretry : (s.pc p).isInnerRetryPhase)
    (hexec : InnerExec s tr s') : (s'.pc p).isInnerRetryPhase :=
  match hexec with
  | .nil _ => hretry
  | .cons hstep hrest =>
      innerInTrap_retry_exec (innerInTrap_step htrap hstep)
        (innerInTrap_retry_step htrap hretry hstep) hrest

theorem innerInTrap_no_crit {n : Nat} {s : InnerState n} (htrap : InnerInTrap s) (i : Fin n) :
    s.pc i ≠ .crit := by
  intro hcrit
  have h := htrap.2 i
  rw [hcrit] at h
  exact h

theorem innerInTrap_no_clearY {n : Nat} {s : InnerState n} (htrap : InnerInTrap s) (i : Fin n) :
    s.pc i ≠ .clearY := by
  intro hclr
  have h := htrap.2 i
  rw [hclr] at h
  exact h

theorem innerInTrap_no_obs_of_retry {n : Nat} {s s' : InnerState n} {p : Fin n}
    {tr : List (Fin n × InnerAction)}
    (htrap : InnerInTrap s) (hretry : (s.pc p).isInnerRetryPhase)
    (hexec : InnerExec s tr s') : innerObsTraceOf p tr = [] :=
  match hexec with
  | .nil _ => rfl
  | .cons (j := j) (a := a) hstep hrest => by
      have ih := innerInTrap_no_obs_of_retry (innerInTrap_step htrap hstep)
        (innerInTrap_retry_step htrap hretry hstep) hrest
      simp only [innerObsTraceOf]
      by_cases hjp : j = p
      · subst hjp
        rw [ite_eq_left rfl]
        have hsrc : a.srcPC.isInnerRetryPhase := by
          rw [← innerStep_pc_src hstep]
          exact hretry
        have hobs : a.obsEvent = none := by
          cases a <;> simp at hsrc ⊢
        rw [hobs]
        exact ih
      · rw [ite_eq_right hjp]
        exact ih

/-- Analogous two-process continuation-closed trap witness for standalone inner protocol `S`,
obtained directly by projecting the `FischerS` trap witness onto `S`. -/
theorem inner_twoProcess_deadlock_trap_witness (x0 : Option (Fin 2)) :
    InnerReachable (projectState (trapState proc0 proc1)) ∧
      InnerInTrap (projectState (trapState proc0 proc1)) ∧
      (∀ (tr : List (Fin 2 × InnerAction)) (s' : InnerState 2),
        InnerExec (projectState (trapState proc0 proc1)) tr s' →
          InnerInTrap s' ∧
            s'.y = true ∧
            (s'.pc proc0).isTrying ∧
            (s'.pc proc1).isTrying ∧
            (∀ i : Fin 2, s'.pc i ≠ .crit) ∧
            (∀ i : Fin 2, s'.pc i ≠ .clearY) ∧
            innerObsTraceOf proc0 tr = [] ∧
            innerObsTraceOf proc1 tr = []) := by
  have ⟨hreach, htrap, _⟩ := twoProcess_deadlock_trap_witness x0
  have hreach' : InnerReachable (projectState (trapState proc0 proc1)) :=
    reachable_project hreach
  have htrap' : InnerInTrap (projectState (trapState proc0 proc1)) :=
    ⟨htrap.1, fun i => (PC.project_isTrapPhase_iff _).mpr (htrap.2 i)⟩
  have hr0 : ((projectState (trapState proc0 proc1)).pc proc0).isInnerRetryPhase := by
    simp only [projectState, trapState, twoProcPC_left, PC.project, InnerPC.isInnerRetryPhase]
  have hr1 : ((projectState (trapState proc0 proc1)).pc proc1).isInnerRetryPhase := by
    simp only [projectState, trapState, twoProcPC_right proc0_ne_proc1,
      PC.project, InnerPC.isInnerRetryPhase]
  refine ⟨hreach', htrap', fun tr s' hexec => ?_⟩
  have htrap'' := innerInTrap_exec htrap' hexec
  have hr0' := innerInTrap_retry_exec htrap' hr0 hexec
  have hr1' := innerInTrap_retry_exec htrap' hr1 hexec
  exact
    ⟨htrap'',
     htrap''.1,
     InnerPC.isTrying_of_isInnerRetryPhase hr0',
     InnerPC.isTrying_of_isInnerRetryPhase hr1',
     innerInTrap_no_crit htrap'',
     innerInTrap_no_clearY htrap'',
     innerInTrap_no_obs_of_retry htrap' hr0 hexec,
     innerInTrap_no_obs_of_retry htrap' hr1 hexec⟩

end DeadlockTrap

end DistributedAlgorithms.SharedMemory.FischerS

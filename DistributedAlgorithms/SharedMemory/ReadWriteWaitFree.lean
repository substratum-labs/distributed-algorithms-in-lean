import DistributedAlgorithms.SharedMemory.StoppingSchedule

namespace DistributedAlgorithms.SharedMemory.ReadWriteWaitFree

universe u v w

/-!
# Wait-Free Binary Agreement Impossibility for Atomic Read/Write Registers

Formalization of Lynch, *Distributed Algorithms* (1996), §12.2.1–12.2.4, pp. 376–383:
Lemmas 12.2–12.5 and Theorem 12.6, showing that no wait-free binary agreement algorithm
exists for `n ≥ 2` asynchronous processes communicating via atomic read/write registers.
-/

/-! ## Elementary Helpers -/

private theorem update_apply_eq {α : Type u} {β : Type v} [DecidableEq α]
    (f : α → β) (a : α) (v : β) :
    Function.update f a v a = v := by
  simp

private theorem update_apply_ne {α : Type u} {β : Type v} [DecidableEq α]
    (f : α → β) (a b : α) (v : β) (h : b ≠ a) :
    Function.update f a v b = f b := by
  simp [h]

private theorem update_comm_ne {α : Type u} {β : Type v} [DecidableEq α]
    (f : α → β) (a b : α) (u v : β) (h : a ≠ b) :
    Function.update (Function.update f a u) b v =
      Function.update (Function.update f b v) a u := by
  funext x
  by_cases hxb : x = b
  · subst hxb
    rw [update_apply_eq, update_apply_ne _ _ _ _ (Ne.symm h), update_apply_eq]
  · by_cases hxa : x = a
    · subst hxa
      rw [update_apply_ne _ _ _ _ h, update_apply_eq, update_apply_eq]
    · rw [update_apply_ne _ _ _ _ hxb, update_apply_ne _ _ _ _ hxa,
          update_apply_ne _ _ _ _ hxa, update_apply_ne _ _ _ _ hxb]

private theorem update_overwrite {α : Type u} {β : Type v} [DecidableEq α]
    (f : α → β) (a : α) (u v : β) :
    Function.update (Function.update f a u) a v =
      Function.update f a v := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    rw [update_apply_eq, update_apply_eq]
  · rw [update_apply_ne _ _ _ _ hxa, update_apply_ne _ _ _ _ hxa,
        update_apply_ne _ _ _ _ hxa]

private theorem list_take_succ {α : Type u} :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length),
      l.take k ++ [l[k]'hk] = l.take (k + 1)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: l, k + 1, hk => by
      change a :: (l.take k ++ [l[k]'(Nat.lt_of_succ_lt_succ hk)]) = a :: l.take (k + 1)
      rw [list_take_succ l k (Nat.lt_of_succ_lt_succ hk)]

private theorem list_take_length {α : Type u} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | a :: l => by
      change a :: l.take l.length = a :: l
      rw [list_take_length l]

private theorem list_replicate_append_singleton {α : Type u} (x : α) :
    ∀ m : ℕ, List.replicate m x ++ [x] = List.replicate (m + 1) x
  | 0 => rfl
  | m + 1 => by
      change x :: (List.replicate m x ++ [x]) = x :: List.replicate (m + 1) x
      rw [list_replicate_append_singleton x m]

private theorem eq_of_mem_replicate {α : Type u} {x y : α} :
    ∀ {m : ℕ}, y ∈ List.replicate m x → y = x
  | 0, h => by simp at h
  | m + 1, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · rfl
      · exact eq_of_mem_replicate hmem

private def iterNat {α : Type u} (x₀ : α) (f : α → α) : ℕ → α
  | 0 => x₀
  | t + 1 => f (iterNat x₀ f t)

private def boundUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (boundUpTo f m) (f m)

private theorem le_boundUpTo (f : ℕ → ℕ) :
    ∀ (m k : ℕ), k < m → f k ≤ boundUpTo f m
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
      by_cases hkm : k = m
      · subst hkm
        exact Nat.le_max_right _ _
      · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
        exact Nat.le_trans (le_boundUpTo f m k hlt) (Nat.le_max_left _ _)

private theorem exists_transition {Q : ℕ → Prop} :
    ∀ m : ℕ, Q 0 → ¬ Q m → ∃ k : ℕ, k < m ∧ Q k ∧ ¬ Q (k + 1)
  | 0, h0, hnot => False.elim (hnot h0)
  | m + 1, h0, hnot => by
      by_cases hm : Q m
      · exact ⟨m, Nat.lt_succ_self m, hm, hnot⟩
      · obtain ⟨k, hkm, hqk, hqnext⟩ := exists_transition m h0 hm
        exact ⟨k, Nat.lt_succ_of_lt hkm, hqk, hqnext⟩

private def otherActor {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : { j : Fin n // j ≠ i } :=
  if h0 : i.val = 0 then
    ⟨⟨1, hn⟩, by
      intro heq
      have hval : 1 = i.val := congrArg Fin.val heq
      rw [h0] at hval
      exact Nat.one_ne_zero hval⟩
  else
    ⟨⟨0, Nat.le_of_succ_le hn⟩, by
      intro heq
      exact h0 (congrArg Fin.val heq).symm⟩

/-! ## Operational Model of Atomic Read/Write Register Programs -/

/--
Next-operation request chosen deterministically by an actor from its local state alone.

Notice the strict read/write separation (excluding read-modify-write primitives):
- `read addr next` inspects only cell `addr` and updates only the actor's local state.
- `write addr val next` updates cell `addr` to a locally chosen `val` and transitions to a
  locally chosen `next` without observing any cell value.
- `decide val next` emits a binary decision and updates only the actor's local state.
- `noop next` performs a local transition or padding noop without touching the heap.
-/
inductive Op (Addr : Type u) (Val : Type v) (State : Type w) (Input : Type := Bool) where
  | read (addr : Addr) (next : Val → State)
  | write (addr : Addr) (val : Val) (next : State)
  | decide (val : Input) (next : State)
  | noop (next : State)

/-- Concrete read/write discriminator: `true` iff the operation mutates a register cell. -/
def Op.isWrite {Input : Type} {Addr : Type u} {Val : Type v} {State : Type w} :
    Op Addr Val State Input → Bool
  | .write _ _ _ => true
  | _ => false

def Op.decision? {Input : Type} {Addr : Type u} {Val : Type v} {State : Type w} :
    Op Addr Val State Input → Option Input
  | .decide b _ => some b
  | _ => none

/--
A deterministic shared-memory program for `n` actors (`Fin n`) operating over
atomic read/write registers indexed by `Addr` holding values of type `Val`.
Each actor initializes solely from its own input, the starting heap is fixed and
independent of inputs, and each step operation depends solely on the actor and its own
local state.
-/
structure Program (n : ℕ) (Addr : Type u) (Val : Type v) (State : Type w) (Input : Type := Bool) where
  initState : Fin n → Input → State
  initHeap : Addr → Val
  stepOp : Fin n → State → Op Addr Val State Input

/-- Global machine configuration: per-process local states and shared register heap. -/
structure Config (n : ℕ) (Addr : Type u) (Val : Type v) (State : Type w) where
  locals : Fin n → State
  heap : Addr → Val

theorem Config.ext {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    {c₁ c₂ : Config n Addr Val State}
    (hlocals : c₁.locals = c₂.locals) (hheap : c₁.heap = c₂.heap) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  cases hlocals
  cases hheap
  rfl

/-- Realized step events, distinct from pending `Op` requests. -/
inductive Event (n : ℕ) (Addr : Type u) (Val : Type v) (Input : Type := Bool) where
  | read (actor : Fin n) (addr : Addr) (val : Val)
  | write (actor : Fin n) (addr : Addr) (val : Val)
  | decide (actor : Fin n) (val : Input)
  | noop (actor : Fin n)

def Event.actor {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} :
    Event n Addr Val Input → Fin n
  | .read i _ _ => i
  | .write i _ _ => i
  | .decide i _ => i
  | .noop i => i

def Event.decisionVal? {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} :
    Event n Addr Val Input → Option Input
  | .decide _ b => some b
  | _ => none

def Event.decisionOf? {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} (i : Fin n) :
    Event n Addr Val Input → Option Input
  | .decide j b => if j = i then some b else none
  | _ => none

theorem Event.decisionVal?_of_decisionOf? {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v}
    {e : Event n Addr Val Input} {i : Fin n} {b : Input}
    (h : e.decisionOf? i = some b) :
    e.decisionVal? = some b := by
  cases e with
  | read _ _ _ => cases h
  | write _ _ _ => cases h
  | noop _ => cases h
  | decide j v =>
      simp only [Event.decisionOf?] at h
      by_cases hji : j = i
      · rw [ite_eq_left hji] at h
        exact h
      · rw [ite_eq_right hji] at h
        cases h

theorem Event.decisionOf?_eq_some_iff {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v}
    (e : Event n Addr Val Input) (i : Fin n) (b : Input) :
    e.decisionOf? i = some b ↔ e = .decide i b := by
  cases e with
  | read _ _ _ => constructor <;> (intro h; cases h)
  | write _ _ _ => constructor <;> (intro h; cases h)
  | noop _ => constructor <;> (intro h; cases h)
  | decide j v =>
      constructor
      · intro h
        simp only [Event.decisionOf?] at h
        by_cases hji : j = i
        · rw [ite_eq_left hji] at h
          cases h
          subst hji
          rfl
        · rw [ite_eq_right hji] at h
          cases h
      · intro h
        cases h
        simp [Event.decisionOf?]

theorem Event.decisionVal?_eq_some_iff {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v}
    (e : Event n Addr Val Input) (b : Input) :
    e.decisionVal? = some b ↔ ∃ i : Fin n, e = .decide i b := by
  cases e with
  | read _ _ _ =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
  | write _ _ _ =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
  | noop _ =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
  | decide i v =>
      constructor
      · intro h
        cases h
        exact ⟨i, rfl⟩
      · rintro ⟨j, h⟩
        cases h
        rfl

/-! ## Step Semantics, List Runner, and Infinite Schedules -/

/-- Initial configuration determined by all actors' inputs and the fixed starting heap. -/
def Program.initConfig {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) :
    Config n Addr Val State :=
  { locals := fun i => P.initState i (inputs i)
    heap := P.initHeap }

/-- Configuration transition when actor `i` takes a single atomic step from `cfg`. -/
def Program.stepConfig {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) (i : Fin n) :
    Config n Addr Val State :=
  match P.stepOp i (cfg.locals i) with
  | .read addr next =>
      { locals := Function.update cfg.locals i (next (cfg.heap addr))
        heap := cfg.heap }
  | .write addr val next =>
      { locals := Function.update cfg.locals i next
        heap := Function.update cfg.heap addr val }
  | .decide _ next =>
      { locals := Function.update cfg.locals i next
        heap := cfg.heap }
  | .noop next =>
      { locals := Function.update cfg.locals i next
        heap := cfg.heap }

/-- Realized event produced when actor `i` executes from `cfg`. -/
def Program.stepEvent {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) (i : Fin n) :
    Event n Addr Val Input :=
  match P.stepOp i (cfg.locals i) with
  | .read addr _ => .read i addr (cfg.heap addr)
  | .write addr val _ => .write i addr val
  | .decide b _ => .decide i b
  | .noop _ => .noop i

/-- Observable decision value (if any) emitted when actor `i` executes from `cfg`. -/
def Program.stepDecision {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) (i : Fin n) :
    Option Input :=
  (P.stepEvent cfg i).decisionVal?

theorem Program.stepEvent_actor {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) (i : Fin n) :
    (P.stepEvent cfg i).actor = i := by
  unfold Program.stepEvent
  cases P.stepOp i (cfg.locals i) <;> rfl

theorem Program.stepDecision_eq_op_decision {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) (i : Fin n) :
    P.stepDecision cfg i = (P.stepOp i (cfg.locals i)).decision? := by
  unfold Program.stepDecision Program.stepEvent
  cases P.stepOp i (cfg.locals i) <;> rfl

theorem Program.stepConfig_of_write {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (c : Config n Addr Val State) (i : Fin n)
    {a : Addr} {v : Val} {next : State}
    (h : P.stepOp i (c.locals i) = .write a v next) :
    P.stepConfig c i =
      { locals := Function.update c.locals i next
        heap := Function.update c.heap a v } := by
  unfold Program.stepConfig
  rw [h]

theorem Program.stepEvent_of_write {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (P : Program n Addr Val State Input) (c : Config n Addr Val State) (i : Fin n)
    {a : Addr} {v : Val} {next : State}
    (h : P.stepOp i (c.locals i) = .write a v next) :
    P.stepEvent c i = .write i a v := by
  unfold Program.stepEvent
  rw [h]

/-- Execute a finite list of scheduled actor steps, returning the final configuration. -/
def Program.runConfig {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) :
    List (Fin n) → Config n Addr Val State
  | [] => cfg
  | i :: rest => P.runConfig (P.stepConfig cfg i) rest

/-- Execute a finite list of scheduled actor steps, recording the realized event list. -/
def Program.runEvents {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) :
    List (Fin n) → List (Event n Addr Val Input)
  | [] => []
  | i :: rest => P.stepEvent cfg i :: P.runEvents (P.stepConfig cfg i) rest

theorem Program.runConfig_singleton {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) (i : Fin n) :
    P.runConfig cfg [i] = P.stepConfig cfg i := rfl

theorem Program.runEvents_singleton {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (cfg : Config n Addr Val State) (i : Fin n) :
    P.runEvents cfg [i] = [P.stepEvent cfg i] := rfl

theorem Program.runConfig_append {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) :
    ∀ (cfg : Config n Addr Val State) (π₁ π₂ : List (Fin n)),
      P.runConfig cfg (π₁ ++ π₂) = P.runConfig (P.runConfig cfg π₁) π₂
  | _, [], _ => rfl
  | cfg, i :: rest, π₂ => P.runConfig_append (P.stepConfig cfg i) rest π₂

theorem Program.runEvents_append {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) :
    ∀ (cfg : Config n Addr Val State) (π₁ π₂ : List (Fin n)),
      P.runEvents cfg (π₁ ++ π₂) =
        P.runEvents cfg π₁ ++ P.runEvents (P.runConfig cfg π₁) π₂
  | _, [], _ => rfl
  | cfg, i :: rest, π₂ => by
      change P.stepEvent cfg i :: P.runEvents (P.stepConfig cfg i) (rest ++ π₂) =
        P.stepEvent cfg i :: (P.runEvents (P.stepConfig cfg i) rest ++
          P.runEvents (P.runConfig (P.stepConfig cfg i) rest) π₂)
      rw [P.runEvents_append (P.stepConfig cfg i) rest π₂]

/-- `ℕ`-indexed infinite schedule of actors after all inputs have been provided. -/
abbrev Schedule (n : ℕ) := ℕ → Fin n

/-- Finite prefix of length `t` extracted from an infinite schedule `σ`. -/
def Schedule.take {n : ℕ} (σ : Schedule n) : ℕ → List (Fin n)
  | 0 => []
  | t + 1 => Schedule.take σ t ++ [σ t]

/-- Constant schedule repeatedly scheduling a single actor `i`. -/
def Schedule.const {n : ℕ} (i : Fin n) : Schedule n := fun _ => i

/-- Prepend a finite actor list `π` in front of an infinite schedule `σ`. -/
def Schedule.prepend {n : ℕ} (π : List (Fin n)) (σ : Schedule n) : Schedule n :=
  fun t =>
    if h : t < π.length then
      π[t]'h
    else
      σ (t - π.length)

theorem Schedule.take_length {n : ℕ} (σ : Schedule n) :
    ∀ t : ℕ, (Schedule.take σ t).length = t
  | 0 => rfl
  | t + 1 => by
      change (Schedule.take σ t ++ [σ t]).length = t + 1
      rw [List.length_append, Schedule.take_length σ t]
      rfl

theorem Schedule.take_const {n : ℕ} (i : Fin n) :
    ∀ m : ℕ, Schedule.take (Schedule.const i) m = List.replicate m i
  | 0 => rfl
  | m + 1 => by
      change Schedule.take (Schedule.const i) m ++ [i] = List.replicate (m + 1) i
      rw [Schedule.take_const i m]
      exact list_replicate_append_singleton i m

theorem Schedule.take_prepend_le {n : ℕ} (π : List (Fin n)) (σ : Schedule n) :
    ∀ k : ℕ, k ≤ π.length → Schedule.take (Schedule.prepend π σ) k = π.take k
  | 0, _ => rfl
  | k + 1, hk => by
      have hlt : k < π.length := hk
      have hle : k ≤ π.length := Nat.le_of_succ_le hk
      change Schedule.take (Schedule.prepend π σ) k ++ [Schedule.prepend π σ k] = π.take (k + 1)
      rw [Schedule.take_prepend_le π σ k hle]
      have hget : Schedule.prepend π σ k = π[k]'hlt := dite_eq_left hlt
      rw [hget]
      exact list_take_succ π k hlt

theorem Schedule.take_prepend_length {n : ℕ} (π : List (Fin n)) (σ : Schedule n) :
    Schedule.take (Schedule.prepend π σ) π.length = π := by
  rw [Schedule.take_prepend_le π σ π.length (Nat.le_refl _)]
  exact list_take_length π

theorem Schedule.take_prepend_add {n : ℕ} (π : List (Fin n)) (σ : Schedule n) :
    ∀ m : ℕ, Schedule.take (Schedule.prepend π σ) (π.length + m) = π ++ Schedule.take σ m
  | 0 => by
      change Schedule.take (Schedule.prepend π σ) π.length = π ++ []
      rw [Schedule.take_prepend_length, List.append_nil]
  | m + 1 => by
      change Schedule.take (Schedule.prepend π σ) (π.length + m) ++
          [Schedule.prepend π σ (π.length + m)] =
        π ++ (Schedule.take σ m ++ [σ m])
      rw [Schedule.take_prepend_add π σ m]
      have hnot : ¬ (π.length + m < π.length) :=
        Nat.not_lt.mpr (Nat.le_add_right π.length m)
      have hstep : Schedule.prepend π σ (π.length + m) = σ m := by
        change (if h : π.length + m < π.length then _ else σ (π.length + m - π.length)) = σ m
        rw [dite_eq_right hnot, Nat.add_sub_cancel_left]
      rw [hstep, List.append_assoc]

/-- Configuration reached after `t` steps of infinite schedule `σ` from `inputs`. -/
def Program.execConfig {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n) (t : ℕ) :
    Config n Addr Val State :=
  P.runConfig (P.initConfig inputs) (Schedule.take σ t)

/-- Exported schedule-step event realized at step `t` after all inputs under schedule `σ`. -/
def Program.execEvent {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n) (t : ℕ) :
    Event n Addr Val Input :=
  P.stepEvent (P.execConfig inputs σ t) (σ t)

/-- Observable decision value (if any) at step `t` of schedule `σ` from `inputs`. -/
def Program.execDecision {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n) (t : ℕ) :
    Option Input :=
  (P.execEvent inputs σ t).decisionVal?

theorem Program.execConfig_zero {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n) :
    P.execConfig inputs σ 0 = P.initConfig inputs := rfl

theorem Program.execConfig_succ {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n) (t : ℕ) :
    P.execConfig inputs σ (t + 1) = P.stepConfig (P.execConfig inputs σ t) (σ t) := by
  unfold Program.execConfig
  change P.runConfig (P.initConfig inputs) (Schedule.take σ t ++ [σ t]) = _
  rw [P.runConfig_append]
  rfl

theorem Program.execEvent_actor {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n) (t : ℕ) :
    (P.execEvent inputs σ t).actor = σ t :=
  P.stepEvent_actor (P.execConfig inputs σ t) (σ t)

theorem Program.mem_runEvents_take_iff {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n)
    (e : Event n Addr Val Input) :
    ∀ t : ℕ,
      e ∈ P.runEvents (P.initConfig inputs) (Schedule.take σ t) ↔
        ∃ k : ℕ, k < t ∧ e = P.execEvent inputs σ k
  | 0 => by
      constructor
      · intro h
        simp [Schedule.take, Program.runEvents] at h
      · rintro ⟨k, hk, _⟩
        exact absurd hk (Nat.not_lt_zero k)
  | t + 1 => by
      change e ∈ P.runEvents (P.initConfig inputs) (Schedule.take σ t ++ [σ t]) ↔ _
      rw [P.runEvents_append, List.mem_append]
      have hsingle :
          P.runEvents (P.runConfig (P.initConfig inputs) (Schedule.take σ t)) [σ t] =
            [P.execEvent inputs σ t] := rfl
      rw [hsingle, List.mem_singleton, P.mem_runEvents_take_iff inputs σ e t]
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
        · exact ⟨t, Nat.lt_succ_self t, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases hkt : k = t
        · subst hkt
          exact Or.inr rfl
        · exact Or.inl ⟨k, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkt, rfl⟩

theorem Program.execEvent_mem_runEvents_take {Input : Type}
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State Input) (inputs : Fin n → Input) (σ : Schedule n)
    {k t : ℕ} (hk : k < t) :
    P.execEvent inputs σ k ∈ P.runEvents (P.initConfig inputs) (Schedule.take σ t) :=
  (P.mem_runEvents_take_iff inputs σ (P.execEvent inputs σ k) t).mpr ⟨k, hk, rfl⟩

/-! ## Cofinal Scheduling and Wait-Free Binary Agreement Specification -/

/-- Actor `i` is scheduled cofinally (infinitely often) in schedule `σ`. -/
def Cofinal {n : ℕ} (σ : Schedule n) (i : Fin n) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, m ≥ k ∧ σ m = i

theorem cofinal_const {n : ℕ} (i : Fin n) : Cofinal (Schedule.const i) i :=
  fun k => ⟨k, Nat.le_refl k, rfl⟩

theorem cofinal_prepend {n : Nat} {σ : Schedule n} {i : Fin n}
    (π : List (Fin n)) (h : Cofinal σ i) : Cofinal (Schedule.prepend π σ) i := by
  intro k
  obtain ⟨m, hm, he⟩ := h k
  refine ⟨π.length + m, by omega, ?_⟩
  simpa [Schedule.prepend, Nat.not_lt.mpr (Nat.le_add_right π.length m)] using he

theorem cofinal_prepend_const {n : Nat} (π : List (Fin n)) (i : Fin n) :
    Cofinal (Schedule.prepend π (Schedule.const i)) i :=
  cofinal_prepend π (cofinal_const i)

/-- Repeatedly visit each entry of a nonempty list of actors. -/
def Schedule.cycle {n : Nat} (actors : List (Fin n)) (h : 0 < actors.length) : Schedule n :=
  fun k => actors[k % actors.length]'(Nat.mod_lt k h)

theorem Schedule.cycle_mem {n : Nat} (actors : List (Fin n)) (h : 0 < actors.length) (k : Nat) :
    Schedule.cycle actors h k ∈ actors :=
  List.getElem_mem _

theorem Schedule.cycle_cofinal {n : Nat} {actors : List (Fin n)} (h : 0 < actors.length)
    {i : Fin n} (hi : i ∈ actors) : Cofinal (Schedule.cycle actors h) i := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hi
  intro k
  refine ⟨j + k * actors.length, ?_, ?_⟩
  · have hmul := Nat.le_mul_of_pos_right k h
    omega
  · have hmod : (j + k * actors.length) % actors.length = j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simpa [Schedule.cycle, hmod] using he

theorem Schedule.take_mem {n : Nat} {σ : Schedule n} {i : Fin n} :
    ∀ {k}, i ∈ Schedule.take σ k → ∃ t, σ t = i
  | 0, hi => by simp [Schedule.take] at hi
  | k + 1, hi => by
    rw [Schedule.take, List.mem_append] at hi
    rcases hi with hi | hi
    · exact Schedule.take_mem hi
    · exact ⟨k, (List.mem_singleton.mp hi).symm⟩

/-- Finite pigeonhole principle: every infinite schedule over `Fin n` has a cofinal actor. -/
theorem exists_cofinal {n : ℕ} (σ : Schedule n) :
    ∃ i : Fin n, Cofinal σ i := by
  by_contra hno
  have hbound : ∀ i : Fin n, ∃ K : ℕ, ∀ m : ℕ, m ≥ K → σ m ≠ i := by
    intro i
    by_contra hnot
    apply hno
    refine ⟨i, ?_⟩
    intro k
    by_contra hnone
    apply hnot
    refine ⟨k, ?_⟩
    intro m hm heq
    exact hnone ⟨m, hm, heq⟩
  let threshold : ℕ → ℕ := fun r =>
    if hr : r < n then Classical.choose (hbound ⟨r, hr⟩) else 0
  let M : ℕ := boundUpTo threshold n
  let a : Fin n := σ M
  have hle : threshold a.val ≤ M := le_boundUpTo threshold n a.val a.isLt
  have hspec : ∀ m : ℕ, m ≥ Classical.choose (hbound a) → σ m ≠ a :=
    Classical.choose_spec (hbound a)
  have hth : threshold a.val = Classical.choose (hbound a) := dite_eq_left a.isLt
  rw [hth] at hle
  exact hspec M hle rfl

/-- Decision value `b` is emitted during finite step list `π` starting from `cfg`. -/
def Program.DecidedInList {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State) (cfg : Config n Addr Val State)
    (π : List (Fin n)) (b : Bool) : Prop :=
  ∃ e ∈ P.runEvents cfg π, e.decisionVal? = some b

/-- Decision value `b` is emitted during initialized finite prefix `(inputs, π)`. -/
def Program.PrefixDecided {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π : List (Fin n)) (b : Bool) : Prop :=
  P.DecidedInList (P.initConfig inputs) π b

theorem Program.prefixDecided_iff_exists_decide
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π : List (Fin n)) (b : Bool) :
    P.PrefixDecided inputs π b ↔
      ∃ i : Fin n, Event.decide i b ∈ P.runEvents (P.initConfig inputs) π := by
  constructor
  · rintro ⟨e, he, hval⟩
    obtain ⟨i, rfl⟩ := (Event.decisionVal?_eq_some_iff e b).mp hval
    exact ⟨i, he⟩
  · rintro ⟨i, hi⟩
    exact ⟨Event.decide i b, hi, rfl⟩

theorem Program.prefixDecided_append_right
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π τ : List (Fin n)) (b : Bool)
    (h : P.PrefixDecided inputs π b) :
    P.PrefixDecided inputs (π ++ τ) b := by
  rcases h with ⟨e, he, hdec⟩
  refine ⟨e, ?_, hdec⟩
  rw [P.runEvents_append]
  exact List.mem_append.mpr (Or.inl he)

theorem Program.prefixDecided_of_suffix
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π τ : List (Fin n)) (b : Bool)
    (h : P.DecidedInList (P.runConfig (P.initConfig inputs) π) τ b) :
    P.PrefixDecided inputs (π ++ τ) b := by
  rcases h with ⟨e, he, hdec⟩
  refine ⟨e, ?_, hdec⟩
  rw [P.runEvents_append]
  exact List.mem_append.mpr (Or.inr he)

/--
Wait-free binary agreement specification on schedule observations:
- `agreement`: no finite initialized prefix emits two distinct decisions.
- `unanimity`: when all inputs equal `v`, any decision emitted in any finite prefix equals `v`.
- `waitFree`: for every input assignment and every actor stream `σ`, every cofinally scheduled
  actor eventually emits a decision. (Actors scheduled finitely often correspond to actors
  stopping silently after their final step.)
-/
structure Program.WaitFreeAgreementSpec
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) : Prop where
  agreement :
    ∀ (inputs : Fin n → Bool) (π : List (Fin n)) (b₁ b₂ : Bool),
      P.PrefixDecided inputs π b₁ →
      P.PrefixDecided inputs π b₂ →
      b₁ = b₂
  unanimity :
    ∀ (inputs : Fin n → Bool) (v : Bool) (π : List (Fin n)) (b : Bool),
      (∀ i : Fin n, inputs i = v) →
      P.PrefixDecided inputs π b →
      b = v
  waitFree :
    ∀ (inputs : Fin n → Bool) (σ : Schedule n) (i : Fin n),
      Cofinal σ i →
      ∃ t : ℕ, ∃ b : Bool, (P.execEvent inputs σ t).decisionOf? i = some b

/-- Schedule-level termination when every actor other than the optional
stopped port is scheduled cofinally. `none` is failure-free termination;
`some i` admits one stop, at port `i`. -/
def Program.TerminationWith {n : Nat} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr] (P : Program n Addr Val State) (stopped : Option (Fin n)) : Prop :=
  ∀ inputs σ, (∀ j, some j ≠ stopped → Cofinal σ j) →
    ∀ i, Cofinal σ i →
      ∃ t b, (P.execEvent inputs σ t).decisionOf? i = some b

theorem Program.WaitFreeAgreementSpec.terminationWith
    {n : Nat} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (spec : P.WaitFreeAgreementSpec) (stopped : Option (Fin n)) :
    P.TerminationWith stopped :=
  fun inputs σ _ i hi => spec.waitFree inputs σ i hi

/-! ## Indistinguishability, Replay, and Commutation / Overwrite Lemmas -/

/-- Two configurations agree on the entire heap and on every actor's local state except `i`. -/
def ConfigAgreeExcept {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (i : Fin n) (c₁ c₂ : Config n Addr Val State) : Prop :=
  c₁.heap = c₂.heap ∧ ∀ k : Fin n, k ≠ i → c₁.locals k = c₂.locals k

theorem Program.stepEvent_agreeExcept
    {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    (P : Program n Addr Val State Input) {i k : Fin n} (hk : k ≠ i)
    {c₁ c₂ : Config n Addr Val State} (h : ConfigAgreeExcept i c₁ c₂) :
    P.stepEvent c₁ k = P.stepEvent c₂ k := by
  rcases h with ⟨hheap, hloc⟩
  unfold Program.stepEvent
  rw [hloc k hk, hheap]

theorem Program.stepConfig_agreeExcept
    {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State Input) {i k : Fin n} (hk : k ≠ i)
    {c₁ c₂ : Config n Addr Val State} (h : ConfigAgreeExcept i c₁ c₂) :
    ConfigAgreeExcept i (P.stepConfig c₁ k) (P.stepConfig c₂ k) := by
  rcases h with ⟨hheap, hloc⟩
  unfold Program.stepConfig
  have hop : P.stepOp k (c₁.locals k) = P.stepOp k (c₂.locals k) := by
    rw [hloc k hk]
  rw [hop]
  cases P.stepOp k (c₂.locals k) <;> constructor
  all_goals first
    | exact hheap
    | intro m hm
      by_cases hmk : m = k
      · subst m
        simp [hheap]
      · simp [Function.update_of_ne hmk, hloc m hm]
    | simp [hheap]

theorem Program.runEvents_agreeExcept
    {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State Input) {i : Fin n} :
    ∀ {c₁ c₂ : Config n Addr Val State} {τ : List (Fin n)},
      ConfigAgreeExcept i c₁ c₂ →
      (∀ k ∈ τ, k ≠ i) →
      P.runEvents c₁ τ = P.runEvents c₂ τ
  | _, _, [], _, _ => rfl
  | c₁, c₂, k :: rest, h, hτ => by
      have hk : k ≠ i := hτ k (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ m ∈ rest, m ≠ i := fun m hm => hτ m (List.mem_cons.mpr (Or.inr hm))
      change P.stepEvent c₁ k :: P.runEvents (P.stepConfig c₁ k) rest =
        P.stepEvent c₂ k :: P.runEvents (P.stepConfig c₂ k) rest
      rw [P.stepEvent_agreeExcept hk h,
          P.runEvents_agreeExcept (P.stepConfig_agreeExcept hk h) hrest]

theorem Program.stepConfig_nonWrite_agreeExcept
    {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State Input) (c : Config n Addr Val State) (i : Fin n)
    (hnonwrite : (P.stepOp i (c.locals i)).isWrite = false) :
    ConfigAgreeExcept i c (P.stepConfig c i) := by
  unfold Program.stepConfig
  cases hop : P.stepOp i (c.locals i) with
  | write _ _ _ =>
      rw [hop] at hnonwrite
      cases hnonwrite
  | read addr next =>
      constructor
      · rfl
      · intro k hk
        exact (update_apply_ne c.locals i k (next (c.heap addr)) hk).symm
  | decide _ next =>
      constructor
      · rfl
      · intro k hk
        exact (update_apply_ne c.locals i k next hk).symm
  | noop next =>
      constructor
      · rfl
      · intro k hk
        exact (update_apply_ne c.locals i k next hk).symm

theorem Program.stepConfig_write_comm
    {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State Input) (c : Config n Addr Val State)
    {i j : Fin n} (hne : i ≠ j)
    {aᵢ aⱼ : Addr} {vᵢ vⱼ : Val} {nextᵢ nextⱼ : State}
    (ha : aᵢ ≠ aⱼ)
    (hi : P.stepOp i (c.locals i) = .write aᵢ vᵢ nextᵢ)
    (hj : P.stepOp j (c.locals j) = .write aⱼ vⱼ nextⱼ) :
    P.stepConfig (P.stepConfig c i) j = P.stepConfig (P.stepConfig c j) i := by
  have hci := P.stepConfig_of_write c i hi
  have hcj := P.stepConfig_of_write c j hj
  have hci_j : (P.stepConfig c i).locals j = c.locals j := by
    rw [hci]
    exact update_apply_ne c.locals i j nextᵢ hne.symm
  have hcj_i : (P.stepConfig c j).locals i = c.locals i := by
    rw [hcj]
    exact update_apply_ne c.locals j i nextⱼ hne
  have hcij := P.stepConfig_of_write (P.stepConfig c i) j (by rw [hci_j, hj])
  have hcji := P.stepConfig_of_write (P.stepConfig c j) i (by rw [hcj_i, hi])
  rw [hcij, hcji, hci, hcj]
  exact Config.ext
    (update_comm_ne c.locals i j nextᵢ nextⱼ hne)
    (update_comm_ne c.heap aᵢ aⱼ vᵢ vⱼ ha)

theorem Program.stepConfig_write_overwrite
    {Input : Type} {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State Input) (c : Config n Addr Val State)
    {i j : Fin n} (hne : i ≠ j)
    {a : Addr} {vᵢ vⱼ : Val} {nextᵢ nextⱼ : State}
    (hi : P.stepOp i (c.locals i) = .write a vᵢ nextᵢ)
    (hj : P.stepOp j (c.locals j) = .write a vⱼ nextⱼ) :
    ConfigAgreeExcept i (P.stepConfig c j) (P.stepConfig (P.stepConfig c i) j) := by
  have hci := P.stepConfig_of_write c i hi
  have hcj := P.stepConfig_of_write c j hj
  have hci_j : (P.stepConfig c i).locals j = c.locals j := by
    rw [hci]
    exact update_apply_ne c.locals i j nextᵢ hne.symm
  have hcij := P.stepConfig_of_write (P.stepConfig c i) j (by rw [hci_j, hj])
  rw [hcj, hcij, hci]
  constructor
  · exact (update_overwrite c.heap a vᵢ vⱼ).symm
  · intro k hk
    by_cases hkj : k = j
    · subst k
      simp
    · simp [Function.update_of_ne hkj, Function.update_of_ne hk]

theorem Program.not_prefixDecided_append_write
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool) (π : List (Fin n)) (i : Fin n)
    {a : Addr} {v : Val} {next : State}
    (hnodec : ∀ b : Bool, ¬ P.PrefixDecided inputs π b)
    (hwrite : P.stepOp i ((P.runConfig (P.initConfig inputs) π).locals i) = .write a v next) :
    ∀ b : Bool, ¬ P.PrefixDecided inputs (π ++ [i]) b := by
  intro b hdec
  rcases hdec with ⟨e, he, hval⟩
  rw [P.runEvents_append] at he
  rcases List.mem_append.mp he with hleft | hright
  · exact hnodec b ⟨e, hleft, hval⟩
  · have hsingle :
        P.runEvents (P.runConfig (P.initConfig inputs) π) [i] =
          [P.stepEvent (P.runConfig (P.initConfig inputs) π) i] := rfl
    rw [hsingle, List.mem_singleton] at hright
    rw [hright, P.stepEvent_of_write _ _ hwrite] at hval
    cases hval

/-! ## Valence and Suffix Progress -/

/-- Value `b` is reachable as a decision from initialized prefix `(inputs, π)` via some
finite continuation `τ`. -/
def Program.CanDecide {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π : List (Fin n)) (b : Bool) : Prop :=
  ∃ τ : List (Fin n), P.PrefixDecided inputs (π ++ τ) b

/-- Initialized prefix `(inputs, π)` is `v`-valent. -/
def Program.Valent {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π : List (Fin n)) (v : Bool) : Prop :=
  P.CanDecide inputs π v ∧ ∀ b : Bool, P.CanDecide inputs π b → b = v

/-- Initialized prefix `(inputs, π)` is univalent (`false`-valent or `true`-valent). -/
def Program.Univalent {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π : List (Fin n)) : Prop :=
  ∃ v : Bool, P.Valent inputs π v

/-- Initialized prefix `(inputs, π)` is bivalent (both `false` and `true` are reachable). -/
def Program.Bivalent {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w}
    [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π : List (Fin n)) : Prop :=
  P.CanDecide inputs π false ∧ P.CanDecide inputs π true

theorem Program.valent_of_prefixDecided
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (spec : P.WaitFreeAgreementSpec)
    {inputs : Fin n → Bool} {π : List (Fin n)} {v : Bool}
    (hdec : P.PrefixDecided inputs π v) :
    P.Valent inputs π v := by
  constructor
  · refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact hdec
  · rintro b ⟨τ, hb⟩
    have hv : P.PrefixDecided inputs (π ++ τ) v :=
      P.prefixDecided_append_right inputs π τ v hdec
    exact spec.agreement inputs (π ++ τ) b v hb hv

theorem Program.not_prefixDecided_of_bivalent
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (spec : P.WaitFreeAgreementSpec)
    {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : P.Bivalent inputs π) (b : Bool) :
    ¬ P.PrefixDecided inputs π b := by
  intro hdec
  have hval : P.Valent inputs π b := P.valent_of_prefixDecided spec hdec
  have hf : false = b := hval.2 false hbiv.1
  have ht : true = b := hval.2 true hbiv.2
  rw [← hf] at ht
  cases ht

/-- If a decision in a scheduled continuation cannot lie in its prefix,
extract a finite suffix witnessing it. -/
theorem Program.exists_suffix_decision
    {n : Nat} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (inputs : Fin n → Bool)
    (π : List (Fin n)) (σ : Schedule n)
    (hnodec : ∀ b, ¬ P.PrefixDecided inputs π b)
    {i : Fin n} {t : Nat} {b : Bool}
    (hdec_of : (P.execEvent inputs (Schedule.prepend π σ) t).decisionOf? i = some b) :
    ∃ m, P.DecidedInList (P.runConfig (P.initConfig inputs) π) (Schedule.take σ (m + 1)) b := by
  have hdec_val : (P.execEvent inputs (Schedule.prepend π σ) t).decisionVal? = some b :=
    Event.decisionVal?_of_decisionOf? hdec_of
  have hge : π.length ≤ t := by
    by_contra hnotle
    have hlt : t < π.length := Nat.not_le.mp hnotle
    have hmem : P.execEvent inputs (Schedule.prepend π σ) t ∈
        P.runEvents (P.initConfig inputs) (Schedule.take (Schedule.prepend π σ) π.length) :=
      P.execEvent_mem_runEvents_take inputs (Schedule.prepend π σ) hlt
    rw [Schedule.take_prepend_length] at hmem
    exact hnodec b ⟨P.execEvent inputs (Schedule.prepend π σ) t, hmem, hdec_val⟩
  let m : ℕ := t - π.length
  have ht_lt : t < π.length + (m + 1) := by
    change t < π.length + (t - π.length + 1)
    rw [← Nat.add_assoc, Nat.add_sub_of_le hge]
    exact Nat.lt_succ_self t
  have hmem : P.execEvent inputs (Schedule.prepend π σ) t ∈
      P.runEvents (P.initConfig inputs) (Schedule.take (Schedule.prepend π σ) (π.length + (m + 1))) :=
    P.execEvent_mem_runEvents_take inputs (Schedule.prepend π σ) ht_lt
  rw [Schedule.take_prepend_add, P.runEvents_append] at hmem
  rcases List.mem_append.mp hmem with hleft | hright
  · exact False.elim (hnodec b ⟨P.execEvent inputs (Schedule.prepend π σ) t, hleft, hdec_val⟩)
  · exact ⟨m, P.execEvent inputs (Schedule.prepend π σ) t, hright, hdec_val⟩

theorem Program.exists_suffix_decision_const
    {n : Nat} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (spec : P.WaitFreeAgreementSpec)
    (inputs : Fin n → Bool) (π : List (Fin n)) (i : Fin n)
    (hnodec : ∀ b, ¬ P.PrefixDecided inputs π b) :
    ∃ m : Nat, ∃ b : Bool,
      P.DecidedInList (P.runConfig (P.initConfig inputs) π) (List.replicate (m + 1) i) b := by
  obtain ⟨t, b, hb⟩ := spec.waitFree inputs _ i (cofinal_prepend_const π i)
  obtain ⟨m, hm⟩ := P.exists_suffix_decision inputs π (Schedule.const i) hnodec hb
  exact ⟨m, b, by simpa [Schedule.take_const] using hm⟩

/-! ## Lynch §12.2: Lemmas 12.2–12.5 and Theorem 12.6 -/

theorem Program.exists_canDecide
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (P : Program n Addr Val State) (hn : 0 < n) (progress : P.TerminationWith none)
    (inputs : Fin n → Bool) (π : List (Fin n)) :
    ∃ b : Bool, P.CanDecide inputs π b := by
  let i : Fin n := ⟨0, hn⟩
  let actors := List.finRange n
  have hlen : 0 < actors.length := by simpa [actors] using hn
  let cycle := Schedule.cycle actors hlen
  let σ := Schedule.prepend π cycle
  have fair (j : Fin n) : Cofinal σ j :=
    cofinal_prepend π (Schedule.cycle_cofinal hlen (List.mem_finRange j))
  obtain ⟨t, b, hdec_of⟩ := progress inputs σ (fun j _ => fair j) i (fair i)
  have hdec_val : (P.execEvent inputs σ t).decisionVal? = some b :=
    Event.decisionVal?_of_decisionOf? hdec_of
  by_cases hlt : t < π.length
  · have hmem : P.execEvent inputs σ t ∈
        P.runEvents (P.initConfig inputs) (Schedule.take σ π.length) :=
      P.execEvent_mem_runEvents_take inputs σ hlt
    rw [Schedule.take_prepend_length] at hmem
    refine ⟨b, [], ?_⟩
    rw [List.append_nil]
    exact ⟨P.execEvent inputs σ t, hmem, hdec_val⟩
  · have hge : π.length ≤ t := Nat.not_lt.mp hlt
    let m : ℕ := t - π.length
    have ht_lt : t < π.length + (m + 1) := by
      change t < π.length + (t - π.length + 1)
      rw [← Nat.add_assoc, Nat.add_sub_of_le hge]
      exact Nat.lt_succ_self t
    have hmem : P.execEvent inputs σ t ∈
        P.runEvents (P.initConfig inputs) (Schedule.take σ (π.length + (m + 1))) :=
      P.execEvent_mem_runEvents_take inputs σ ht_lt
    rw [Schedule.take_prepend_add] at hmem
    exact ⟨b, Schedule.take cycle (m + 1),
      P.execEvent inputs σ t, hmem, hdec_val⟩

/-- **Lemma 12.2** (Lynch 1996, p. 377): every initialized prefix is either univalent or bivalent. -/
theorem lemma_12_2
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 0 < n) (progress : P.TerminationWith none)
    (inputs : Fin n → Bool) (π : List (Fin n)) :
    P.Univalent inputs π ∨ P.Bivalent inputs π := by
  by_cases hf : P.CanDecide inputs π false
  · by_cases ht : P.CanDecide inputs π true
    · exact Or.inr ⟨hf, ht⟩
    · refine Or.inl ⟨false, hf, ?_⟩
      intro b hb
      cases b with
      | false => rfl
      | true => exact False.elim (ht hb)
  · by_cases ht : P.CanDecide inputs π true
    · refine Or.inl ⟨true, ht, ?_⟩
      intro b hb
      cases b with
      | false => exact False.elim (hf hb)
      | true => rfl
    · obtain ⟨b, hb⟩ := P.exists_canDecide hn progress inputs π
      cases b with
      | false => exact False.elim (hf hb)
      | true => exact False.elim (ht hb)

/-- Input chain interpolating from all-`false` (`k = 0`) to all-`true` (`k = n`). -/
def chainInput (n : ℕ) (k : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < k)

theorem chainInput_zero (n : ℕ) (i : Fin n) : chainInput n 0 i = false := by
  unfold chainInput
  exact decide_eq_false (Nat.not_lt_zero i.val)

theorem chainInput_self (n : ℕ) (i : Fin n) : chainInput n n i = true := by
  unfold chainInput
  exact decide_eq_true i.isLt

theorem chainInput_eq_of_ne {n : ℕ} {k : ℕ} (hk : k < n) {m : Fin n}
    (hm : m ≠ ⟨k, hk⟩) :
    chainInput n k m = chainInput n (k + 1) m := by
  have hval : m.val ≠ k := by
    intro heq
    exact hm (Fin.ext heq)
  unfold chainInput
  by_cases hlt : m.val < k
  · rw [decide_eq_true hlt, decide_eq_true (Nat.lt_succ_of_lt hlt)]
  · have hnot : ¬ (m.val < k + 1) := by
      intro hlt1
      exact hlt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) hval)
    rw [decide_eq_false hlt, decide_eq_false hnot]

/-- **Lemma 12.3** (Lynch 1996, p. 378): there exists a bivalent initial configuration. -/
theorem lemma_12_3
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n)
    (unanimity : ∀ (inputs : Fin n → Bool) (v : Bool) (π : List (Fin n)) (b : Bool),
      (∀ i, inputs i = v) → P.PrefixDecided inputs π b → b = v)
    (progress : ∀ stopped, P.TerminationWith stopped) :
    ∃ inputs : Fin n → Bool, P.Bivalent inputs [] := by
  have hn0 : 0 < n := Nat.le_of_succ_le hn
  by_contra hnobiv
  have huniv : ∀ k : ℕ, P.Univalent (chainInput n k) [] := by
    intro k
    rcases lemma_12_2 hn0 (progress none) (chainInput n k) [] with h | hb
    · exact h
    · exact False.elim (hnobiv ⟨chainInput n k, hb⟩)
  have hval0 : P.Valent (chainInput n 0) [] false := by
    obtain ⟨b, hb⟩ := P.exists_canDecide hn0 (progress none) (chainInput n 0) []
    have huniq : ∀ v : Bool, P.CanDecide (chainInput n 0) [] v → v = false := by
      rintro v ⟨τ, hdec⟩
      exact unanimity (chainInput n 0) false ([] ++ τ) v (chainInput_zero n) hdec
    have hbf : b = false := huniq b hb
    subst hbf
    exact ⟨hb, huniq⟩
  have hvaln : P.Valent (chainInput n n) [] true := by
    obtain ⟨b, hb⟩ := P.exists_canDecide hn0 (progress none) (chainInput n n) []
    have huniq : ∀ v : Bool, P.CanDecide (chainInput n n) [] v → v = true := by
      rintro v ⟨τ, hdec⟩
      exact unanimity (chainInput n n) true ([] ++ τ) v (chainInput_self n) hdec
    have hbt : b = true := huniq b hb
    subst hbt
    exact ⟨hb, huniq⟩
  have hnot_valn_false : ¬ P.Valent (chainInput n n) [] false := by
    intro hf
    have hft : false = true := hvaln.2 false hf.1
    cases hft
  obtain ⟨k, hk, hkf, hknext_not_f⟩ :=
    exists_transition (Q := fun m => P.Valent (chainInput n m) [] false) n hval0 hnot_valn_false
  have hknext_t : P.Valent (chainInput n (k + 1)) [] true := by
    obtain ⟨v, hv⟩ := huniv (k + 1)
    cases v with
    | false => exact False.elim (hknext_not_f hv)
    | true => exact hv
  let i : Fin n := ⟨k, hk⟩
  obtain ⟨j, hji⟩ := otherActor hn i
  have hagree :
      ConfigAgreeExcept i
        (P.initConfig (chainInput n k))
        (P.initConfig (chainInput n (k + 1))) := by
    constructor
    · rfl
    · intro m hm
      change P.initState m (chainInput n k m) = P.initState m (chainInput n (k + 1) m)
      rw [chainInput_eq_of_ne hk hm]
  have hnodec : ∀ b : Bool, ¬ P.PrefixDecided (chainInput n k) [] b := by
    rintro b ⟨e, he, _⟩
    simp [Program.runEvents] at he
  let actors := (List.finRange n).filter (· ≠ i)
  have mem (r : Fin n) : r ∈ actors ↔ r ≠ i := by simp [actors]
  have hlen : 0 < actors.length := List.length_pos_of_mem ((mem j).2 hji)
  let cycle := Schedule.cycle actors hlen
  have fair (r : Fin n) (hr : some r ≠ some i) : Cofinal (Schedule.prepend [] cycle) r :=
    cofinal_prepend [] (Schedule.cycle_cofinal hlen ((mem r).2 (fun h => hr (congrArg some h))))
  obtain ⟨t, b, hb⟩ := progress (some i) (chainInput n k) _ fair j (fair j (by simpa))
  obtain ⟨m, hdec_k⟩ :=
    P.exists_suffix_decision (chainInput n k) [] cycle hnodec hb
  let suffix := Schedule.take cycle (m + 1)
  have hrep_ne : ∀ r ∈ suffix, r ≠ i := by
    intro r hr
    obtain ⟨t, rfl⟩ := Schedule.take_mem hr
    exact (mem _).1 (Schedule.cycle_mem actors hlen t)
  have hdec_k1 :
      P.DecidedInList (P.initConfig (chainInput n (k + 1))) (suffix) b := by
    rcases hdec_k with ⟨e, he, hval⟩
    refine ⟨e, ?_, hval⟩
    rw [← P.runEvents_agreeExcept hagree hrep_ne]
    exact he
  have hbf : b = false := hkf.2 b ⟨suffix, hdec_k⟩
  have hbt : b = true := hknext_t.2 b ⟨suffix, hdec_k1⟩
  rw [hbf] at hbt
  cases hbt

/-- No bivalent initial configuration allows every reachable bivalent prefix to have a bivalent
one-step extension. -/
theorem no_always_bivalent_child
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (spec : P.WaitFreeAgreementSpec)
    (inputs : Fin n → Bool)
    (hinit : P.Bivalent inputs [])
    (hstep : ∀ π : List (Fin n), P.Bivalent inputs π → ∃ i : Fin n, P.Bivalent inputs (π ++ [i])) :
    False := by
  let nextActor : { π : List (Fin n) // P.Bivalent inputs π } → Fin n :=
    fun p => Classical.choose (hstep p.1 p.2)
  let stepBiv :
      { π : List (Fin n) // P.Bivalent inputs π } →
      { π : List (Fin n) // P.Bivalent inputs π } :=
    fun p => ⟨p.1 ++ [nextActor p], Classical.choose_spec (hstep p.1 p.2)⟩
  let chain : ℕ → { π : List (Fin n) // P.Bivalent inputs π } :=
    iterNat ⟨[], hinit⟩ stepBiv
  let σ : Schedule n := fun t => nextActor (chain t)
  have htake : ∀ t : ℕ, Schedule.take σ t = (chain t).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        change Schedule.take σ t ++ [σ t] = (chain t).1 ++ [nextActor (chain t)]
        rw [ih]
  obtain ⟨i, hcof⟩ := exists_cofinal σ
  obtain ⟨t, b, hdec_of⟩ := spec.waitFree inputs σ i hcof
  have hdec_val : (P.execEvent inputs σ t).decisionVal? = some b :=
    Event.decisionVal?_of_decisionOf? hdec_of
  have hmem : P.execEvent inputs σ t ∈
      P.runEvents (P.initConfig inputs) (Schedule.take σ (t + 1)) :=
    P.execEvent_mem_runEvents_take inputs σ (Nat.lt_succ_self t)
  have hbiv : P.Bivalent inputs (Schedule.take σ (t + 1)) := by
    rw [htake (t + 1)]
    exact (chain (t + 1)).2
  exact P.not_prefixDecided_of_bivalent spec hbiv b ⟨P.execEvent inputs σ t, hmem, hdec_val⟩

/-- **Lemma 12.4** (Lynch 1996, p. 379): from a bivalent initial configuration, some reachable
bivalent prefix has all one-step extensions univalent. -/
theorem lemma_12_4
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 0 < n) (spec : P.WaitFreeAgreementSpec)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs []) :
    ∃ π : List (Fin n), P.Bivalent inputs π ∧ ∀ i : Fin n, P.Univalent inputs (π ++ [i]) := by
  by_contra hno
  have hstep :
      ∀ π : List (Fin n), P.Bivalent inputs π → ∃ i : Fin n, P.Bivalent inputs (π ++ [i]) := by
    intro π hbiv
    by_contra hnochild
    apply hno
    refine ⟨π, hbiv, ?_⟩
    intro i
    rcases lemma_12_2 hn (spec.terminationWith none) inputs (π ++ [i]) with huniv | hbiv_i
    · exact huniv
    · exact False.elim (hnochild ⟨i, hbiv_i⟩)
  exact no_always_bivalent_child spec inputs hinit hstep

private theorem contra_of_nonWrite_child
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (spec : P.WaitFreeAgreementSpec)
    {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : P.Bivalent inputs π)
    {i j : Fin n} (hne : i ≠ j)
    {v₁ v₂ : Bool} (hv : v₁ ≠ v₂)
    (h1 : P.Valent inputs (π ++ [i]) v₁)
    (h2 : P.Valent inputs (π ++ [j]) v₂)
    (hnonwrite : (P.stepOp i ((P.runConfig (P.initConfig inputs) π).locals i)).isWrite = false) :
    False := by
  let c := P.runConfig (P.initConfig inputs) π
  have hagree : ConfigAgreeExcept i c (P.stepConfig c i) :=
    P.stepConfig_nonWrite_agreeExcept c i hnonwrite
  have hnodec : ∀ b : Bool, ¬ P.PrefixDecided inputs π b :=
    P.not_prefixDecided_of_bivalent spec hbiv
  obtain ⟨m, b, hdec_c⟩ := P.exists_suffix_decision_const spec inputs π j hnodec
  have hdec_j : P.PrefixDecided inputs ((π ++ [j]) ++ List.replicate m j) b := by
    rw [List.append_assoc]
    exact P.prefixDecided_of_suffix inputs π (List.replicate (m + 1) j) b hdec_c
  have hrep_ne : ∀ r ∈ List.replicate (m + 1) j, r ≠ i := by
    intro r hr
    rw [eq_of_mem_replicate hr]
    exact hne.symm
  have hdec_ci : P.DecidedInList (P.stepConfig c i) (List.replicate (m + 1) j) b := by
    rcases hdec_c with ⟨e, he, hval⟩
    refine ⟨e, ?_, hval⟩
    rw [← P.runEvents_agreeExcept hagree hrep_ne]
    exact he
  have hci_eq : P.runConfig (P.initConfig inputs) (π ++ [i]) = P.stepConfig c i := by
    rw [P.runConfig_append]
    rfl
  have hdec_i : P.PrefixDecided inputs ((π ++ [i]) ++ List.replicate (m + 1) j) b := by
    apply P.prefixDecided_of_suffix inputs (π ++ [i]) (List.replicate (m + 1) j) b
    rw [hci_eq]
    exact hdec_ci
  have hb1 : b = v₁ := h1.2 b ⟨List.replicate (m + 1) j, hdec_i⟩
  have hb2 : b = v₂ := h2.2 b ⟨List.replicate m j, hdec_j⟩
  exact hv (hb1.symm.trans hb2)

/-- **Lemma 12.5** (Lynch 1996, p. 380): no bivalent prefix has every one-step extension univalent. -/
theorem lemma_12_5
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (spec : P.WaitFreeAgreementSpec)
    {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : P.Bivalent inputs π)
    (hchildren : ∀ k : Fin n, P.Univalent inputs (π ++ [k])) :
    False := by
  have hnodec : ∀ b : Bool, ¬ P.PrefixDecided inputs π b :=
    P.not_prefixDecided_of_bivalent spec hbiv
  obtain ⟨τ₀, hτ₀⟩ := hbiv.1
  have hi_ex : ∃ i : Fin n, P.Valent inputs (π ++ [i]) false := by
    cases τ₀ with
    | nil =>
        rw [List.append_nil] at hτ₀
        exact False.elim (hnodec false hτ₀)
    | cons i rest₀ =>
        have hcan : P.CanDecide inputs (π ++ [i]) false := by
          refine ⟨rest₀, ?_⟩
          rw [List.append_assoc]
          exact hτ₀
        obtain ⟨v, hv⟩ := hchildren i
        have hvf : false = v := hv.2 false hcan
        subst hvf
        exact ⟨i, hv⟩
  obtain ⟨i, hi⟩ := hi_ex
  obtain ⟨τ₁, hτ₁⟩ := hbiv.2
  have hj_ex : ∃ j : Fin n, P.Valent inputs (π ++ [j]) true := by
    cases τ₁ with
    | nil =>
        rw [List.append_nil] at hτ₁
        exact False.elim (hnodec true hτ₁)
    | cons j rest₁ =>
        have hcan : P.CanDecide inputs (π ++ [j]) true := by
          refine ⟨rest₁, ?_⟩
          rw [List.append_assoc]
          exact hτ₁
        obtain ⟨v, hv⟩ := hchildren j
        have hvt : true = v := hv.2 true hcan
        subst hvt
        exact ⟨j, hv⟩
  obtain ⟨j, hj⟩ := hj_ex
  have hne : i ≠ j := by
    intro heq
    subst heq
    have hft : false = true := hj.2 false hi.1
    cases hft
  let c := P.runConfig (P.initConfig inputs) π
  cases hopi : P.stepOp i (c.locals i) with
  | read _ _ =>
      exact contra_of_nonWrite_child spec hbiv hne (by intro h; cases h) hi hj
        (by change (P.stepOp i (c.locals i)).isWrite = false; rw [hopi]; rfl)
  | decide _ _ =>
      exact contra_of_nonWrite_child spec hbiv hne (by intro h; cases h) hi hj
        (by change (P.stepOp i (c.locals i)).isWrite = false; rw [hopi]; rfl)
  | noop _ =>
      exact contra_of_nonWrite_child spec hbiv hne (by intro h; cases h) hi hj
        (by change (P.stepOp i (c.locals i)).isWrite = false; rw [hopi]; rfl)
  | write aᵢ vᵢ nextᵢ =>
      cases hopj : P.stepOp j (c.locals j) with
      | read _ _ =>
          exact contra_of_nonWrite_child spec hbiv hne.symm (by intro h; cases h) hj hi
            (by change (P.stepOp j (c.locals j)).isWrite = false; rw [hopj]; rfl)
      | decide _ _ =>
          exact contra_of_nonWrite_child spec hbiv hne.symm (by intro h; cases h) hj hi
            (by change (P.stepOp j (c.locals j)).isWrite = false; rw [hopj]; rfl)
      | noop _ =>
          exact contra_of_nonWrite_child spec hbiv hne.symm (by intro h; cases h) hj hi
            (by change (P.stepOp j (c.locals j)).isWrite = false; rw [hopj]; rfl)
      | write aⱼ vⱼ nextⱼ =>
          by_cases ha : aᵢ = aⱼ
          · subst ha
            have hagree :
                ConfigAgreeExcept i (P.stepConfig c j) (P.stepConfig (P.stepConfig c i) j) :=
              P.stepConfig_write_overwrite c hne hopi hopj
            have hnodec_j : ∀ b : Bool, ¬ P.PrefixDecided inputs (π ++ [j]) b :=
              P.not_prefixDecided_append_write inputs π j hnodec hopj
            obtain ⟨m, b, hdec_cj⟩ :=
              P.exists_suffix_decision_const spec inputs (π ++ [j]) j hnodec_j
            have hcj_eq : P.runConfig (P.initConfig inputs) (π ++ [j]) = P.stepConfig c j := by
              rw [P.runConfig_append]
              rfl
            have hcij_eq :
                P.runConfig (P.initConfig inputs) ((π ++ [i]) ++ [j]) =
                  P.stepConfig (P.stepConfig c i) j := by
              rw [P.runConfig_append, P.runConfig_append]
              rfl
            have hdec_j : P.PrefixDecided inputs ((π ++ [j]) ++ List.replicate (m + 1) j) b :=
              P.prefixDecided_of_suffix inputs (π ++ [j]) (List.replicate (m + 1) j) b hdec_cj
            have hrep_ne : ∀ r ∈ List.replicate (m + 1) j, r ≠ i := by
              intro r hr
              rw [eq_of_mem_replicate hr]
              exact hne.symm
            have hdec_cij :
                P.DecidedInList (P.stepConfig (P.stepConfig c i) j) (List.replicate (m + 1) j) b := by
              rw [hcj_eq] at hdec_cj
              rcases hdec_cj with ⟨e, he, hval⟩
              refine ⟨e, ?_, hval⟩
              rw [← P.runEvents_agreeExcept hagree hrep_ne]
              exact he
            have hdec_i :
                P.PrefixDecided inputs ((π ++ [i]) ++ ([j] ++ List.replicate (m + 1) j)) b := by
              rw [← List.append_assoc]
              apply P.prefixDecided_of_suffix inputs ((π ++ [i]) ++ [j]) (List.replicate (m + 1) j) b
              rw [hcij_eq]
              exact hdec_cij
            have hb_f : b = false := hi.2 b ⟨[j] ++ List.replicate (m + 1) j, hdec_i⟩
            have hb_t : b = true := hj.2 b ⟨List.replicate (m + 1) j, hdec_j⟩
            rw [hb_f] at hb_t
            cases hb_t
          · have hcomm :
                P.stepConfig (P.stepConfig c i) j = P.stepConfig (P.stepConfig c j) i :=
              P.stepConfig_write_comm c hne ha hopi hopj
            have hnodec_i : ∀ b : Bool, ¬ P.PrefixDecided inputs (π ++ [i]) b :=
              P.not_prefixDecided_append_write inputs π i hnodec hopi
            have hci_eq : P.runConfig (P.initConfig inputs) (π ++ [i]) = P.stepConfig c i := by
              rw [P.runConfig_append]
              rfl
            have hopj_ci :
                P.stepOp j ((P.runConfig (P.initConfig inputs) (π ++ [i])).locals j) =
                  .write aⱼ vⱼ nextⱼ := by
              rw [hci_eq, P.stepConfig_of_write c i hopi]
              change P.stepOp j (Function.update c.locals i nextᵢ j) = .write aⱼ vⱼ nextⱼ
              rw [update_apply_ne c.locals i j nextᵢ hne.symm]
              exact hopj
            have hnodec_ij : ∀ b : Bool, ¬ P.PrefixDecided inputs ((π ++ [i]) ++ [j]) b :=
              P.not_prefixDecided_append_write inputs (π ++ [i]) j hnodec_i hopj_ci
            obtain ⟨m, b, hdec_cij⟩ :=
              P.exists_suffix_decision_const spec inputs ((π ++ [i]) ++ [j]) i hnodec_ij
            have hcij_eq :
                P.runConfig (P.initConfig inputs) ((π ++ [i]) ++ [j]) =
                  P.stepConfig (P.stepConfig c i) j := by
              rw [P.runConfig_append, P.runConfig_append]
              rfl
            have hcji_eq :
                P.runConfig (P.initConfig inputs) ((π ++ [j]) ++ [i]) =
                  P.stepConfig (P.stepConfig c j) i := by
              rw [P.runConfig_append, P.runConfig_append]
              rfl
            have hdec_i :
                P.PrefixDecided inputs ((π ++ [i]) ++ ([j] ++ List.replicate (m + 1) i)) b := by
              rw [← List.append_assoc]
              exact P.prefixDecided_of_suffix inputs ((π ++ [i]) ++ [j]) (List.replicate (m + 1) i) b
                hdec_cij
            have hdec_j :
                P.PrefixDecided inputs ((π ++ [j]) ++ ([i] ++ List.replicate (m + 1) i)) b := by
              rw [← List.append_assoc]
              apply P.prefixDecided_of_suffix inputs ((π ++ [j]) ++ [i]) (List.replicate (m + 1) i) b
              rw [hcji_eq, ← hcomm, ← hcij_eq]
              exact hdec_cij
            have hb_f : b = false := hi.2 b ⟨[j] ++ List.replicate (m + 1) i, hdec_i⟩
            have hb_t : b = true := hj.2 b ⟨[i] ++ List.replicate (m + 1) i, hdec_j⟩
            rw [hb_f] at hb_t
            cases hb_t

/--
**Core Theorem 12.6** (Lynch 1996, p. 383): for any `n ≥ 2` and any deterministic atomic
read/write register program `P`, `P` cannot satisfy the wait-free binary agreement specification.
-/
theorem core_theorem_12_6
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    (hn : 2 ≤ n)
    (P : Program n Addr Val State) :
    ¬ P.WaitFreeAgreementSpec := by
  intro spec
  obtain ⟨inputs, hbiv0⟩ := lemma_12_3 hn spec.unanimity spec.terminationWith
  obtain ⟨π, hbiv, hchildren⟩ := lemma_12_4 (Nat.le_of_succ_le hn) spec inputs hbiv0
  exact lemma_12_5 spec hbiv hchildren

/-! ## Connection to the §12.1 stopping agreement contract -/

open IOA

variable {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]

/-- Interpret one read/write operation as one controlled step. A read, write,
or private step has an internal label, and a decision has its visible port label. -/
def Program.stoppingMachine {Input : Type} (P : Program n Addr Val Local Input) :
    StoppingSchedule.Machine n (Config n Addr Val Local) Input where
  initial := P.initConfig
  receive c i b := { c with locals := Function.update c.locals i (P.initState i b) }
  advance := P.stepConfig
  output := P.stepDecision
  receive_initial := by
    intro inputs i b
    apply Config.ext
    · funext j
      by_cases h : j = i
      · subst j
        simp [Program.initConfig]
      · simp [Program.initConfig, Function.update_of_ne h]
    · rfl

theorem Program.stoppingMachine_config {Input : Type} (P : Program n Addr Val Local Input)
    (inputs : Fin n → Input) (σ : Schedule n) (k : Nat) :
    P.stoppingMachine.config inputs σ k = P.execConfig inputs σ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [P.execConfig_succ]
    change P.stepConfig (P.stoppingMachine.config inputs σ k) (σ k) = _
    rw [ih]

/-- A solution satisfies §12.1 safety on ordinary traces and wait-free
termination on fair traces, for users who submit at most one input per port. -/
def Program.SolvesStoppingAgreement (P : Program n Addr Val Local) : Prop :=
  (∀ w, IsTrace P.stoppingMachine.system w → StoppingRMWAgreement.UserWellFormed w →
    StoppingRMWAgreement.TraceSafety w) ∧
  (∀ w, IsFairTrace P.stoppingMachine.tasks w → StoppingRMWAgreement.UserWellFormed w →
    StoppingRMWAgreement.WaitFreeTermination w)

private theorem prefix_to_schedule (P : Program n Addr Val Local)
    (u : Fin n → Bool) (π : List (Fin n)) (i : Fin n) (b : Bool)
    (h : P.PrefixDecided u π b) :
    ∃ r, P.execDecision u (Schedule.prepend π (Schedule.const i)) r = some b := by
  let σ := Schedule.prepend π (Schedule.const i)
  obtain ⟨e, hm, he⟩ := h
  have hs : e ∈ P.runEvents (P.initConfig u) (Schedule.take σ π.length) := by
    rwa [Schedule.take_prepend_length]
  obtain ⟨k, _, rfl⟩ := (P.mem_runEvents_take_iff u σ e π.length).1 hs
  exact ⟨k, he⟩

/-- Every finite proof prefix can be extended by a constant schedule.
The stopping realization preserves its decisions, so the actual trace safety
and fair termination guarantees give all three fields of the proof contract. -/
theorem Program.waitFreeAgreementSpec_of_solvesStoppingAgreement (P : Program n Addr Val Local)
    (hn : 0 < n) (h : P.SolvesStoppingAgreement) : P.WaitFreeAgreementSpec := by
  have contract (u : Fin n → Bool) (σ : Schedule n) :=
    P.stoppingMachine.schedule_contract h.1 h.2 u σ
  let i₀ : Fin n := ⟨0, hn⟩
  constructor
  · intro u π b₁ b₂ h₁ h₂
    let σ := Schedule.prepend π (Schedule.const i₀)
    obtain ⟨r, hr⟩ := prefix_to_schedule P u π i₀ b₁ h₁
    obtain ⟨q, hq⟩ := prefix_to_schedule P u π i₀ b₂ h₂
    apply (contract u σ).1 (r := r) (q := q)
    · rw [P.stoppingMachine_config]
      exact hr
    · rw [P.stoppingMachine_config]
      exact hq
  · intro u b π v hu hv
    let σ := Schedule.prepend π (Schedule.const i₀)
    obtain ⟨r, hr⟩ := prefix_to_schedule P u π i₀ v hv
    apply (contract u σ).2.1 (r := r) hu
    rw [P.stoppingMachine_config]
    exact hr
  · intro u σ i hi
    obtain ⟨r, he, v, hv⟩ := (contract u σ).2.2 i hi
    rw [P.stoppingMachine_config] at hv
    refine ⟨r, v, (Event.decisionOf?_eq_some_iff ..).2 ?_⟩
    have hd : (P.execEvent u σ r).decisionVal? = some v := by
      change P.stepDecision (P.execConfig u σ r) (σ r) = some v
      rwa [he]
    obtain ⟨j, hj⟩ := (Event.decisionVal?_eq_some_iff ..).1 hd
    have ha := P.execEvent_actor u σ r
    rw [hj, he] at ha
    exact ha ▸ hj

/-- Lynch's Theorem 12.6 (p. 383), expressed using the §12.1 trace contract.
For any population of at least two, binary agreement with wait-free termination
has no atomic read/write implementation in the deterministic, total-step
normal form of §12.2.1. -/
theorem theorem_12_6 (hn : 2 ≤ n) :
    ¬ ∃ P : Program n Addr Val Local, P.SolvesStoppingAgreement := by
  rintro ⟨P, hP⟩
  exact core_theorem_12_6 hn P
    (P.waitFreeAgreementSpec_of_solvesStoppingAgreement (by omega) hP)

end DistributedAlgorithms.SharedMemory.ReadWriteWaitFree

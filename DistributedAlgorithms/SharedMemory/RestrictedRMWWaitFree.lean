import DistributedAlgorithms.SharedMemory.StoppingSchedule
import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite

/-!
# Wait-Free Binary Agreement Impossibility for Commuting/Overwriting RMW Cells

Formalization of Lynch, *Distributed Algorithms* (1996), §12.4, Theorem 12.11 (p. 388),
together with Exercises 12.8 and 12.9:
for `n ≥ 3`, deterministic wait-free binary agreement is impossible using any number of
heterogeneous atomic cells each supporting any combination of `read`, `write`, `swap`,
`test-and-set`, and `fetch-and-add`, under the §12.1 stopping trace contract.
-/

namespace DistributedAlgorithms.SharedMemory.RestrictedRMWWaitFree

open ReadWriteWaitFree

universe u v w r s

/-! ## Elementary Helpers -/

private theorem fin_ne_of_val_ne {n : ℕ} {i j : Fin n} (h : i.val ≠ j.val) : i ≠ j :=
  fun same => h (congrArg Fin.val same)

private theorem exists_other_actor {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, j ≠ i := by
  by_cases h0 : i.val = 0
  · exact ⟨⟨1, by omega⟩, fin_ne_of_val_ne (show 1 ≠ i.val by omega)⟩
  · exact ⟨⟨0, by omega⟩, fin_ne_of_val_ne (Ne.symm h0)⟩

private theorem exists_third_actor {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  suffices ∃ v : ℕ, v < 3 ∧ v ≠ i.val ∧ v ≠ j.val by
    obtain ⟨v, hv, hi, hj⟩ := this
    exact ⟨⟨v, by omega⟩, fin_ne_of_val_ne hi, fin_ne_of_val_ne hj⟩
  by_contra none
  have blocked (v : ℕ) (hv : v < 3) : v = i.val ∨ v = j.val := by
    by_contra! misses
    exact none ⟨v, hv, misses⟩
  rcases blocked 0 (by decide) with h₀ | h₀ <;>
    rcases blocked 1 (by decide) with h₁ | h₁ <;>
    rcases blocked 2 (by decide) with h₂ | h₂ <;> omega

private theorem exists_nat_transition {Q : ℕ → Prop} :
    ∀ n : ℕ, Q 0 → ¬ Q n → ∃ k < n, Q k ∧ ¬ Q (k + 1)
  | 0, h0, hn => absurd h0 hn
  | n + 1, h0, hsucc => by
      by_cases hn : Q n
      · exact ⟨n, Nat.lt_succ_self n, hn, hsucc⟩
      · obtain ⟨k, hlt, hk, hk1⟩ := exists_nat_transition n h0 hn
        exact ⟨k, Nat.lt_succ_of_lt hlt, hk, hk1⟩

private def iterNatStep {α : Type _} (x₀ : α) (f : α → α) : ℕ → α
  | 0 => x₀
  | k + 1 => f (iterNatStep x₀ f k)

private theorem eq_of_mem_replicate {α : Type _} {a b : α} :
    ∀ {k : ℕ}, a ∈ List.replicate k b → a = b
  | 0, h => by cases h
  | _ + 1, h => by
      simp only [List.replicate, List.mem_cons] at h
      rcases h with rfl | h'
      · rfl
      · exact eq_of_mem_replicate h'

/-- Input chain interpolating from all-`false` (`k = 0`) to all-`true` (`k = n`). -/
private def inputChain (n : ℕ) (k : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < k)

private theorem inputChain_zero (n : ℕ) (i : Fin n) : inputChain n 0 i = false := by
  unfold inputChain
  exact decide_eq_false (Nat.not_lt_zero i.val)

private theorem inputChain_self (n : ℕ) (i : Fin n) : inputChain n n i = true := by
  unfold inputChain
  exact decide_eq_true i.isLt

private theorem inputChain_eq_of_ne {n : ℕ} {k : ℕ} (hk : k < n) {m : Fin n}
    (hm : m ≠ ⟨k, hk⟩) :
    inputChain n k m = inputChain n (k + 1) m := by
  have hval : m.val ≠ k := fun heq => hm (Fin.ext heq)
  unfold inputChain
  by_cases hlt : m.val < k
  · rw [decide_eq_true hlt, decide_eq_true (Nat.lt_succ_of_lt hlt)]
  · have hnot : ¬ (m.val < k + 1) := by omega
    rw [decide_eq_false hlt, decide_eq_false hnot]

/-! ## Dependent Cell-Heap Updates -/

/-- Update a single address in a heterogeneous cell heap. -/
def updateCell {Addr : Type u} [DecidableEq Addr] {Val : Addr → Type v}
    (h : ∀ a, Val a) (a : Addr) (x : Val a) : ∀ b, Val b :=
  fun b => if hab : b = a then hab ▸ x else h b

theorem updateCell_same {Addr : Type u} [DecidableEq Addr] {Val : Addr → Type v}
    (h : ∀ a, Val a) (a : Addr) (x : Val a) :
    updateCell h a x a = x := by
  simp [updateCell]

theorem updateCell_ne {Addr : Type u} [DecidableEq Addr] {Val : Addr → Type v}
    (h : ∀ a, Val a) {a b : Addr} (hab : b ≠ a) (x : Val a) :
    updateCell h a x b = h b := by
  simp [updateCell, hab]

theorem updateCell_self_val {Addr : Type u} [DecidableEq Addr] {Val : Addr → Type v}
    (h : ∀ a, Val a) (a : Addr) :
    updateCell h a (h a) = h := by
  funext b
  by_cases hab : b = a
  · subst hab
    simp [updateCell]
  · simp [updateCell, hab]

theorem updateCell_overwrite {Addr : Type u} [DecidableEq Addr] {Val : Addr → Type v}
    (h : ∀ a, Val a) (a : Addr) (x y : Val a) :
    updateCell (updateCell h a x) a y = updateCell h a y := by
  funext b
  by_cases hab : b = a
  · subst hab
    simp [updateCell]
  · simp [updateCell, hab]

theorem updateCell_comm {Addr : Type u} [DecidableEq Addr] {Val : Addr → Type v}
    (h : ∀ a, Val a) {a₁ a₂ : Addr} (hne : a₁ ≠ a₂) (x₁ : Val a₁) (x₂ : Val a₂) :
    updateCell (updateCell h a₁ x₁) a₂ x₂ = updateCell (updateCell h a₂ x₂) a₁ x₁ := by
  funext b
  by_cases h1 : b = a₁
  · subst h1
    simp [updateCell, hne]
  · by_cases h2 : b = a₂
    · subst h2
      simp [updateCell, h1]
    · simp [updateCell, h1, h2]

/-! ## Generic Deterministic Shared-State Machine and Valency Core -/

/-- Global machine configuration: per-process local states and shared heap. -/
structure MachineConfig (n : ℕ) (Heap : Type u) (Local : Type v) where
  locals : Fin n → Local
  heap : Heap

theorem MachineConfig.ext {n : ℕ} {Heap : Type u} {Local : Type v}
    {c₁ c₂ : MachineConfig n Heap Local}
    (hlocals : c₁.locals = c₂.locals) (hheap : c₁.heap = c₂.heap) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  cases hlocals
  cases hheap
  rfl

/-- Observable step record: the stepping actor and its optional binary decision. -/
structure MachineEvent (n : ℕ) where
  actor : Fin n
  decision? : Option Bool

def MachineEvent.decisionOf? {n : ℕ} (i : Fin n) (e : MachineEvent n) : Option Bool :=
  if e.actor = i then e.decision? else none

theorem MachineEvent.actor_of_decisionOf? {n : ℕ} {i : Fin n} {e : MachineEvent n} {b : Bool}
    (h : e.decisionOf? i = some b) : e.actor = i := by
  by_cases he : e.actor = i
  · exact he
  · simp [MachineEvent.decisionOf?, he] at h

theorem MachineEvent.decision?_of_decisionOf? {n : ℕ} {i : Fin n} {e : MachineEvent n} {b : Bool}
    (h : e.decisionOf? i = some b) : e.decision? = some b := by
  by_cases he : e.actor = i
  · simpa [MachineEvent.decisionOf?, he] using h
  · simp [MachineEvent.decisionOf?, he] at h

theorem MachineEvent.decisionOf?_eq_some_iff {n : ℕ} {i : Fin n} {e : MachineEvent n} {b : Bool} :
    e.decisionOf? i = some b ↔ e.actor = i ∧ e.decision? = some b := by
  by_cases he : e.actor = i
  · simp [MachineEvent.decisionOf?, he]
  · simp [MachineEvent.decisionOf?, he]

/--
Deterministic input-first total-step shared-memory machine with actor-locality:
each actor initializes solely from its own binary input, the initial heap is fixed,
and a step by actor `i` depends only on `i`, its own local state, and the shared heap,
updating only `locals i` and `heap`.
-/
structure SharedMachine (n : ℕ) (Heap : Type u) (Local : Type v) where
  initLocal : Fin n → Bool → Local
  initHeap : Heap
  stepLocal : Fin n → Local → Heap → Local
  stepHeap : Fin n → Local → Heap → Heap
  stepDecision : Fin n → Local → Heap → Option Bool

theorem SharedMachine.ext {n : ℕ} {Heap : Type u} {Local : Type v}
    {M₁ M₂ : SharedMachine n Heap Local}
    (hInitL : M₁.initLocal = M₂.initLocal)
    (hInitH : M₁.initHeap = M₂.initHeap)
    (hStepL : M₁.stepLocal = M₂.stepLocal)
    (hStepH : M₁.stepHeap = M₂.stepHeap)
    (hStepD : M₁.stepDecision = M₂.stepDecision) :
    M₁ = M₂ := by
  cases M₁
  cases M₂
  cases hInitL
  cases hInitH
  cases hStepL
  cases hStepH
  cases hStepD
  rfl

namespace SharedMachine

variable {n : ℕ} {Heap : Type u} {Local : Type v}

def initConfig (M : SharedMachine n Heap Local) (inputs : Fin n → Bool) :
    MachineConfig n Heap Local :=
  { locals := fun i => M.initLocal i (inputs i)
    heap := M.initHeap }

def stepConfig (M : SharedMachine n Heap Local)
    (cfg : MachineConfig n Heap Local) (i : Fin n) : MachineConfig n Heap Local :=
  { locals := Function.update cfg.locals i (M.stepLocal i (cfg.locals i) cfg.heap)
    heap := M.stepHeap i (cfg.locals i) cfg.heap }

def stepEvent (M : SharedMachine n Heap Local)
    (cfg : MachineConfig n Heap Local) (i : Fin n) : MachineEvent n :=
  { actor := i
    decision? := M.stepDecision i (cfg.locals i) cfg.heap }

def runConfig (M : SharedMachine n Heap Local) (cfg : MachineConfig n Heap Local) :
    List (Fin n) → MachineConfig n Heap Local
  | [] => cfg
  | i :: rest => M.runConfig (M.stepConfig cfg i) rest

def runEvents (M : SharedMachine n Heap Local) (cfg : MachineConfig n Heap Local) :
    List (Fin n) → List (MachineEvent n)
  | [] => []
  | i :: rest => M.stepEvent cfg i :: M.runEvents (M.stepConfig cfg i) rest

theorem runConfig_append (M : SharedMachine n Heap Local) :
    ∀ (cfg : MachineConfig n Heap Local) (π₁ π₂ : List (Fin n)),
      M.runConfig cfg (π₁ ++ π₂) = M.runConfig (M.runConfig cfg π₁) π₂
  | _, [], _ => rfl
  | cfg, i :: rest, π₂ => M.runConfig_append (M.stepConfig cfg i) rest π₂

theorem runEvents_append (M : SharedMachine n Heap Local) :
    ∀ (cfg : MachineConfig n Heap Local) (π₁ π₂ : List (Fin n)),
      M.runEvents cfg (π₁ ++ π₂) =
        M.runEvents cfg π₁ ++ M.runEvents (M.runConfig cfg π₁) π₂
  | _, [], _ => rfl
  | cfg, i :: rest, π₂ => by
      change M.stepEvent cfg i :: M.runEvents (M.stepConfig cfg i) (rest ++ π₂) =
        M.stepEvent cfg i :: (M.runEvents (M.stepConfig cfg i) rest ++
          M.runEvents (M.runConfig (M.stepConfig cfg i) rest) π₂)
      rw [M.runEvents_append (M.stepConfig cfg i) rest π₂]

theorem actor_mem_of_mem_runEvents (M : SharedMachine n Heap Local) :
    ∀ {cfg : MachineConfig n Heap Local} {π : List (Fin n)} {e : MachineEvent n},
      e ∈ M.runEvents cfg π → e.actor ∈ π
  | _, [], _, h => by cases h
  | cfg, i :: rest, e, h => by
      simp only [runEvents, List.mem_cons] at h ⊢
      rcases h with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (M.actor_mem_of_mem_runEvents hrest)

theorem runConfig_locals_of_not_mem (M : SharedMachine n Heap Local) :
    ∀ {cfg : MachineConfig n Heap Local} {π : List (Fin n)} {k : Fin n},
      (∀ a ∈ π, a ≠ k) → (M.runConfig cfg π).locals k = cfg.locals k
  | _, [], _, _ => rfl
  | cfg, i :: rest, k, h => by
      have hik : i ≠ k := h i (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ a ∈ rest, a ≠ k := fun a ha => h a (List.mem_cons.mpr (Or.inr ha))
      change (M.runConfig (M.stepConfig cfg i) rest).locals k = cfg.locals k
      rw [M.runConfig_locals_of_not_mem hrest]
      simp [stepConfig, Function.update_of_ne (Ne.symm hik)]

def execConfig (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (σ : Schedule n) : ℕ → MachineConfig n Heap Local
  | 0 => M.initConfig inputs
  | t + 1 => M.stepConfig (M.execConfig inputs σ t) (σ t)

def execEvent (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (σ : Schedule n) (t : ℕ) : MachineEvent n :=
  M.stepEvent (M.execConfig inputs σ t) (σ t)

def execDecision (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (σ : Schedule n) (t : ℕ) : Option Bool :=
  (M.execEvent inputs σ t).decision?

theorem runConfig_take (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (σ : Schedule n) :
    ∀ k : ℕ, M.runConfig (M.initConfig inputs) (Schedule.take σ k) = M.execConfig inputs σ k
  | 0 => rfl
  | k + 1 => by
      change M.runConfig (M.initConfig inputs) (Schedule.take σ k ++ [σ k]) =
        M.stepConfig (M.execConfig inputs σ k) (σ k)
      rw [M.runConfig_append, M.runConfig_take inputs σ k]
      rfl

theorem runEvents_take_succ (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (σ : Schedule n) (k : ℕ) :
    M.runEvents (M.initConfig inputs) (Schedule.take σ (k + 1)) =
      M.runEvents (M.initConfig inputs) (Schedule.take σ k) ++ [M.execEvent inputs σ k] := by
  change M.runEvents (M.initConfig inputs) (Schedule.take σ k ++ [σ k]) = _
  rw [M.runEvents_append, M.runConfig_take]
  rfl

theorem execEvent_mem_runEvents_take (M : SharedMachine n Heap Local)
    (inputs : Fin n → Bool) (σ : Schedule n) :
    ∀ {t k : ℕ}, t < k →
      M.execEvent inputs σ t ∈ M.runEvents (M.initConfig inputs) (Schedule.take σ k)
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | t, k + 1, h => by
      rw [M.runEvents_take_succ, List.mem_append]
      by_cases hlt : t < k
      · exact Or.inl (M.execEvent_mem_runEvents_take inputs σ hlt)
      · have heq : t = k := by omega
        subst heq
        exact Or.inr (List.mem_singleton.mpr rfl)

theorem mem_runEvents_take_iff (M : SharedMachine n Heap Local)
    (inputs : Fin n → Bool) (σ : Schedule n) (e : MachineEvent n) :
    ∀ k : ℕ,
      e ∈ M.runEvents (M.initConfig inputs) (Schedule.take σ k) ↔
        ∃ t < k, M.execEvent inputs σ t = e
  | 0 => by
      constructor
      · intro h; cases h
      · rintro ⟨t, ht, _⟩; exact absurd ht (Nat.not_lt_zero _)
  | k + 1 => by
      rw [M.runEvents_take_succ, List.mem_append, List.mem_singleton,
        M.mem_runEvents_take_iff inputs σ e k]
      constructor
      · rintro (⟨t, ht, rfl⟩ | rfl)
        · exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        by_cases hlt : t < k
        · exact Or.inl ⟨t, hlt, rfl⟩
        · have heq : t = k := by omega
          subst heq
          exact Or.inr rfl

/-- Decision `b` is emitted during finite schedule `π` from `cfg`. -/
def DecidedInList (M : SharedMachine n Heap Local) (cfg : MachineConfig n Heap Local)
    (π : List (Fin n)) (b : Bool) : Prop :=
  ∃ e ∈ M.runEvents cfg π, e.decision? = some b

/-- Decision `b` is emitted during initialized finite prefix `(inputs, π)`. -/
def PrefixDecided (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π : List (Fin n)) (b : Bool) : Prop :=
  M.DecidedInList (M.initConfig inputs) π b

/-- Actor `i` emits decision `b` during initialized finite prefix `(inputs, π)`. -/
def PrefixDecidedBy (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π : List (Fin n)) (i : Fin n) (b : Bool) : Prop :=
  ∃ e ∈ M.runEvents (M.initConfig inputs) π, e.decisionOf? i = some b

theorem prefixDecided_append_right (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π τ : List (Fin n)) (b : Bool) (h : M.PrefixDecided inputs π b) :
    M.PrefixDecided inputs (π ++ τ) b := by
  rcases h with ⟨e, he, hdec⟩
  refine ⟨e, ?_, hdec⟩
  rw [M.runEvents_append]
  exact List.mem_append.mpr (Or.inl he)

theorem prefixDecided_of_suffix (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π τ : List (Fin n)) (b : Bool)
    (h : M.DecidedInList (M.runConfig (M.initConfig inputs) π) τ b) :
    M.PrefixDecided inputs (π ++ τ) b := by
  rcases h with ⟨e, he, hdec⟩
  refine ⟨e, ?_, hdec⟩
  rw [M.runEvents_append]
  exact List.mem_append.mpr (Or.inr he)

/-- Schedule-level wait-free binary agreement specification. -/
structure WaitFreeAgreementSpec (M : SharedMachine n Heap Local) : Prop where
  agreement :
    ∀ (inputs : Fin n → Bool) (π : List (Fin n)) (b₁ b₂ : Bool),
      M.PrefixDecided inputs π b₁ →
      M.PrefixDecided inputs π b₂ →
      b₁ = b₂
  unanimity :
    ∀ (inputs : Fin n → Bool) (v : Bool) (π : List (Fin n)) (b : Bool),
      (∀ i : Fin n, inputs i = v) →
      M.PrefixDecided inputs π b →
      b = v
  waitFree :
    ∀ (inputs : Fin n → Bool) (σ : Schedule n) (i : Fin n),
      Cofinal σ i →
      ∃ t : ℕ, ∃ b : Bool, (M.execEvent inputs σ t).decisionOf? i = some b

/-- Two configurations agree on the entire heap and on local states of actors in `S`. -/
def ConfigAgreeOn (S : Fin n → Prop) (c₁ c₂ : MachineConfig n Heap Local) : Prop :=
  c₁.heap = c₂.heap ∧ ∀ m : Fin n, S m → c₁.locals m = c₂.locals m

theorem stepEvent_agreeOn (M : SharedMachine n Heap Local)
    {S : Fin n → Prop} {k : Fin n} (hk : S k)
    {c₁ c₂ : MachineConfig n Heap Local} (h : ConfigAgreeOn S c₁ c₂) :
    M.stepEvent c₁ k = M.stepEvent c₂ k := by
  rcases h with ⟨hheap, hloc⟩
  unfold stepEvent
  rw [hloc k hk, hheap]

theorem stepConfig_agreeOn (M : SharedMachine n Heap Local)
    {S : Fin n → Prop} {k : Fin n} (hk : S k)
    {c₁ c₂ : MachineConfig n Heap Local} (h : ConfigAgreeOn S c₁ c₂) :
    ConfigAgreeOn S (M.stepConfig c₁ k) (M.stepConfig c₂ k) := by
  rcases h with ⟨hheap, hloc⟩
  constructor
  · change M.stepHeap k (c₁.locals k) c₁.heap = M.stepHeap k (c₂.locals k) c₂.heap
    rw [hloc k hk, hheap]
  · intro m hm
    by_cases hmk : m = k
    · subst m
      simp [stepConfig, hloc k hk, hheap]
    · simp [stepConfig, Function.update_of_ne hmk, hloc m hm]

theorem runEvents_agreeOn (M : SharedMachine n Heap Local) {S : Fin n → Prop} :
    ∀ {c₁ c₂ : MachineConfig n Heap Local} {τ : List (Fin n)},
      ConfigAgreeOn S c₁ c₂ →
      (∀ k ∈ τ, S k) →
      M.runEvents c₁ τ = M.runEvents c₂ τ
  | _, _, [], _, _ => rfl
  | c₁, c₂, k :: rest, h, hτ => by
      have hk : S k := hτ k (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ m ∈ rest, S m := fun m hm => hτ m (List.mem_cons.mpr (Or.inr hm))
      change M.stepEvent c₁ k :: M.runEvents (M.stepConfig c₁ k) rest =
        M.stepEvent c₂ k :: M.runEvents (M.stepConfig c₂ k) rest
      rw [M.stepEvent_agreeOn hk h, M.runEvents_agreeOn (M.stepConfig_agreeOn hk h) hrest]

def CanDecide (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π : List (Fin n)) (b : Bool) : Prop :=
  ∃ τ : List (Fin n), M.PrefixDecided inputs (π ++ τ) b

def Valent (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π : List (Fin n)) (v : Bool) : Prop :=
  M.CanDecide inputs π v ∧ ∀ b : Bool, M.CanDecide inputs π b → b = v

def Univalent (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π : List (Fin n)) : Prop :=
  ∃ v : Bool, M.Valent inputs π v

def Bivalent (M : SharedMachine n Heap Local) (inputs : Fin n → Bool)
    (π : List (Fin n)) : Prop :=
  M.CanDecide inputs π false ∧ M.CanDecide inputs π true

theorem valent_of_prefixDecided (M : SharedMachine n Heap Local)
    (spec : M.WaitFreeAgreementSpec) {inputs : Fin n → Bool} {π : List (Fin n)} {v : Bool}
    (hdec : M.PrefixDecided inputs π v) :
    M.Valent inputs π v := by
  constructor
  · refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact hdec
  · rintro b ⟨τ, hb⟩
    exact spec.agreement inputs (π ++ τ) b v hb (M.prefixDecided_append_right inputs π τ v hdec)

theorem not_prefixDecided_of_bivalent (M : SharedMachine n Heap Local)
    (spec : M.WaitFreeAgreementSpec) {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : M.Bivalent inputs π) (b : Bool) :
    ¬ M.PrefixDecided inputs π b := by
  intro hdec
  have hval := M.valent_of_prefixDecided spec hdec
  have hf : false = b := hval.2 false hbiv.1
  have ht : true = b := hval.2 true hbiv.2
  rw [← hf] at ht
  cases ht

/-- If actor `i` has not decided during prefix `π`, any decision by `i` in `prepend π σ`
occurs in a finite suffix of `σ`. -/
theorem exists_suffix_decision_by_actor (M : SharedMachine n Heap Local)
    (inputs : Fin n → Bool) (π : List (Fin n)) (σ : Schedule n)
    {i : Fin n} {t : ℕ} {b : Bool}
    (hnodec : ∀ v : Bool, ¬ M.PrefixDecidedBy inputs π i v)
    (hdec_of : (M.execEvent inputs (Schedule.prepend π σ) t).decisionOf? i = some b) :
    ∃ m : ℕ, M.DecidedInList (M.runConfig (M.initConfig inputs) π) (Schedule.take σ (m + 1)) b := by
  have hdec_val : (M.execEvent inputs (Schedule.prepend π σ) t).decision? = some b :=
    MachineEvent.decision?_of_decisionOf? hdec_of
  have hge : π.length ≤ t := by
    by_contra hnotle
    have hlt : t < π.length := Nat.not_le.mp hnotle
    have hmem : M.execEvent inputs (Schedule.prepend π σ) t ∈
        M.runEvents (M.initConfig inputs) (Schedule.take (Schedule.prepend π σ) π.length) :=
      M.execEvent_mem_runEvents_take inputs (Schedule.prepend π σ) hlt
    rw [Schedule.take_prepend_length] at hmem
    exact hnodec b ⟨M.execEvent inputs (Schedule.prepend π σ) t, hmem, hdec_of⟩
  let m : ℕ := t - π.length
  have ht_lt : t < π.length + (m + 1) := by omega
  have hmem : M.execEvent inputs (Schedule.prepend π σ) t ∈
      M.runEvents (M.initConfig inputs)
        (Schedule.take (Schedule.prepend π σ) (π.length + (m + 1))) :=
    M.execEvent_mem_runEvents_take inputs (Schedule.prepend π σ) ht_lt
  rw [Schedule.take_prepend_add, M.runEvents_append] at hmem
  rcases List.mem_append.mp hmem with hleft | hright
  · exact False.elim (hnodec b ⟨M.execEvent inputs (Schedule.prepend π σ) t, hleft, hdec_of⟩)
  · exact ⟨m, M.execEvent inputs (Schedule.prepend π σ) t, hright, hdec_val⟩

theorem exists_canDecide (M : SharedMachine n Heap Local) (hn : 0 < n)
    (spec : M.WaitFreeAgreementSpec) (inputs : Fin n → Bool) (π : List (Fin n)) :
    ∃ b : Bool, M.CanDecide inputs π b := by
  let i : Fin n := ⟨0, hn⟩
  let actors := List.finRange n
  have hlen : 0 < actors.length := by simpa [actors] using hn
  let cycle := Schedule.cycle actors hlen
  let σ := Schedule.prepend π cycle
  have fair : Cofinal σ i :=
    cofinal_prepend π (Schedule.cycle_cofinal hlen (List.mem_finRange i))
  obtain ⟨t, b, hdec_of⟩ := spec.waitFree inputs σ i fair
  have hdec_val : (M.execEvent inputs σ t).decision? = some b :=
    MachineEvent.decision?_of_decisionOf? hdec_of
  by_cases hlt : t < π.length
  · have hmem : M.execEvent inputs σ t ∈
        M.runEvents (M.initConfig inputs) (Schedule.take σ π.length) :=
      M.execEvent_mem_runEvents_take inputs σ hlt
    rw [Schedule.take_prepend_length] at hmem
    refine ⟨b, [], ?_⟩
    rw [List.append_nil]
    exact ⟨M.execEvent inputs σ t, hmem, hdec_val⟩
  · have hge : π.length ≤ t := Nat.not_lt.mp hlt
    let m : ℕ := t - π.length
    have ht_lt : t < π.length + (m + 1) := by omega
    have hmem : M.execEvent inputs σ t ∈
        M.runEvents (M.initConfig inputs) (Schedule.take σ (π.length + (m + 1))) :=
      M.execEvent_mem_runEvents_take inputs σ ht_lt
    rw [Schedule.take_prepend_add] at hmem
    exact ⟨b, Schedule.take cycle (m + 1), M.execEvent inputs σ t, hmem, hdec_val⟩

/-- Every initialized prefix is either univalent or bivalent. -/
theorem bivalent_or_univalent (M : SharedMachine n Heap Local) (hn : 0 < n)
    (spec : M.WaitFreeAgreementSpec) (inputs : Fin n → Bool) (π : List (Fin n)) :
    M.Univalent inputs π ∨ M.Bivalent inputs π := by
  by_cases hf : M.CanDecide inputs π false
  · by_cases ht : M.CanDecide inputs π true
    · exact Or.inr ⟨hf, ht⟩
    · refine Or.inl ⟨false, hf, ?_⟩
      intro b hb
      cases b with
      | false => rfl
      | true => exact False.elim (ht hb)
  · by_cases ht : M.CanDecide inputs π true
    · refine Or.inl ⟨true, ht, ?_⟩
      intro b hb
      cases b with
      | false => exact False.elim (hf hb)
      | true => rfl
    · obtain ⟨b, hb⟩ := M.exists_canDecide hn spec inputs π
      cases b with
      | false => exact False.elim (hf hb)
      | true => exact False.elim (ht hb)

/-- For `n ≥ 2`, there exists a bivalent initial configuration. -/
theorem exists_bivalent_init (M : SharedMachine n Heap Local) (hn : 2 ≤ n)
    (spec : M.WaitFreeAgreementSpec) :
    ∃ inputs : Fin n → Bool, M.Bivalent inputs [] := by
  have hn0 : 0 < n := by omega
  by_contra hnobiv
  have huniv : ∀ k : ℕ, M.Univalent (inputChain n k) [] := by
    intro k
    rcases M.bivalent_or_univalent hn0 spec (inputChain n k) [] with h | hb
    · exact h
    · exact False.elim (hnobiv ⟨inputChain n k, hb⟩)
  have hval0 : M.Valent (inputChain n 0) [] false := by
    obtain ⟨b, hb⟩ := M.exists_canDecide hn0 spec (inputChain n 0) []
    have huniq : ∀ v : Bool, M.CanDecide (inputChain n 0) [] v → v = false := by
      rintro v ⟨τ, hdec⟩
      exact spec.unanimity (inputChain n 0) false ([] ++ τ) v (inputChain_zero n) hdec
    have hbf : b = false := huniq b hb
    subst hbf
    exact ⟨hb, huniq⟩
  have hvaln : M.Valent (inputChain n n) [] true := by
    obtain ⟨b, hb⟩ := M.exists_canDecide hn0 spec (inputChain n n) []
    have huniq : ∀ v : Bool, M.CanDecide (inputChain n n) [] v → v = true := by
      rintro v ⟨τ, hdec⟩
      exact spec.unanimity (inputChain n n) true ([] ++ τ) v (inputChain_self n) hdec
    have hbt : b = true := huniq b hb
    subst hbt
    exact ⟨hb, huniq⟩
  have hnot_valn_false : ¬ M.Valent (inputChain n n) [] false := by
    intro hf
    have hft : false = true := hvaln.2 false hf.1
    cases hft
  obtain ⟨k, hk, hkf, hknext_not_f⟩ :=
    exists_nat_transition (Q := fun m => M.Valent (inputChain n m) [] false)
      n hval0 hnot_valn_false
  have hknext_t : M.Valent (inputChain n (k + 1)) [] true := by
    obtain ⟨v, hv⟩ := huniv (k + 1)
    cases v with
    | false => exact False.elim (hknext_not_f hv)
    | true => exact hv
  let i : Fin n := ⟨k, hk⟩
  obtain ⟨j, hji⟩ := exists_other_actor hn i
  have hagree :
      ConfigAgreeOn (fun m => m ≠ i)
        (M.initConfig (inputChain n k))
        (M.initConfig (inputChain n (k + 1))) := by
    constructor
    · rfl
    · intro m hm
      change M.initLocal m (inputChain n k m) = M.initLocal m (inputChain n (k + 1) m)
      rw [inputChain_eq_of_ne hk hm]
  have hnodec : ∀ b : Bool, ¬ M.PrefixDecidedBy (inputChain n k) [] j b := by
    rintro b ⟨e, he, _⟩
    cases he
  let actors := (List.finRange n).filter (· ≠ i)
  have mem (r : Fin n) : r ∈ actors ↔ r ≠ i := by simp [actors]
  have hlen : 0 < actors.length := List.length_pos_of_mem ((mem j).2 hji)
  let cycle := Schedule.cycle actors hlen
  have fair_j : Cofinal (Schedule.prepend [] cycle) j :=
    cofinal_prepend [] (Schedule.cycle_cofinal hlen ((mem j).2 hji))
  obtain ⟨t, b, hb⟩ := spec.waitFree (inputChain n k) (Schedule.prepend [] cycle) j fair_j
  obtain ⟨m, hdec_k⟩ := M.exists_suffix_decision_by_actor (inputChain n k) [] cycle hnodec hb
  let suffix := Schedule.take cycle (m + 1)
  have hrep_ne : ∀ r ∈ suffix, r ≠ i := by
    intro r hr
    obtain ⟨s, rfl⟩ := Schedule.take_mem hr
    exact (mem _).1 (Schedule.cycle_mem actors hlen s)
  have hdec_k1 : M.DecidedInList (M.initConfig (inputChain n (k + 1))) suffix b := by
    rcases hdec_k with ⟨e, he, hval⟩
    refine ⟨e, ?_, hval⟩
    rw [← M.runEvents_agreeOn hagree hrep_ne]
    exact he
  have hbf : b = false := hkf.2 b ⟨suffix, hdec_k⟩
  have hbt : b = true := hknext_t.2 b ⟨suffix, hdec_k1⟩
  rw [hbf] at hbt
  cases hbt

private theorem no_always_bivalent_extension (M : SharedMachine n Heap Local)
    (spec : M.WaitFreeAgreementSpec) (inputs : Fin n → Bool) (hinit : M.Bivalent inputs [])
    (hstep : ∀ π : List (Fin n), M.Bivalent inputs π → ∃ i : Fin n, M.Bivalent inputs (π ++ [i])) :
    False := by
  let nextActor : { π : List (Fin n) // M.Bivalent inputs π } → Fin n :=
    fun p => Classical.choose (hstep p.1 p.2)
  let stepBiv :
      { π : List (Fin n) // M.Bivalent inputs π } →
      { π : List (Fin n) // M.Bivalent inputs π } :=
    fun p => ⟨p.1 ++ [nextActor p], Classical.choose_spec (hstep p.1 p.2)⟩
  let chain : ℕ → { π : List (Fin n) // M.Bivalent inputs π } :=
    iterNatStep ⟨[], hinit⟩ stepBiv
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
  have hdec_val : (M.execEvent inputs σ t).decision? = some b :=
    MachineEvent.decision?_of_decisionOf? hdec_of
  have hmem : M.execEvent inputs σ t ∈
      M.runEvents (M.initConfig inputs) (Schedule.take σ (t + 1)) :=
    M.execEvent_mem_runEvents_take inputs σ (Nat.lt_succ_self t)
  have hbiv : M.Bivalent inputs (Schedule.take σ (t + 1)) := by
    rw [htake (t + 1)]
    exact (chain (t + 1)).2
  exact M.not_prefixDecided_of_bivalent spec hbiv b ⟨M.execEvent inputs σ t, hmem, hdec_val⟩

/-- From a bivalent initial configuration, some reachable critical bivalent prefix has
all one-step extensions univalent. -/
theorem exists_critical_prefix (M : SharedMachine n Heap Local) (hn : 0 < n)
    (spec : M.WaitFreeAgreementSpec) (inputs : Fin n → Bool) (hinit : M.Bivalent inputs []) :
    ∃ π : List (Fin n), M.Bivalent inputs π ∧ ∀ i : Fin n, M.Univalent inputs (π ++ [i]) := by
  by_contra hno
  have hstep :
      ∀ π : List (Fin n), M.Bivalent inputs π → ∃ i : Fin n, M.Bivalent inputs (π ++ [i]) := by
    intro π hbiv
    by_contra hnochild
    apply hno
    refine ⟨π, hbiv, ?_⟩
    intro i
    rcases M.bivalent_or_univalent hn spec inputs (π ++ [i]) with huniv | hbiv_i
    · exact huniv
    · exact False.elim (hnochild ⟨i, hbiv_i⟩)
  exact M.no_always_bivalent_extension spec inputs hinit hstep

/-- A critical bivalent prefix admits two actors with opposite child valences. -/
theorem exists_opposite_valent_children (M : SharedMachine n Heap Local)
    (spec : M.WaitFreeAgreementSpec) {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : M.Bivalent inputs π) (hcrit : ∀ i : Fin n, M.Univalent inputs (π ++ [i])) :
    ∃ i j : Fin n, i ≠ j ∧ M.Valent inputs (π ++ [i]) false ∧ M.Valent inputs (π ++ [j]) true := by
  rcases hbiv.1 with ⟨τ₀, hτ₀⟩
  cases τ₀ with
  | nil =>
      rw [List.append_nil] at hτ₀
      exact False.elim (M.not_prefixDecided_of_bivalent spec hbiv false hτ₀)
  | cons i rest₀ =>
      rcases hbiv.2 with ⟨τ₁, hτ₁⟩
      cases τ₁ with
      | nil =>
          rw [List.append_nil] at hτ₁
          exact False.elim (M.not_prefixDecided_of_bivalent spec hbiv true hτ₁)
      | cons j rest₁ =>
          have hcan_i : M.CanDecide inputs (π ++ [i]) false := by
            refine ⟨rest₀, ?_⟩
            simpa [List.append_assoc] using hτ₀
          have hcan_j : M.CanDecide inputs (π ++ [j]) true := by
            refine ⟨rest₁, ?_⟩
            simpa [List.append_assoc] using hτ₁
          have hval_i : M.Valent inputs (π ++ [i]) false := by
            obtain ⟨v, hv⟩ := hcrit i
            have hvf : false = v := hv.2 false hcan_i
            subst hvf
            exact hv
          have hval_j : M.Valent inputs (π ++ [j]) true := by
            obtain ⟨v, hv⟩ := hcrit j
            have hvt : true = v := hv.2 true hcan_j
            subst hvt
            exact hv
          have hij : i ≠ j := by
            intro heq
            subst heq
            have hft : false = true := hval_j.2 false hval_i.1
            cases hft
          exact ⟨i, j, hij, hval_i, hval_j⟩

/-- Solo-replay contradiction at a critical prefix: if two short extensions of a bivalent
prefix `π` starting with opposite-valent children `i` and `j` avoid actor `k` and reach
equal heaps, then running `k` solo from both yields a contradiction. -/
theorem solo_replay_contradiction (M : SharedMachine n Heap Local)
    (spec : M.WaitFreeAgreementSpec) {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : M.Bivalent inputs π) {i j k : Fin n}
    (hval_i : M.Valent inputs (π ++ [i]) false) (hval_j : M.Valent inputs (π ++ [j]) true)
    {β₁ β₂ : List (Fin n)}
    (hα₁ : ∀ a ∈ i :: β₁, a ≠ k) (hα₂ : ∀ a ∈ j :: β₂, a ≠ k)
    (hheap : (M.runConfig (M.runConfig (M.initConfig inputs) π) (i :: β₁)).heap =
      (M.runConfig (M.runConfig (M.initConfig inputs) π) (j :: β₂)).heap) :
    False := by
  let c := M.runConfig (M.initConfig inputs) π
  let α₁ := i :: β₁
  let α₂ := j :: β₂
  have hnodec : ∀ v : Bool, ¬ M.PrefixDecidedBy inputs (π ++ α₁) k v := by
    rintro v ⟨e, he, hof⟩
    rw [M.runEvents_append] at he
    rcases List.mem_append.mp he with hleft | hright
    · exact M.not_prefixDecided_of_bivalent spec hbiv v
        ⟨e, hleft, MachineEvent.decision?_of_decisionOf? hof⟩
    · have hact : e.actor ∈ α₁ := M.actor_mem_of_mem_runEvents hright
      exact hα₁ e.actor hact (MachineEvent.actor_of_decisionOf? hof)
  obtain ⟨t, b, hdec_of⟩ :=
    spec.waitFree inputs (Schedule.prepend (π ++ α₁) (Schedule.const k)) k
      (cofinal_prepend_const (π ++ α₁) k)
  obtain ⟨m, hdec_suf⟩ :=
    M.exists_suffix_decision_by_actor inputs (π ++ α₁) (Schedule.const k) hnodec hdec_of
  have hdec₁ : M.DecidedInList (M.runConfig c α₁) (List.replicate (m + 1) k) b := by
    have htmp : M.DecidedInList (M.runConfig (M.initConfig inputs) (π ++ α₁))
        (List.replicate (m + 1) k) b := by
      simpa [Schedule.take_const] using hdec_suf
    simpa [c, M.runConfig_append] using htmp
  have hagree : ConfigAgreeOn (fun r => r = k) (M.runConfig c α₁) (M.runConfig c α₂) := by
    refine ⟨hheap, ?_⟩
    intro r hr
    subst hr
    rw [M.runConfig_locals_of_not_mem hα₁, M.runConfig_locals_of_not_mem hα₂]
  have hrep_eq : ∀ r ∈ List.replicate (m + 1) k, r = k := fun _ hr => eq_of_mem_replicate hr
  have hdec₂ : M.DecidedInList (M.runConfig c α₂) (List.replicate (m + 1) k) b := by
    rcases hdec₁ with ⟨e, he, hval⟩
    refine ⟨e, ?_, hval⟩
    rw [← M.runEvents_agreeOn hagree hrep_eq]
    exact he
  have hpref₁ : M.PrefixDecided inputs ((π ++ α₁) ++ List.replicate (m + 1) k) b := by
    apply M.prefixDecided_of_suffix
    simpa [c, M.runConfig_append] using hdec₁
  have hpref₂ : M.PrefixDecided inputs ((π ++ α₂) ++ List.replicate (m + 1) k) b := by
    apply M.prefixDecided_of_suffix
    simpa [c, M.runConfig_append] using hdec₂
  have hcan_i : M.CanDecide inputs (π ++ [i]) b := by
    refine ⟨β₁ ++ List.replicate (m + 1) k, ?_⟩
    simpa [α₁, List.append_assoc] using hpref₁
  have hcan_j : M.CanDecide inputs (π ++ [j]) b := by
    refine ⟨β₂ ++ List.replicate (m + 1) k, ?_⟩
    simpa [α₂, List.append_assoc] using hpref₂
  have hbf : b = false := hval_i.2 b hcan_i
  have hbt : b = true := hval_j.2 b hcan_j
  rw [hbf] at hbt
  cases hbt

/-- Pairwise heap commutation or overwrite property on a `SharedMachine`. -/
def CommutesOrOverwrites (M : SharedMachine n Heap Local) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ (sᵢ sⱼ : Local),
    (∀ h : Heap, M.stepHeap j sⱼ (M.stepHeap i sᵢ h) = M.stepHeap i sᵢ (M.stepHeap j sⱼ h)) ∨
    (∀ h : Heap, M.stepHeap j sⱼ (M.stepHeap i sᵢ h) = M.stepHeap j sⱼ h) ∨
    (∀ h : Heap, M.stepHeap i sᵢ (M.stepHeap j sⱼ h) = M.stepHeap i sᵢ h)

/-- Core `n ≥ 3` wait-free binary agreement impossibility for any `SharedMachine` whose
distinct-actor heap transitions pairwise commute or overwrite one another. -/
theorem impossibility_of_commutesOrOverwrites (M : SharedMachine n Heap Local)
    (hn : 3 ≤ n) (hco : M.CommutesOrOverwrites) :
    ¬ M.WaitFreeAgreementSpec := by
  intro spec
  obtain ⟨inputs, hinit⟩ := M.exists_bivalent_init (by omega) spec
  obtain ⟨π, hbiv, hcrit⟩ := M.exists_critical_prefix (by omega) spec inputs hinit
  obtain ⟨i, j, hij, hval_i, hval_j⟩ := M.exists_opposite_valent_children spec hbiv hcrit
  obtain ⟨k, hki, hkj⟩ := exists_third_actor hn i j
  let c := M.runConfig (M.initConfig inputs) π
  have hloc_ij : (M.stepConfig c i).locals j = c.locals j := by
    simp [stepConfig, Function.update_of_ne (Ne.symm hij)]
  have hloc_ji : (M.stepConfig c j).locals i = c.locals i := by
    simp [stepConfig, Function.update_of_ne hij]
  have hheap_ij : (M.runConfig c [i, j]).heap =
      M.stepHeap j (c.locals j) (M.stepHeap i (c.locals i) c.heap) := by
    change M.stepHeap j ((M.stepConfig c i).locals j) (M.stepHeap i (c.locals i) c.heap) = _
    rw [hloc_ij]
  have hheap_ji : (M.runConfig c [j, i]).heap =
      M.stepHeap i (c.locals i) (M.stepHeap j (c.locals j) c.heap) := by
    change M.stepHeap i ((M.stepConfig c j).locals i) (M.stepHeap j (c.locals j) c.heap) = _
    rw [hloc_ji]
  have hne_i : ∀ a ∈ [i], a ≠ k := by
    intro a ha
    have : a = i := List.mem_singleton.mp ha
    subst this
    exact Ne.symm hki
  have hne_j : ∀ a ∈ [j], a ≠ k := by
    intro a ha
    have : a = j := List.mem_singleton.mp ha
    subst this
    exact Ne.symm hkj
  have hne_ij : ∀ a ∈ [i, j], a ≠ k := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Ne.symm hki
    · exact Ne.symm hkj
  have hne_ji : ∀ a ∈ [j, i], a ≠ k := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Ne.symm hkj
    · exact Ne.symm hki
  rcases hco i j hij (c.locals i) (c.locals j) with hcomm | hji_ow | hij_ow
  · exact M.solo_replay_contradiction spec hbiv hval_i hval_j hne_ij hne_ji
      (by rw [hheap_ij, hheap_ji, hcomm c.heap])
  · exact M.solo_replay_contradiction spec hbiv hval_i hval_j hne_ij hne_j
      (by rw [hheap_ij, hji_ow c.heap]; rfl)
  · exact M.solo_replay_contradiction spec hbiv hval_i hval_j hne_i hne_ji
      (by rw [hheap_ji, hij_ow c.heap]; rfl)

/-! ## Connection to the §12.1 Stopping Agreement Trace Contract -/

section StoppingContract

open IOA

variable {n : ℕ} {Heap Local : Type}

/-- Realize a `SharedMachine` as a `StoppingSchedule.Machine`. -/
def stoppingMachine (M : SharedMachine n Heap Local) :
    StoppingSchedule.Machine n (MachineConfig n Heap Local) where
  initial := M.initConfig
  receive c i b := { c with locals := Function.update c.locals i (M.initLocal i b) }
  advance := M.stepConfig
  output c i := M.stepDecision i (c.locals i) c.heap
  receive_initial := by
    intro inputs i b
    apply MachineConfig.ext
    · funext j
      by_cases h : j = i
      · subst j
        simp [SharedMachine.initConfig]
      · simp [SharedMachine.initConfig, Function.update_of_ne h]
    · rfl

theorem stoppingMachine_config (M : SharedMachine n Heap Local)
    (inputs : Fin n → Bool) (σ : Schedule n) (k : ℕ) :
    M.stoppingMachine.config inputs σ k = M.execConfig inputs σ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change M.stepConfig (M.stoppingMachine.config inputs σ k) (σ k) =
        M.stepConfig (M.execConfig inputs σ k) (σ k)
      rw [ih]

/-- §12.1 stopping agreement contract: safety on all traces and wait-free termination on
all fair traces, for well-formed users submitting at most one input per port. -/
def SolvesStoppingAgreement (M : SharedMachine n Heap Local) : Prop :=
  (∀ w, IsTrace M.stoppingMachine.system w → StoppingRMWAgreement.UserWellFormed w →
    StoppingRMWAgreement.TraceSafety w) ∧
  (∀ w, IsFairTrace M.stoppingMachine.tasks w → StoppingRMWAgreement.UserWellFormed w →
    StoppingRMWAgreement.WaitFreeTermination w)

private theorem prefix_to_schedule (M : SharedMachine n Heap Local)
    (u : Fin n → Bool) (π : List (Fin n)) (i : Fin n) (b : Bool)
    (h : M.PrefixDecided u π b) :
    ∃ r, M.execDecision u (Schedule.prepend π (Schedule.const i)) r = some b := by
  let σ := Schedule.prepend π (Schedule.const i)
  obtain ⟨e, hm, he⟩ := h
  have hs : e ∈ M.runEvents (M.initConfig u) (Schedule.take σ π.length) := by
    rwa [Schedule.take_prepend_length]
  obtain ⟨k, _, rfl⟩ := (M.mem_runEvents_take_iff u σ e π.length).1 hs
  exact ⟨k, he⟩

/-- Extract the schedule-level agreement specification from the §12.1 stopping trace contract. -/
theorem waitFreeAgreementSpec_of_solvesStoppingAgreement
    (M : SharedMachine n Heap Local) (hn : 0 < n) (h : M.SolvesStoppingAgreement) :
    M.WaitFreeAgreementSpec := by
  have contract (u : Fin n → Bool) (σ : Schedule n) :=
    M.stoppingMachine.schedule_contract h.1 h.2 u σ
  let i₀ : Fin n := ⟨0, hn⟩
  constructor
  · intro u π b₁ b₂ h₁ h₂
    let σ := Schedule.prepend π (Schedule.const i₀)
    obtain ⟨r, hr⟩ := prefix_to_schedule M u π i₀ b₁ h₁
    obtain ⟨q, hq⟩ := prefix_to_schedule M u π i₀ b₂ h₂
    apply (contract u σ).1 (r := r) (q := q)
    · rw [M.stoppingMachine_config]
      exact hr
    · rw [M.stoppingMachine_config]
      exact hq
  · intro u b π v hu hv
    let σ := Schedule.prepend π (Schedule.const i₀)
    obtain ⟨r, hr⟩ := prefix_to_schedule M u π i₀ v hv
    apply (contract u σ).2.1 (r := r) hu
    rw [M.stoppingMachine_config]
    exact hr
  · intro u σ i hi
    obtain ⟨r, he, v, hv⟩ := (contract u σ).2.2 i hi
    rw [M.stoppingMachine_config] at hv
    refine ⟨r, v, MachineEvent.decisionOf?_eq_some_iff.2 ⟨he, ?_⟩⟩
    change M.stepDecision (σ r) ((M.execConfig u σ r).locals (σ r))
      (M.execConfig u σ r).heap = some v
    rw [he]
    exact hv

/-- Stopping-contract `n ≥ 3` impossibility for any `SharedMachine` satisfying
`CommutesOrOverwrites`. -/
theorem stopping_impossibility_of_commutesOrOverwrites
    (M : SharedMachine n Heap Local) (hn : 3 ≤ n) (hco : M.CommutesOrOverwrites) :
    ¬ M.SolvesStoppingAgreement :=
  fun h => M.impossibility_of_commutesOrOverwrites hn hco
    (M.waitFreeAgreementSpec_of_solvesStoppingAgreement (by omega) h)

end StoppingContract

end SharedMachine

/-! ## Exercise 12.8: General Heterogeneous Commuting/Overwriting Atomic Cells -/

/-- Specification of a single atomic shared-memory cell.
Notice that `resp` is unrestricted: local return values observed by invoking actors may
depend arbitrarily on the old cell value (e.g., returning the old value on `swap`,
`test-and-set`, or `fetch-and-add`). -/
structure CellSpec where
  Val : Type v
  Inv : Type r
  Resp : Type s
  init : Val
  resp : Inv → Val → Resp
  update : Inv → Val → Val

/-- **Exercise 12.8 condition** (Lynch 1996, §12.4): for every pair of invocations `a, b`
on the same cell, either their heap updates commute for all old values, or one overwrites
the other for all old values. -/
def CellSpec.CommutesOrOverwrites (C : CellSpec.{v, r, s}) : Prop :=
  ∀ (a b : C.Inv),
    (∀ x : C.Val, C.update b (C.update a x) = C.update a (C.update b x)) ∨
    (∀ x : C.Val, C.update b (C.update a x) = C.update b x) ∨
    (∀ x : C.Val, C.update a (C.update b x) = C.update a x)

/-- Restrict a cell to an arbitrary subset of allowed invocations. -/
def CellSpec.restrictInv (C : CellSpec.{v, r, s}) (Allowed : C.Inv → Prop) : CellSpec.{v, r, s} where
  Val := C.Val
  Inv := { inv : C.Inv // Allowed inv }
  Resp := C.Resp
  init := C.init
  resp inv old := C.resp inv.1 old
  update inv old := C.update inv.1 old

theorem CellSpec.restrictInv_commutesOrOverwrites (C : CellSpec.{v, r, s})
    (Allowed : C.Inv → Prop) (h : C.CommutesOrOverwrites) :
    (C.restrictInv Allowed).CommutesOrOverwrites :=
  fun a b => h a.1 b.1

/-- Dependent heap type for a heterogeneous family of cells indexed by `Addr`. -/
abbrev CellHeap {Addr : Type u} (cells : Addr → CellSpec.{v, r, s}) :=
  ∀ a : Addr, (cells a).Val

/-- Atomic step request over a heterogeneous cell family. -/
inductive CellOp {Addr : Type u} (cells : Addr → CellSpec.{v, r, s}) (Local : Type w) where
  | invoke (addr : Addr) (inv : (cells addr).Inv) (next : (cells addr).Resp → Local)
  | decide (val : Bool) (next : Local)
  | noop (next : Local)

/-- Deterministic input-first total-step program over a heterogeneous cell family. -/
structure CellProgram (n : ℕ) {Addr : Type u} (cells : Addr → CellSpec.{v, r, s})
    (Local : Type w) where
  initState : Fin n → Bool → Local
  stepOp : Fin n → Local → CellOp cells Local

def CellProgram.toMachine {n : ℕ} {Addr : Type u} [DecidableEq Addr]
    {cells : Addr → CellSpec.{v, r, s}} {Local : Type w}
    (P : CellProgram n cells Local) :
    SharedMachine n (CellHeap cells) Local where
  initLocal := P.initState
  initHeap := fun a => (cells a).init
  stepLocal i s h :=
    match P.stepOp i s with
    | .invoke a inv next => next ((cells a).resp inv (h a))
    | .decide _ next => next
    | .noop next => next
  stepHeap i s h :=
    match P.stepOp i s with
    | .invoke a inv _ => updateCell h a ((cells a).update inv (h a))
    | .decide _ _ => h
    | .noop _ => h
  stepDecision i s _ :=
    match P.stepOp i s with
    | .decide b _ => some b
    | _ => none

def CellProgram.SolvesStoppingAgreement {n : ℕ} {Addr Local : Type} [DecidableEq Addr]
    {cells : Addr → CellSpec.{0, 0, 0}} (P : CellProgram n cells Local) : Prop :=
  P.toMachine.SolvesStoppingAgreement

/-- Per-cell commute-or-overwrite lifts to pairwise heap commutation or overwrite for
distinct-actor steps across any heterogeneous cell family. -/
theorem CellProgram.toMachine_commutesOrOverwrites
    {n : ℕ} {Addr : Type u} [DecidableEq Addr]
    {cells : Addr → CellSpec.{v, r, s}} {Local : Type w}
    (P : CellProgram n cells Local)
    (hcells : ∀ a : Addr, (cells a).CommutesOrOverwrites) :
    P.toMachine.CommutesOrOverwrites := by
  intro i j _ sᵢ sⱼ
  dsimp [CellProgram.toMachine]
  cases P.stepOp i sᵢ with
  | decide _ _ =>
      left; intro h; rfl
  | noop _ =>
      left; intro h; rfl
  | invoke aᵢ invᵢ _ =>
      cases P.stepOp j sⱼ with
      | decide _ _ =>
          left; intro h; rfl
      | noop _ =>
          left; intro h; rfl
      | invoke aⱼ invⱼ _ =>
          by_cases ha : aᵢ = aⱼ
          · subst ha
            rcases hcells aᵢ invᵢ invⱼ with hcomm | hji | hij
            · left
              intro h
              dsimp only
              rw [updateCell_same, updateCell_same, updateCell_overwrite,
                updateCell_overwrite, hcomm]
            · right; left
              intro h
              dsimp only
              rw [updateCell_same, updateCell_overwrite, hji]
            · right; right
              intro h
              dsimp only
              rw [updateCell_same, updateCell_overwrite, hij]
          · left
            intro h
            dsimp only
            rw [updateCell_ne h (Ne.symm ha), updateCell_ne h ha, updateCell_comm h ha]

/-- **Exercise 12.8** (core schedule-level form): for `n ≥ 3`, no deterministic wait-free
binary agreement program exists over any heterogeneous family of cells whose same-cell
invocations pairwise commute or overwrite. -/
theorem core_exercise_12_8 {n : ℕ} {Addr : Type u} [DecidableEq Addr]
    {cells : Addr → CellSpec.{v, r, s}} {Local : Type w}
    (hcells : ∀ a : Addr, (cells a).CommutesOrOverwrites) (hn : 3 ≤ n) :
    ¬ ∃ P : CellProgram n cells Local, P.toMachine.WaitFreeAgreementSpec := by
  rintro ⟨P, hP⟩
  exact P.toMachine.impossibility_of_commutesOrOverwrites hn
    (P.toMachine_commutesOrOverwrites hcells) hP

/-- **Exercise 12.8** (§12.1 stopping trace contract): for `n ≥ 3`, no deterministic
wait-free binary agreement program solves stopping agreement using any heterogeneous
family of cells whose same-cell invocations pairwise commute or overwrite. -/
theorem exercise_12_8_impossibility {n : ℕ} {Addr Local : Type} [DecidableEq Addr]
    (cells : Addr → CellSpec.{0, 0, 0})
    (hcells : ∀ a : Addr, (cells a).CommutesOrOverwrites) (hn : 3 ≤ n) :
    ¬ ∃ P : CellProgram n cells Local, P.SolvesStoppingAgreement := by
  rintro ⟨P, hP⟩
  exact P.toMachine.stopping_impossibility_of_commutesOrOverwrites hn
    (P.toMachine_commutesOrOverwrites hcells) hP

/-! ## Exercise 12.9 and Theorem 12.11: Named Atomic Primitives -/

/-- Per-address cell data for Theorem 12.11: an arbitrary value carrier `Val`, initial value
`init`, designated test-and-set value `one`, and commutative associative addition `add`.
(Any inhabited cell type not using `fetch-and-add` embeds trivially via `fun _ _ => init`.) -/
structure AdditiveCell where
  Val : Type v
  init : Val
  one : Val
  add : Val → Val → Val
  add_comm : ∀ x y : Val, add x y = add y x
  add_assoc : ∀ x y z : Val, add (add x y) z = add x (add y z)

/-- The five named atomic cell invocations of Lynch §12.4. -/
inductive StandardInv (V : Type v) where
  | read
  | write (val : V)
  | swap (val : V)
  | testAndSet
  | fetchAndAdd (delta : V)

/-- Interpret an `AdditiveCell` as a `CellSpec` with standard outputs:
`read`, `swap`, `testAndSet`, and `fetchAndAdd` return the old value (`some old`),
while `write` installs its argument without observing the old value (`none`). -/
def AdditiveCell.toCellSpec (C : AdditiveCell.{v}) : CellSpec.{v, v, v} where
  Val := C.Val
  Inv := StandardInv C.Val
  Resp := Option C.Val
  init := C.init
  resp
    | .read, old => some old
    | .write _, _ => none
    | .swap _, old => some old
    | .testAndSet, old => some old
    | .fetchAndAdd _, old => some old
  update
    | .read, old => old
    | .write w, _ => w
    | .swap w, _ => w
    | .testAndSet, _ => C.one
    | .fetchAndAdd d, old => C.add old d

/-- Semantic correspondence with `RestrictedReadModifyWrite.swap`. -/
theorem AdditiveCell.toCellSpec_swap_eq (C : AdditiveCell.{0}) (old u : C.Val) :
    (C.toCellSpec.resp (.swap u) old, C.toCellSpec.update (.swap u) old) =
      (some ((RestrictedReadModifyWrite.swap C.init).apply u old).1,
        ((RestrictedReadModifyWrite.swap C.init).apply u old).2) := rfl

/-- Semantic correspondence with `RestrictedReadModifyWrite.testAndSet`. -/
theorem AdditiveCell.toCellSpec_testAndSet_eq (C : AdditiveCell.{0}) (old : C.Val) :
    (C.toCellSpec.resp .testAndSet old, C.toCellSpec.update .testAndSet old) =
      (some ((RestrictedReadModifyWrite.testAndSet C.init C.one).apply () old).1,
        ((RestrictedReadModifyWrite.testAndSet C.init C.one).apply () old).2) := rfl

/-- Semantic correspondence with `RestrictedReadModifyWrite.fetchAndAdd`. -/
theorem AdditiveCell.toCellSpec_fetchAndAdd_eq (C : AdditiveCell.{0}) (old d : C.Val) :
    (C.toCellSpec.resp (.fetchAndAdd d) old, C.toCellSpec.update (.fetchAndAdd d) old) =
      (some ((RestrictedReadModifyWrite.fetchAndAdd C.init C.add).apply d old).1,
        ((RestrictedReadModifyWrite.fetchAndAdd C.init C.add).apply d old).2) := rfl

/-- **Exercise 12.9** (Lynch 1996, §12.4): any cell supporting `read`, `write`, `swap`,
`test-and-set`, and commutative/associative `fetch-and-add` satisfies the commute-or-overwrite
property on all pairs of invocations. -/
theorem AdditiveCell.toCellSpec_commutesOrOverwrites (C : AdditiveCell.{v}) :
    C.toCellSpec.CommutesOrOverwrites := by
  intro a b
  cases a with
  | read =>
      left; intro x; rfl
  | write _ =>
      right; right; intro x; rfl
  | swap _ =>
      right; right; intro x; rfl
  | testAndSet =>
      right; right; intro x; rfl
  | fetchAndAdd d₁ =>
      cases b with
      | read =>
          left; intro x; rfl
      | write _ =>
          right; left; intro x; rfl
      | swap _ =>
          right; left; intro x; rfl
      | testAndSet =>
          right; left; intro x; rfl
      | fetchAndAdd d₂ =>
          left
          intro x
          change C.Val at x
          change C.add (C.add x d₁) d₂ = C.add (C.add x d₂) d₁
          rw [C.add_assoc, C.add_comm d₁ d₂, ← C.add_assoc]

/-- Direct typed step operations for heterogeneous cells supporting `read`, `write`,
`swap`, `testAndSet`, and `fetchAndAdd`. Notice that `write` takes `next : Local`
(it cannot observe the old value), whereas `read`, `swap`, `testAndSet`, and `fetchAndAdd`
take `next : (cells addr).Val → Local` (observing the old value). -/
inductive StandardOp {Addr : Type u} (cells : Addr → AdditiveCell.{v}) (Local : Type w) where
  | read (addr : Addr) (next : (cells addr).Val → Local)
  | write (addr : Addr) (val : (cells addr).Val) (next : Local)
  | swap (addr : Addr) (val : (cells addr).Val) (next : (cells addr).Val → Local)
  | testAndSet (addr : Addr) (next : (cells addr).Val → Local)
  | fetchAndAdd (addr : Addr) (delta : (cells addr).Val) (next : (cells addr).Val → Local)
  | decide (val : Bool) (next : Local)
  | noop (next : Local)

structure StandardProgram (n : ℕ) {Addr : Type u} (cells : Addr → AdditiveCell.{v})
    (Local : Type w) where
  initState : Fin n → Bool → Local
  stepOp : Fin n → Local → StandardOp cells Local

abbrev StandardHeap {Addr : Type u} (cells : Addr → AdditiveCell.{v}) :=
  ∀ a : Addr, (cells a).Val

def StandardProgram.toMachine {n : ℕ} {Addr : Type u} [DecidableEq Addr]
    {cells : Addr → AdditiveCell.{v}} {Local : Type w}
    (P : StandardProgram n cells Local) :
    SharedMachine n (StandardHeap cells) Local where
  initLocal := P.initState
  initHeap := fun a => (cells a).init
  stepLocal i s h :=
    match P.stepOp i s with
    | .read a next => next (h a)
    | .write _ _ next => next
    | .swap a _ next => next (h a)
    | .testAndSet a next => next (h a)
    | .fetchAndAdd a _ next => next (h a)
    | .decide _ next => next
    | .noop next => next
  stepHeap i s h :=
    match P.stepOp i s with
    | .read _ _ => h
    | .write a v _ => updateCell h a v
    | .swap a v _ => updateCell h a v
    | .testAndSet a _ => updateCell h a (cells a).one
    | .fetchAndAdd a d _ => updateCell h a ((cells a).add (h a) d)
    | .decide _ _ => h
    | .noop _ => h
  stepDecision i s _ :=
    match P.stepOp i s with
    | .decide b _ => some b
    | _ => none

def StandardProgram.SolvesStoppingAgreement {n : ℕ} {Addr Local : Type} [DecidableEq Addr]
    {cells : Addr → AdditiveCell.{0}} (P : StandardProgram n cells Local) : Prop :=
  P.toMachine.SolvesStoppingAgreement

def StandardOp.toCellOp {Addr : Type u} {cells : Addr → AdditiveCell.{v}} {Local : Type w} :
    StandardOp cells Local → CellOp (fun a => (cells a).toCellSpec) Local
  | .read a next => .invoke a .read (fun r => next (r.getD (cells a).init))
  | .write a v next => .invoke a (.write v) (fun _ => next)
  | .swap a v next => .invoke a (.swap v) (fun r => next (r.getD (cells a).init))
  | .testAndSet a next => .invoke a .testAndSet (fun r => next (r.getD (cells a).init))
  | .fetchAndAdd a d next => .invoke a (.fetchAndAdd d) (fun r => next (r.getD (cells a).init))
  | .decide b next => .decide b next
  | .noop next => .noop next

def StandardProgram.toCellProgram {n : ℕ} {Addr : Type u}
    {cells : Addr → AdditiveCell.{v}} {Local : Type w}
    (P : StandardProgram n cells Local) :
    CellProgram n (fun a => (cells a).toCellSpec) Local where
  initState := P.initState
  stepOp i s := (P.stepOp i s).toCellOp

theorem StandardProgram.toMachine_eq_toCellProgram {n : ℕ} {Addr : Type u} [DecidableEq Addr]
    {cells : Addr → AdditiveCell.{v}} {Local : Type w}
    (P : StandardProgram n cells Local) :
    P.toMachine = P.toCellProgram.toMachine := by
  refine SharedMachine.ext (M₁ := P.toMachine) (M₂ := P.toCellProgram.toMachine) rfl rfl ?_ ?_ ?_
  · funext i s h
    dsimp [StandardProgram.toMachine, StandardProgram.toCellProgram, CellProgram.toMachine]
    cases P.stepOp i s <;> rfl
  · funext i s h
    dsimp [StandardProgram.toMachine, StandardProgram.toCellProgram, CellProgram.toMachine]
    cases P.stepOp i s with
    | read a _ => exact (updateCell_self_val h a).symm
    | write _ _ _ => rfl
    | swap _ _ _ => rfl
    | testAndSet _ _ => rfl
    | fetchAndAdd _ _ _ => rfl
    | decide _ _ => rfl
    | noop _ => rfl
  · funext i s h
    dsimp [StandardProgram.toMachine, StandardProgram.toCellProgram, CellProgram.toMachine]
    cases P.stepOp i s <;> rfl

/-- **Theorem 12.11** (core schedule-level form): for `n ≥ 3`, deterministic wait-free
binary agreement is impossible using any heterogeneous family of atomic cells supporting
`read`, `write`, `swap`, `test-and-set`, and `fetch-and-add`. -/
theorem core_theorem_12_11 {n : ℕ} {Addr : Type u} [DecidableEq Addr]
    {cells : Addr → AdditiveCell.{v}} {Local : Type w} (hn : 3 ≤ n) :
    ¬ ∃ P : StandardProgram n cells Local, P.toMachine.WaitFreeAgreementSpec := by
  rintro ⟨P, hP⟩
  rw [P.toMachine_eq_toCellProgram] at hP
  exact core_exercise_12_8 (fun a => (cells a).toCellSpec_commutesOrOverwrites) hn
    ⟨P.toCellProgram, hP⟩

/-- **Theorem 12.11** (Lynch 1996, §12.4, p. 388), expressed using the §12.1 stopping
trace contract: for `n ≥ 3`, wait-free binary agreement has no deterministic atomic
implementation using any family of heterogeneous cells each supporting any combination
of `read`, `write`, `swap`, `test-and-set`, and `fetch-and-add`. -/
theorem theorem_12_11 {n : ℕ} {Addr Local : Type} [DecidableEq Addr]
    (cells : Addr → AdditiveCell.{0}) (hn : 3 ≤ n) :
    ¬ ∃ P : StandardProgram n cells Local, P.SolvesStoppingAgreement := by
  rintro ⟨P, hP⟩
  unfold StandardProgram.SolvesStoppingAgreement at hP
  rw [P.toMachine_eq_toCellProgram] at hP
  exact exercise_12_8_impossibility (fun a => (cells a).toCellSpec)
    (fun a => (cells a).toCellSpec_commutesOrOverwrites) hn ⟨P.toCellProgram, hP⟩

/-- Explicit heterogeneous-subset corollary of Theorem 12.11: restricting each cell address `a`
to any subset `allowed a` of `{read, write, swap, testAndSet, fetchAndAdd}` retains
impossibility for `n ≥ 3` under the §12.1 stopping trace contract. -/
theorem theorem_12_11_subset {n : ℕ} {Addr Local : Type} [DecidableEq Addr]
    (cells : Addr → AdditiveCell.{0})
    (allowed : ∀ a : Addr, StandardInv (cells a).Val → Prop) (hn : 3 ≤ n) :
    ¬ ∃ P : CellProgram n (fun a => (cells a).toCellSpec.restrictInv (allowed a)) Local,
      P.SolvesStoppingAgreement :=
  exercise_12_8_impossibility
    (fun a => (cells a).toCellSpec.restrictInv (allowed a))
    (fun a => (cells a).toCellSpec.restrictInv_commutesOrOverwrites (allowed a)
      (cells a).toCellSpec_commutesOrOverwrites)
    hn

end DistributedAlgorithms.SharedMemory.RestrictedRMWWaitFree

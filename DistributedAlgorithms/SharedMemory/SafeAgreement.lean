/-!
BGLR Safe-Agreement Protocol Kernel (Borowsky–Gafni–Lynch–Rajsbaum, MIT-LCS-TM-573 §4)
supporting Lynch Theorem 12.13.

The state machine uses atomic snapshots. Its proofs cover validity, agreement,
readiness, monotonic commitment, and the permanent choice of the least committed
port after the first successful probe. A surviving proposer eventually completes
its proposal. A port that repeatedly probes afterward either resolves or has a
witness of a permanently unsafe proposer.
-/

namespace DistributedAlgorithms.SharedMemory.SafeAgreement

/-! ### Finite-index helpers -/

/-- Pointwise update of a function on `Fin n`. -/
def updateFin {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (x : α) : Fin n → α :=
  fun j => if j = i then x else f j

theorem updateFin_self {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (x : α) :
    updateFin f i x i = x := by
  simp [updateFin]

theorem updateFin_ne {n : Nat} {α : Type} (f : Fin n → α) {i j : Fin n} (x : α) (h : j ≠ i) :
    updateFin f i x j = f j := by
  simp [updateFin, h]

/-- Search `k, k + 1, ..., n - 1` for the smallest index satisfying `p`. -/
def findLeastFrom {n : Nat} (p : Fin n → Bool) :
    (k : Nat) → (fuel : Nat) → k + fuel = n → Option (Fin n)
  | _, 0, _ => none
  | k, fuel + 1, h =>
    match p ⟨k, by omega⟩ with
    | true => some ⟨k, by omega⟩
    | false => findLeastFrom p (k + 1) fuel (by omega)

/-- Least index `i : Fin n` with `p i = true`, or `none` if no index satisfies `p`. -/
def leastIndex {n : Nat} (p : Fin n → Bool) : Option (Fin n) :=
  findLeastFrom p 0 n (Nat.zero_add n)

theorem findLeastFrom_eq_some_iff {n : Nat} (p : Fin n → Bool) :
    ∀ (fuel k : Nat) (h : k + fuel = n) (c : Fin n),
      findLeastFrom p k fuel h = some c ↔
        k ≤ c.val ∧ p c = true ∧ ∀ j : Fin n, k ≤ j.val → p j = true → c.val ≤ j.val
  | 0, k, h, c => by
    dsimp [findLeastFrom]
    constructor
    · intro heq; cases heq
    · intro ⟨hkc, _, _⟩
      have := c.isLt
      omega
  | fuel + 1, k, h, c => by
    have hk : k < n := by omega
    have hdef : findLeastFrom p k (fuel + 1) h =
        match p ⟨k, hk⟩ with
        | true => some ⟨k, hk⟩
        | false => findLeastFrom p (k + 1) fuel (by omega) := rfl
    rw [hdef]
    cases hp : p ⟨k, hk⟩ with
    | true =>
      dsimp only
      constructor
      · intro heq
        injection heq with hc
        subst hc
        exact ⟨Nat.le_refl k, hp, fun j hj _ => hj⟩
      · intro ⟨hkc, _, hmin⟩
        have hck : c.val ≤ k := hmin ⟨k, hk⟩ (Nat.le_refl k) hp
        have hceq : (⟨k, hk⟩ : Fin n) = c := Fin.ext (Nat.le_antisymm hkc hck)
        rw [hceq]
    | false =>
      dsimp only
      rw [findLeastFrom_eq_some_iff p fuel (k + 1) (by omega) c]
      constructor
      · intro ⟨hkc, hpc, hmin⟩
        refine ⟨by omega, hpc, fun j hj hpj => ?_⟩
        by_cases hjk : j.val = k
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
          rw [hjeq] at hpj
          rw [hp] at hpj
          cases hpj
        · exact hmin j (by omega) hpj
      · intro ⟨hkc, hpc, hmin⟩
        have hck : c.val ≠ k := by
          intro hck
          have hceq : c = ⟨k, hk⟩ := Fin.ext hck
          rw [hceq] at hpc
          rw [hp] at hpc
          cases hpc
        exact ⟨by omega, hpc, fun j hj hpj => hmin j (by omega) hpj⟩

theorem findLeastFrom_eq_none_iff {n : Nat} (p : Fin n → Bool) :
    ∀ (fuel k : Nat) (h : k + fuel = n),
      findLeastFrom p k fuel h = none ↔
        ∀ j : Fin n, k ≤ j.val → p j = false
  | 0, k, h => by
    dsimp [findLeastFrom]
    constructor
    · intro _ j hj
      have := j.isLt
      omega
    · intro _; rfl
  | fuel + 1, k, h => by
    have hk : k < n := by omega
    have hdef : findLeastFrom p k (fuel + 1) h =
        match p ⟨k, hk⟩ with
        | true => some ⟨k, hk⟩
        | false => findLeastFrom p (k + 1) fuel (by omega) := rfl
    rw [hdef]
    cases hp : p ⟨k, hk⟩ with
    | true =>
      dsimp only
      constructor
      · intro heq; cases heq
      · intro hall
        have hf := hall ⟨k, hk⟩ (Nat.le_refl k)
        rw [hp] at hf
        cases hf
    | false =>
      dsimp only
      rw [findLeastFrom_eq_none_iff p fuel (k + 1) (by omega)]
      constructor
      · intro hall j hj
        by_cases hjk : j.val = k
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
          rw [hjeq]
          exact hp
        · exact hall j (by omega)
      · intro hall j hj
        exact hall j (by omega)

theorem leastIndex_eq_some_iff {n : Nat} (p : Fin n → Bool) (c : Fin n) :
    leastIndex p = some c ↔
      p c = true ∧ ∀ j : Fin n, p j = true → c.val ≤ j.val := by
  unfold leastIndex
  rw [findLeastFrom_eq_some_iff]
  constructor
  · intro ⟨_, hpc, hmin⟩
    exact ⟨hpc, fun j hpj => hmin j (Nat.zero_le _) hpj⟩
  · intro ⟨hpc, hmin⟩
    exact ⟨Nat.zero_le _, hpc, fun j _ hpj => hmin j hpj⟩

theorem leastIndex_eq_none_iff {n : Nat} (p : Fin n → Bool) :
    leastIndex p = none ↔ ∀ j : Fin n, p j = false := by
  unfold leastIndex
  rw [findLeastFrom_eq_none_iff]
  constructor
  · intro h j; exact h j (Nat.zero_le _)
  · intro h j _; exact h j

/-- Boolean disjunction over `Fin n`. -/
def anyTrue {n : Nat} (p : Fin n → Bool) : Bool :=
  match leastIndex p with
  | none => false
  | some _ => true

theorem anyTrue_eq_true_iff {n : Nat} (p : Fin n → Bool) :
    anyTrue p = true ↔ ∃ j : Fin n, p j = true := by
  unfold anyTrue
  cases h : leastIndex p with
  | none =>
    constructor
    · intro hf; cases hf
    · intro ⟨j, hj⟩
      have hall := (leastIndex_eq_none_iff p).mp h j
      rw [hj] at hall
      cases hall
  | some c =>
    constructor
    · intro _
      exact ⟨c, ((leastIndex_eq_some_iff p c).mp h).1⟩
    · intro _; rfl

theorem anyTrue_eq_false_iff {n : Nat} (p : Fin n → Bool) :
    anyTrue p = false ↔ ∀ j : Fin n, p j = false := by
  unfold anyTrue
  cases h : leastIndex p with
  | none =>
    constructor
    · intro _; exact (leastIndex_eq_none_iff p).mp h
    · intro _; rfl
  | some c =>
    constructor
    · intro hf; cases hf
    · intro hall
      have hc := ((leastIndex_eq_some_iff p c).mp h).1
      rw [hall c] at hc
      cases hc

/-- Uniform stabilization time across finitely many indices `Fin n`. -/
theorem exists_uniform_time :
    ∀ {n : Nat} (P : Fin n → Nat → Prop),
      (∀ i : Fin n, ∃ T : Nat, ∀ t : Nat, T ≤ t → P i t) →
      ∃ T : Nat, ∀ i : Fin n, ∀ t : Nat, T ≤ t → P i t
  | 0, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | n + 1, P, h => by
    have ⟨T₁, hT₁⟩ := exists_uniform_time
      (fun i : Fin n => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have ⟨T₂, hT₂⟩ := h ⟨n, Nat.lt_succ_self n⟩
    refine ⟨T₁ + T₂, fun i t ht => ?_⟩
    by_cases hlt : i.val < n
    · have h1 : P ⟨i.val, Nat.lt_succ_of_lt hlt⟩ t := hT₁ ⟨i.val, hlt⟩ t (by omega)
      have hi : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = i := Fin.ext rfl
      rw [hi] at h1
      exact h1
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change i.val = n; have := i.isLt; omega)
      rw [hi]
      exact hT₂ t (by omega)

/-! ### Part 1: Abstract atomic-snapshot BGLR safe-agreement kernel -/

/--
Internal state of a single slot in the BGLR safe-agreement array.
Unused (`idle`) and backed-off (`backedOff`) are kept distinct internally so
every slot transition strictly increases `Slot.phase`:
`idle (0) < unsafe (1) < backedOff / committed (2)`.
-/
inductive Slot (V : Type) where
  | idle
  | offered (val : V)
  | backedOff (val : V)
  | committed (val : V)
  deriving DecidableEq, Repr

namespace Slot

/-- External BGLR level of a slot: `0` for idle/backed-off, `1` for unsafe, `2` for committed. -/
def level {V : Type} : Slot V → Nat
  | .idle => 0
  | .offered _ => 1
  | .backedOff _ => 0
  | .committed _ => 2

/--
Monotone version/phase number of a slot:
`idle ↦ 0`, `unsafe ↦ 1`, terminal (`backedOff` or `committed`) `↦ 2`.
-/
def phase {V : Type} : Slot V → Nat
  | .idle => 0
  | .offered _ => 1
  | .backedOff _ => 2
  | .committed _ => 2

/-- Value stored in a slot once written, or `none` if still `idle`. -/
def val? {V : Type} : Slot V → Option V
  | .idle => none
  | .offered v => some v
  | .backedOff v => some v
  | .committed v => some v

def isIdle {V : Type} : Slot V → Bool
  | .idle => true
  | _ => false

def isUnsafe {V : Type} : Slot V → Bool
  | .offered _ => true
  | _ => false

def isBackedOff {V : Type} : Slot V → Bool
  | .backedOff _ => true
  | _ => false

def isCommitted {V : Type} : Slot V → Bool
  | .committed _ => true
  | _ => false

def isTerminal {V : Type} : Slot V → Bool
  | .backedOff _ => true
  | .committed _ => true
  | _ => false

theorem phase_le_two {V : Type} (s : Slot V) : s.phase ≤ 2 := by
  cases s with
  | idle => exact Nat.zero_le 2
  | offered _ => exact Nat.le_succ 1
  | backedOff _ => exact Nat.le_refl 2
  | committed _ => exact Nat.le_refl 2

theorem level_eq_one_iff {V : Type} (s : Slot V) : s.level = 1 ↔ s.isUnsafe = true := by
  cases s <;> constructor <;> intro h <;> first | rfl | cases h

theorem level_eq_two_iff {V : Type} (s : Slot V) : s.level = 2 ↔ s.isCommitted = true := by
  cases s <;> constructor <;> intro h <;> first | rfl | cases h

theorem level_eq_zero_iff {V : Type} (s : Slot V) :
    s.level = 0 ↔ s.isIdle = true ∨ s.isBackedOff = true := by
  cases s with
  | idle => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | offered _ =>
    constructor
    · intro h; cases h
    · intro h; cases h with | inl h => cases h | inr h => cases h
  | backedOff _ => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  | committed _ =>
    constructor
    · intro h; cases h
    · intro h; cases h with | inl h => cases h | inr h => cases h

/-- Legal monotone evolution order on a single slot. -/
inductive Le {V : Type} : Slot V → Slot V → Prop where
  | refl (s : Slot V) : Le s s
  | idle_to_unsafe (v : V) : Le .idle (.offered v)
  | idle_to_backedOff (v : V) : Le .idle (.backedOff v)
  | idle_to_committed (v : V) : Le .idle (.committed v)
  | unsafe_to_backedOff (v : V) : Le (.offered v) (.backedOff v)
  | unsafe_to_committed (v : V) : Le (.offered v) (.committed v)

theorem Le.trans {V : Type} {s₁ s₂ s₃ : Slot V}
    (h₁ : Le s₁ s₂) (h₂ : Le s₂ s₃) : Le s₁ s₃ :=
  match h₁, h₂ with
  | .refl _, h => h
  | h, .refl _ => h
  | .idle_to_unsafe v, .unsafe_to_backedOff _ => .idle_to_backedOff v
  | .idle_to_unsafe v, .unsafe_to_committed _ => .idle_to_committed v

theorem Le.phase_le {V : Type} {s₁ s₂ : Slot V} (h : Le s₁ s₂) : s₁.phase ≤ s₂.phase :=
  match h with
  | .refl _ => Nat.le_refl _
  | .idle_to_unsafe _ => Nat.zero_le 1
  | .idle_to_backedOff _ => Nat.zero_le 2
  | .idle_to_committed _ => Nat.zero_le 2
  | .unsafe_to_backedOff _ => Nat.le_succ 1
  | .unsafe_to_committed _ => Nat.le_succ 1

theorem Le.eq_of_phase_eq {V : Type} {s₁ s₂ : Slot V}
    (h : Le s₁ s₂) (hp : s₁.phase = s₂.phase) : s₁ = s₂ := by
  match h with
  | .refl _ => rfl
  | .idle_to_unsafe _ => simp [phase] at hp
  | .idle_to_backedOff _ => simp [phase] at hp
  | .idle_to_committed _ => simp [phase] at hp
  | .unsafe_to_backedOff _ => simp [phase] at hp
  | .unsafe_to_committed _ => simp [phase] at hp

theorem Le.phase_lt_of_ne {V : Type} {s₁ s₂ : Slot V}
    (h : Le s₁ s₂) (hne : s₁ ≠ s₂) : s₁.phase < s₂.phase := by
  have hle := h.phase_le
  by_cases hp : s₁.phase = s₂.phase
  · exact False.elim (hne (h.eq_of_phase_eq hp))
  · omega

theorem Le.antisymm {V : Type} {s₁ s₂ : Slot V}
    (h₁ : Le s₁ s₂) (h₂ : Le s₂ s₁) : s₁ = s₂ := by
  have hp₁ := h₁.phase_le
  have hp₂ := h₂.phase_le
  exact h₁.eq_of_phase_eq (by omega)

theorem Le.no_concealed_transition {V : Type} {s₁ s₂ s₃ : Slot V}
    (h₁ : Le s₁ s₂) (h₂ : Le s₂ s₃) (hp : s₁.phase = s₃.phase) : s₁ = s₂ := by
  have hle₁ := h₁.phase_le
  have hle₂ := h₂.phase_le
  exact h₁.eq_of_phase_eq (by omega)

theorem Le.committed_preserved {V : Type} {s₁ s₂ : Slot V} {v : V}
    (h : Le s₁ s₂) (hc : s₁ = .committed v) : s₂ = .committed v := by
  subst hc
  match h with
  | .refl _ => rfl

theorem Le.backedOff_preserved {V : Type} {s₁ s₂ : Slot V} {v : V}
    (h : Le s₁ s₂) (hb : s₁ = .backedOff v) : s₂ = .backedOff v := by
  subst hb
  match h with
  | .refl _ => rfl

theorem Le.terminal_preserved {V : Type} {s₁ s₂ : Slot V}
    (h : Le s₁ s₂) (ht : s₁.isTerminal = true) : s₂ = s₁ := by
  match h with
  | .refl _ => rfl
  | .idle_to_unsafe _ => simp [isTerminal] at ht
  | .idle_to_backedOff _ => simp [isTerminal] at ht
  | .idle_to_committed _ => simp [isTerminal] at ht
  | .unsafe_to_backedOff _ => simp [isTerminal] at ht
  | .unsafe_to_committed _ => simp [isTerminal] at ht

theorem Le.val_preserved {V : Type} {s₁ s₂ : Slot V} {v : V}
    (h : Le s₁ s₂) (hv : s₁.val? = some v) : s₂.val? = some v := by
  match h with
  | .refl _ => exact hv
  | .idle_to_unsafe _ => simp [val?] at hv
  | .idle_to_backedOff _ => simp [val?] at hv
  | .idle_to_committed _ => simp [val?] at hv
  | .unsafe_to_backedOff _ => exact hv
  | .unsafe_to_committed _ => exact hv

end Slot

/-! #### Vector queries and probe semantics -/

/-- Whether any slot in the array is currently unsafe (level 1). -/
def anyUnsafe {n : Nat} {V : Type} (slots : Fin n → Slot V) : Bool :=
  anyTrue (fun i => (slots i).isUnsafe)

/-- Whether any slot in the array is currently committed (level 2). -/
def anyCommitted {n : Nat} {V : Type} (slots : Fin n → Slot V) : Bool :=
  anyTrue (fun i => (slots i).isCommitted)

theorem anyUnsafe_eq_true_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) :
    anyUnsafe slots = true ↔ ∃ j : Fin n, (slots j).isUnsafe = true :=
  anyTrue_eq_true_iff _

theorem anyUnsafe_eq_false_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) :
    anyUnsafe slots = false ↔ ∀ j : Fin n, (slots j).isUnsafe = false :=
  anyTrue_eq_false_iff _

theorem anyCommitted_eq_true_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) :
    anyCommitted slots = true ↔ ∃ j : Fin n, (slots j).isCommitted = true :=
  anyTrue_eq_true_iff _

theorem anyCommitted_eq_false_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) :
    anyCommitted slots = false ↔ ∀ j : Fin n, (slots j).isCommitted = false :=
  anyTrue_eq_false_iff _

/-- Least index `c : Fin n` with `slots c = .committed v`, together with `v`. -/
def leastCommitted {n : Nat} {V : Type} (slots : Fin n → Slot V) : Option (Fin n × V) :=
  match leastIndex (fun i => (slots i).isCommitted) with
  | none => none
  | some c =>
    match slots c with
    | .committed v => some (c, v)
    | _ => none

theorem leastCommitted_eq_some_iff {n : Nat} {V : Type}
    (slots : Fin n → Slot V) (c : Fin n) (v : V) :
    leastCommitted slots = some (c, v) ↔
      slots c = .committed v ∧
      ∀ j : Fin n, (slots j).isCommitted = true → c.val ≤ j.val := by
  unfold leastCommitted
  cases hidx : leastIndex (fun i => (slots i).isCommitted) with
  | none =>
    constructor
    · intro h; cases h
    · intro ⟨hc, _⟩
      have hall := (leastIndex_eq_none_iff _).mp hidx c
      rw [hc] at hall
      cases hall
  | some c' =>
    have ⟨hc'com, hc'min⟩ := (leastIndex_eq_some_iff _ c').mp hidx
    cases hs : slots c' with
    | idle => rw [hs] at hc'com; cases hc'com
    | offered _ => rw [hs] at hc'com; cases hc'com
    | backedOff _ => rw [hs] at hc'com; cases hc'com
    | committed v' =>
      dsimp only
      rw [hs]
      constructor
      · intro heq
        injection heq with hp
        injection hp with hcc hvv
        subst hcc
        subst hvv
        exact ⟨hs, hc'min⟩
      · intro ⟨hc, hmin⟩
        have hle1 : c'.val ≤ c.val := hc'min c (by rw [hc]; rfl)
        have hle2 : c.val ≤ c'.val := hmin c' hc'com
        have hcc : c' = c := Fin.ext (by omega)
        subst hcc
        rw [hs] at hc
        injection hc with hvv
        subst hvv
        rfl

theorem leastCommitted_eq_none_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) :
    leastCommitted slots = none ↔ ∀ j : Fin n, (slots j).isCommitted = false := by
  unfold leastCommitted
  cases hidx : leastIndex (fun i => (slots i).isCommitted) with
  | none =>
    constructor
    · intro _; exact (leastIndex_eq_none_iff _).mp hidx
    · intro _; rfl
  | some c =>
    have hc := ((leastIndex_eq_some_iff _ c).mp hidx).1
    cases hs : slots c with
    | idle => rw [hs] at hc; cases hc
    | offered _ => rw [hs] at hc; cases hc
    | backedOff _ => rw [hs] at hc; cases hc
    | committed v =>
      dsimp only
      rw [hs]
      constructor
      · intro h; cases h
      · intro hall
        have hf := hall c
        rw [hs] at hf
        cases hf

theorem leastCommitted_exists_of_committed {n : Nat} {V : Type}
    (slots : Fin n → Slot V) (h : ∃ j : Fin n, (slots j).isCommitted = true) :
    ∃ c : Fin n, ∃ v : V, leastCommitted slots = some (c, v) := by
  cases hlc : leastCommitted slots with
  | some cv => exact ⟨cv.1, cv.2, rfl⟩
  | none =>
    have ⟨j, hj⟩ := h
    have hall := (leastCommitted_eq_none_iff slots).mp hlc j
    rw [hj] at hall
    cases hall

theorem leastCommitted_congr_committed {n : Nat} {V : Type}
    {s₁ s₂ : Fin n → Slot V}
    (heq : ∀ j : Fin n, (s₂ j).isCommitted = (s₁ j).isCommitted)
    (hval : ∀ j : Fin n, ∀ v : V, s₁ j = .committed v → s₂ j = .committed v) :
    leastCommitted s₂ = leastCommitted s₁ := by
  cases h : leastCommitted s₁ with
  | none =>
    apply (leastCommitted_eq_none_iff s₂).mpr
    intro j
    rw [heq j]
    exact (leastCommitted_eq_none_iff s₁).mp h j
  | some cv =>
    have ⟨hc, hmin⟩ := (leastCommitted_eq_some_iff s₁ cv.1 cv.2).mp h
    apply (leastCommitted_eq_some_iff s₂ cv.1 cv.2).mpr
    refine ⟨hval cv.1 cv.2 hc, fun j hj => ?_⟩
    rw [heq j] at hj
    exact hmin j hj

/--
Probe of a slot vector: returns `none` if any slot is still unsafe or no slot is
committed, else `some (c, v)` for the least committed index `c` and its value `v`.
-/
def probe {n : Nat} {V : Type} (slots : Fin n → Slot V) : Option (Fin n × V) :=
  match anyUnsafe slots with
  | true => none
  | false => leastCommitted slots

/-- Value-only view of `probe`, as returned by a poll step. -/
def probeVal {n : Nat} {V : Type} (slots : Fin n → Slot V) : Option V :=
  match probe slots with
  | none => none
  | some (_, v) => some v

theorem probe_eq_some_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) (c : Fin n) (v : V) :
    probe slots = some (c, v) ↔
      (∀ j : Fin n, (slots j).isUnsafe = false) ∧
      slots c = .committed v ∧
      ∀ j : Fin n, (slots j).isCommitted = true → c.val ≤ j.val := by
  unfold probe
  cases hu : anyUnsafe slots with
  | true =>
    constructor
    · intro h; cases h
    · intro ⟨hno, _, _⟩
      have ⟨j, hj⟩ := (anyUnsafe_eq_true_iff slots).mp hu
      rw [hno j] at hj
      cases hj
  | false =>
    dsimp only
    rw [leastCommitted_eq_some_iff]
    constructor
    · intro ⟨hc, hmin⟩
      exact ⟨(anyUnsafe_eq_false_iff slots).mp hu, hc, hmin⟩
    · intro ⟨_, hc, hmin⟩
      exact ⟨hc, hmin⟩

theorem probe_eq_none_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) :
    probe slots = none ↔
      (∃ j : Fin n, (slots j).isUnsafe = true) ∨
      (∀ j : Fin n, (slots j).isCommitted = false) := by
  unfold probe
  cases hu : anyUnsafe slots with
  | true =>
    constructor
    · intro _; exact Or.inl ((anyUnsafe_eq_true_iff slots).mp hu)
    · intro _; rfl
  | false =>
    dsimp only
    rw [leastCommitted_eq_none_iff]
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl hex =>
        have ⟨j, hj⟩ := hex
        have hno := (anyUnsafe_eq_false_iff slots).mp hu j
        rw [hj] at hno
        cases hno
      | inr hall => exact hall

theorem probeVal_eq_some_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) (v : V) :
    probeVal slots = some v ↔ ∃ c : Fin n, probe slots = some (c, v) := by
  unfold probeVal
  cases h : probe slots with
  | none =>
    constructor
    · intro hv; cases hv
    · intro ⟨c, hc⟩; cases hc
  | some cv =>
    dsimp only
    constructor
    · intro hv
      injection hv with heq
      subst heq
      exact ⟨cv.1, rfl⟩
    · intro ⟨c, hc⟩
      injection hc with hpair
      rw [hpair]

theorem probeVal_eq_none_iff {n : Nat} {V : Type} (slots : Fin n → Slot V) :
    probeVal slots = none ↔ probe slots = none := by
  unfold probeVal
  cases probe slots with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-! #### Interleaving state, actions, transitions, and reachability -/

/-- Local control phase of a port in the abstract atomic-snapshot safe-agreement kernel. -/
inductive LocalPhase (V : Type) where
  /-- Port has not yet proposed. -/
  | idle
  /-- Port wrote `(val, level 1)` and has not yet taken its abstract snapshot. -/
  | published (val : V)
  /-- Port took its abstract snapshot (observing `sawCommitted`) and has not yet finalized. -/
  | snapshotted (val : V) (sawCommitted : Bool)
  /-- Port finalized its slot to `backedOff` or `committed` and may poll. -/
  | finalized (val : V)
  deriving DecidableEq, Repr

namespace LocalPhase

def val? {V : Type} : LocalPhase V → Option V
  | .idle => none
  | .published v => some v
  | .snapshotted v _ => some v
  | .finalized v => some v

def isUnsafePhase {V : Type} : LocalPhase V → Bool
  | .published _ => true
  | .snapshotted _ _ => true
  | _ => false

def isFinalized {V : Type} : LocalPhase V → Bool
  | .finalized _ => true
  | _ => false

end LocalPhase

/-- Ordinary finite-actor interleaving state of the abstract atomic-snapshot kernel. -/
structure State (n : Nat) (V : Type) where
  slots : Fin n → Slot V
  locals : Fin n → LocalPhase V

/-- Initial state: every slot and every port is `idle`. -/
def State.init (n : Nat) (V : Type) : State n V where
  slots := fun _ => .idle
  locals := fun _ => .idle

/--
Actions of the abstract atomic-snapshot safe-agreement kernel.
`abstractSnapshot` and `abstractPoll` are intermediate abstract atomic-snapshot
effects over the full slot array, NOT read/write register realizations.
-/
inductive Action (n : Nat) (V : Type) where
  | publish (port : Fin n) (val : V)
  | abstractSnapshot (port : Fin n)
  | finalize (port : Fin n)
  | abstractPoll (port : Fin n) (result : Option V)
  deriving DecidableEq, Repr

/-- The port taking an action. -/
def Action.port {n : Nat} {V : Type} : Action n V → Fin n
  | .publish p _ => p
  | .abstractSnapshot p => p
  | .finalize p => p
  | .abstractPoll p _ => p

/--
Single-step interleaving transition relation of the abstract atomic-snapshot kernel.
Each port proposes at most once (`idle → published`), snapshots the slot vector for
any level-2 slot (`published → snapshotted`), finalizes once (`snapshotted → finalized`,
writing `backedOff` iff a level-2 slot was observed, else `committed`), and may poll
only after finalization.
-/
def Step {n : Nat} {V : Type} (s : State n V) (a : Action n V) (s' : State n V) : Prop :=
  match a with
  | .publish p v =>
      s.locals p = .idle ∧
      s' = { slots := updateFin s.slots p (.offered v)
             locals := updateFin s.locals p (.published v) }
  | .abstractSnapshot p =>
      ∃ v : V, s.locals p = .published v ∧
      s' = { slots := s.slots
             locals := updateFin s.locals p (.snapshotted v (anyCommitted s.slots)) }
  | .finalize p =>
      ∃ v : V, ∃ saw : Bool, s.locals p = .snapshotted v saw ∧
      s' = { slots := updateFin s.slots p (match saw with | true => .backedOff v | false => .committed v)
             locals := updateFin s.locals p (.finalized v) }
  | .abstractPoll p res =>
      (∃ v : V, s.locals p = .finalized v) ∧
      res = probeVal s.slots ∧
      s' = s

/-- Reflexive-transitive reachability from a state `s₁`. -/
inductive ReachableFrom {n : Nat} {V : Type} (s₁ : State n V) : State n V → Prop where
  | refl : ReachableFrom s₁ s₁
  | step {s₂ s₃ : State n V} {a : Action n V} :
      ReachableFrom s₁ s₂ → Step s₂ a s₃ → ReachableFrom s₁ s₃

/-- Reachability from `State.init n V`. -/
def Reachable {n : Nat} {V : Type} (s : State n V) : Prop :=
  ReachableFrom (State.init n V) s

/-! #### Inductive invariant (`WellFormed`), monotonicity, readiness, and freeze -/

/--
Core inductive invariant of the abstract atomic-snapshot safe-agreement kernel:
1. Each slot matches its owner's local control phase and proposed value.
2. Any port that observed a committed slot in its snapshot (`snapshotted _ true`)
   or backed off (`backedOff _`) witnesses that some slot is currently committed.
-/
structure WellFormed {n : Nat} {V : Type} (s : State n V) : Prop where
  slotMatch : ∀ i : Fin n,
    match s.locals i with
    | .idle => s.slots i = .idle
    | .published v => s.slots i = .offered v
    | .snapshotted v _ => s.slots i = .offered v
    | .finalized v => s.slots i = .backedOff v ∨ s.slots i = .committed v
  snapshottedTrue_implies_committed : ∀ i : Fin n, ∀ v : V,
    s.locals i = .snapshotted v true → ∃ j : Fin n, (s.slots j).isCommitted = true
  backedOff_implies_committed : ∀ i : Fin n, ∀ v : V,
    s.slots i = .backedOff v → ∃ j : Fin n, (s.slots j).isCommitted = true

theorem WellFormed.init (n : Nat) (V : Type) : WellFormed (State.init n V) where
  slotMatch := fun _ => rfl
  snapshottedTrue_implies_committed := fun _ _ h => by cases h
  backedOff_implies_committed := fun _ _ h => by cases h

theorem WellFormed.step {n : Nat} {V : Type} {s s' : State n V} {a : Action n V}
    (wf : WellFormed s) (hstep : Step s a s') : WellFormed s' := by
  cases a with
  | publish p v =>
    have ⟨hp, hs'⟩ := hstep
    subst hs'
    have hsp : s.slots p = .idle := by
      have h := wf.slotMatch p
      rw [hp] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only
      by_cases hi : i = p
      · subst hi
        rw [updateFin_self, updateFin_self]
      · rw [updateFin_ne _ _ hi, updateFin_ne _ _ hi]
        exact wf.slotMatch i
    · intro i w hi
      dsimp only at hi ⊢
      by_cases hip : i = p
      · subst hip
        rw [updateFin_self] at hi
        cases hi
      · rw [updateFin_ne _ _ hip] at hi
        have ⟨j, hj⟩ := wf.snapshottedTrue_implies_committed i w hi
        refine ⟨j, ?_⟩
        by_cases hjp : j = p
        · subst hjp
          rw [hsp] at hj
          cases hj
        · rw [updateFin_ne _ _ hjp]
          exact hj
    · intro i w hi
      dsimp only at hi ⊢
      by_cases hip : i = p
      · subst hip
        rw [updateFin_self] at hi
        cases hi
      · rw [updateFin_ne _ _ hip] at hi
        have ⟨j, hj⟩ := wf.backedOff_implies_committed i w hi
        refine ⟨j, ?_⟩
        by_cases hjp : j = p
        · subst hjp
          rw [hsp] at hj
          cases hj
        · rw [updateFin_ne _ _ hjp]
          exact hj
  | abstractSnapshot p =>
    have ⟨v, hp, hs'⟩ := hstep
    subst hs'
    have hsp : s.slots p = .offered v := by
      have h := wf.slotMatch p
      rw [hp] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only
      by_cases hi : i = p
      · subst hi
        rw [updateFin_self]
        exact hsp
      · rw [updateFin_ne _ _ hi]
        exact wf.slotMatch i
    · intro i w hi
      dsimp only at hi ⊢
      by_cases hip : i = p
      · subst hip
        rw [updateFin_self] at hi
        injection hi with _ hcom
        exact (anyCommitted_eq_true_iff s.slots).mp hcom
      · rw [updateFin_ne _ _ hip] at hi
        exact wf.snapshottedTrue_implies_committed i w hi
    · exact wf.backedOff_implies_committed
  | finalize p =>
    have ⟨v, saw, hp, hs'⟩ := hstep
    subst hs'
    have hsp : s.slots p = .offered v := by
      have h := wf.slotMatch p
      rw [hp] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only
      by_cases hi : i = p
      · subst hi
        rw [updateFin_self, updateFin_self]
        cases saw with
        | false => exact Or.inr rfl
        | true => exact Or.inl rfl
      · rw [updateFin_ne _ _ hi, updateFin_ne _ _ hi]
        exact wf.slotMatch i
    · intro i w hi
      dsimp only at hi ⊢
      by_cases hip : i = p
      · subst hip
        rw [updateFin_self] at hi
        cases hi
      · rw [updateFin_ne _ _ hip] at hi
        have ⟨j, hj⟩ := wf.snapshottedTrue_implies_committed i w hi
        refine ⟨j, ?_⟩
        by_cases hjp : j = p
        · subst hjp
          rw [hsp] at hj
          cases hj
        · rw [updateFin_ne _ _ hjp]
          exact hj
    · intro i w hi
      dsimp only at hi ⊢
      by_cases hip : i = p
      · subst i
        rw [updateFin_self] at hi
        cases saw with
        | false => cases hi
        | true =>
          have ⟨j, hj⟩ := wf.snapshottedTrue_implies_committed p v hp
          refine ⟨j, ?_⟩
          by_cases hjp : j = p
          · subst hjp
            rw [hsp] at hj
            cases hj
          · rw [updateFin_ne _ _ hjp]
            exact hj
      · rw [updateFin_ne _ _ hip] at hi
        have ⟨j, hj⟩ := wf.backedOff_implies_committed i w hi
        refine ⟨j, ?_⟩
        by_cases hjp : j = p
        · subst hjp
          rw [hsp] at hj
          cases hj
        · rw [updateFin_ne _ _ hjp]
          exact hj
  | abstractPoll p res =>
    have ⟨_, _, hs'⟩ := hstep
    subst hs'
    exact wf

theorem ReachableFrom.wellFormed {n : Nat} {V : Type} {s₁ s₂ : State n V}
    (wf : WellFormed s₁) (h : ReachableFrom s₁ s₂) : WellFormed s₂ := by
  induction h with
  | refl => exact wf
  | step _ hstep ih => exact ih.step hstep

theorem Reachable.wellFormed {n : Nat} {V : Type} {s : State n V}
    (h : Reachable s) : WellFormed s :=
  ReachableFrom.wellFormed (WellFormed.init n V) h

/-- A slot is unsafe iff its owner is strictly between publication and finalization. -/
theorem WellFormed.unsafe_iff_unsafePhase {n : Nat} {V : Type} {s : State n V}
    (wf : WellFormed s) (p : Fin n) :
    (s.slots p).isUnsafe = true ↔ (s.locals p).isUnsafePhase = true := by
  have hm := wf.slotMatch p
  cases hloc : s.locals p with
  | idle =>
    rw [hloc] at hm; rw [hm]
    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | published v =>
    rw [hloc] at hm; rw [hm]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | snapshotted v saw =>
    rw [hloc] at hm; rw [hm]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | finalized v =>
    rw [hloc] at hm
    cases hm with
    | inl hb => rw [hb]; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | inr hc => rw [hc]; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

theorem WellFormed.unsafe_implies_not_finalized {n : Nat} {V : Type} {s : State n V}
    (wf : WellFormed s) {p : Fin n} (hu : (s.slots p).isUnsafe = true) :
    (s.locals p).isFinalized = false := by
  have hp := (wf.unsafe_iff_unsafePhase p).mp hu
  cases hloc : s.locals p with
  | idle => rw [hloc] at hp; cases hp
  | published _ => rfl
  | snapshotted _ _ => rfl
  | finalized _ => rw [hloc] at hp; cases hp

theorem WellFormed.committed_implies_finalized {n : Nat} {V : Type} {s : State n V}
    (wf : WellFormed s) {c : Fin n} {v : V} (hc : s.slots c = .committed v) :
    s.locals c = .finalized v := by
  have hm := wf.slotMatch c
  cases hloc : s.locals c with
  | idle => rw [hloc] at hm; rw [hm] at hc; cases hc
  | published _ => rw [hloc] at hm; rw [hm] at hc; cases hc
  | snapshotted _ _ => rw [hloc] at hm; rw [hm] at hc; cases hc
  | finalized w =>
    rw [hloc] at hm
    cases hm with
    | inl hb => rw [hb] at hc; cases hc
    | inr hcw =>
      rw [hcw] at hc
      injection hc with hwv
      subst hwv
      rfl

/--
At least one committed port exists whenever any port has completed its proposal
(even before checking whether other ports are unsafe).
-/
theorem WellFormed.exists_committed_of_finalized {n : Nat} {V : Type} {s : State n V}
    (wf : WellFormed s) {i : Fin n} (hfin : (s.locals i).isFinalized = true) :
    ∃ c : Fin n, (s.slots c).isCommitted = true := by
  have hm := wf.slotMatch i
  cases hloc : s.locals i with
  | idle => rw [hloc] at hfin; cases hfin
  | published _ => rw [hloc] at hfin; cases hfin
  | snapshotted _ _ => rw [hloc] at hfin; cases hfin
  | finalized v =>
    rw [hloc] at hm
    cases hm with
    | inl hb => exact wf.backedOff_implies_committed i v hb
    | inr hc => exact ⟨i, by rw [hc]; rfl⟩

/--
Readiness: when at least one proposal has completed and no port is unsafe,
at least one port is committed and `probe` returns `some (c, v)`.
-/
theorem WellFormed.readiness {n : Nat} {V : Type} {s : State n V}
    (wf : WellFormed s)
    (hdone : ∃ i : Fin n, (s.locals i).isFinalized = true)
    (hsafe : ∀ j : Fin n, (s.slots j).isUnsafe = false) :
    ∃ c : Fin n, ∃ v : V, probe s.slots = some (c, v) := by
  have ⟨i, hi⟩ := hdone
  have hcom := wf.exists_committed_of_finalized hi
  have ⟨c, v, hlc⟩ := leastCommitted_exists_of_committed s.slots hcom
  refine ⟨c, v, ?_⟩
  unfold probe
  have hu : anyUnsafe s.slots = false := (anyUnsafe_eq_false_iff s.slots).mpr hsafe
  rw [hu]
  exact hlc

/-- Every step advances every slot monotonically according to `Slot.Le`. -/
theorem step_slot_le {n : Nat} {V : Type} {s s' : State n V} {a : Action n V}
    (wf : WellFormed s) (hstep : Step s a s') (i : Fin n) :
    Slot.Le (s.slots i) (s'.slots i) := by
  cases a with
  | publish p v =>
    have ⟨hp, hs'⟩ := hstep
    subst hs'
    dsimp only
    by_cases hi : i = p
    · subst hi
      rw [updateFin_self]
      have hm := wf.slotMatch i
      rw [hp] at hm
      rw [hm]
      exact .idle_to_unsafe v
    · rw [updateFin_ne _ _ hi]
      exact .refl _
  | abstractSnapshot p =>
    have ⟨_, _, hs'⟩ := hstep
    subst hs'
    exact .refl _
  | finalize p =>
    have ⟨v, saw, hp, hs'⟩ := hstep
    subst hs'
    dsimp only
    by_cases hi : i = p
    · subst hi
      rw [updateFin_self]
      have hm := wf.slotMatch i
      rw [hp] at hm
      rw [hm]
      cases saw with
      | false => exact .unsafe_to_committed v
      | true => exact .unsafe_to_backedOff v
    · rw [updateFin_ne _ _ hi]
      exact .refl _
  | abstractPoll p res =>
    have ⟨_, _, hs'⟩ := hstep
    subst hs'
    exact .refl _

theorem ReachableFrom.slot_le {n : Nat} {V : Type} {s₁ s₂ : State n V}
    (wf : WellFormed s₁) (h : ReachableFrom s₁ s₂) (i : Fin n) :
    Slot.Le (s₁.slots i) (s₂.slots i) := by
  induction h with
  | refl => exact .refl _
  | step hprev hstep ih =>
    exact ih.trans (step_slot_le (ReachableFrom.wellFormed wf hprev) hstep i)

/-- Monotonic commitment: a committed slot and its value persist across all future steps. -/
theorem ReachableFrom.committed_mono {n : Nat} {V : Type} {s₁ s₂ : State n V}
    (wf : WellFormed s₁) (h : ReachableFrom s₁ s₂) {i : Fin n} {v : V}
    (hc : s₁.slots i = .committed v) :
    s₂.slots i = .committed v :=
  (ReachableFrom.slot_le wf h i).committed_preserved hc

/--
Freeze invariant holding from any state `s₁` where `probe s₁.slots = some (c, v)`
onward: the committed set is immutable, committed values are preserved, and no
port can ever hold `snapshotted _ false` (so no later challenger can commit).
-/
structure FrozenAfter {n : Nat} {V : Type} (s₁ s : State n V) : Prop where
  committedEq : ∀ i : Fin n, (s.slots i).isCommitted = (s₁.slots i).isCommitted
  committedValEq : ∀ i : Fin n, ∀ v : V, s₁.slots i = .committed v → s.slots i = .committed v
  noFalseSnapshot : ∀ i : Fin n, ∀ v : V, s.locals i ≠ .snapshotted v false

theorem FrozenAfter.base {n : Nat} {V : Type} {s₁ : State n V} {c : Fin n} {v : V}
    (wf : WellFormed s₁) (hp : probe s₁.slots = some (c, v)) :
    FrozenAfter s₁ s₁ where
  committedEq := fun _ => rfl
  committedValEq := fun _ _ h => h
  noFalseSnapshot := by
    intro i w hi
    have hno := ((probe_eq_some_iff s₁.slots c v).mp hp).1 i
    have hm := wf.slotMatch i
    rw [hi] at hm
    rw [hm] at hno
    cases hno

theorem FrozenAfter.step {n : Nat} {V : Type} {s₁ s s' : State n V} {a : Action n V}
    {c : Fin n} {v : V}
    (wf : WellFormed s) (hprobe : probe s₁.slots = some (c, v))
    (hf : FrozenAfter s₁ s) (hstep : Step s a s') :
    FrozenAfter s₁ s' := by
  have hc1 : s₁.slots c = .committed v := ((probe_eq_some_iff s₁.slots c v).mp hprobe).2.1
  have hsc : s.slots c = .committed v := hf.committedValEq c v hc1
  have hcom : anyCommitted s.slots = true :=
    (anyCommitted_eq_true_iff s.slots).mpr ⟨c, by rw [hsc]; rfl⟩
  cases a with
  | publish p w =>
    have ⟨hp, hs'⟩ := hstep
    subst hs'
    have hsp : s.slots p = .idle := by
      have hm := wf.slotMatch p
      rw [hp] at hm
      exact hm
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only
      by_cases hi : i = p
      · subst hi
        rw [updateFin_self]
        have heq := hf.committedEq i
        rw [hsp] at heq
        exact heq
      · rw [updateFin_ne _ _ hi]
        exact hf.committedEq i
    · intro i u hu
      dsimp only
      by_cases hi : i = p
      · subst hi
        have hsu := hf.committedValEq i u hu
        rw [hsp] at hsu
        cases hsu
      · rw [updateFin_ne _ _ hi]
        exact hf.committedValEq i u hu
    · intro i u hi
      dsimp only at hi
      by_cases hip : i = p
      · subst hip
        rw [updateFin_self] at hi
        cases hi
      · rw [updateFin_ne _ _ hip] at hi
        exact hf.noFalseSnapshot i u hi
  | abstractSnapshot p =>
    have ⟨w, hp, hs'⟩ := hstep
    subst hs'
    refine ⟨hf.committedEq, hf.committedValEq, ?_⟩
    intro i u hi
    dsimp only at hi
    by_cases hip : i = p
    · subst hip
      rw [updateFin_self] at hi
      rw [hcom] at hi
      cases hi
    · rw [updateFin_ne _ _ hip] at hi
      exact hf.noFalseSnapshot i u hi
  | finalize p =>
    have ⟨w, saw, hp, hs'⟩ := hstep
    subst hs'
    cases saw with
    | false => exact False.elim (hf.noFalseSnapshot p w hp)
    | true =>
      have hsp : s.slots p = .offered w := by
        have hm := wf.slotMatch p
        rw [hp] at hm
        exact hm
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only
        by_cases hi : i = p
        · subst hi
          rw [updateFin_self]
          have heq := hf.committedEq i
          rw [hsp] at heq
          exact heq
        · rw [updateFin_ne _ _ hi]
          exact hf.committedEq i
      · intro i u hu
        dsimp only
        by_cases hi : i = p
        · subst hi
          have hsu := hf.committedValEq i u hu
          rw [hsp] at hsu
          cases hsu
        · rw [updateFin_ne _ _ hi]
          exact hf.committedValEq i u hu
      · intro i u hi
        dsimp only at hi
        by_cases hip : i = p
        · subst hip
          rw [updateFin_self] at hi
          cases hi
        · rw [updateFin_ne _ _ hip] at hi
          exact hf.noFalseSnapshot i u hi
  | abstractPoll p res =>
    have ⟨_, _, hs'⟩ := hstep
    subst hs'
    exact hf

/--
Exact freeze theorem: once a probe succeeds at `s₁` returning `(c, v)`, in every
subsequent state `s₂` reachable from `s₁`:
1. `FrozenAfter s₁ s₂` holds (no new port can ever commit).
2. `leastCommitted s₂.slots = some (c, v)` remains immutable, even while later
   challengers are transiently unsafe and make `probe s₂.slots = none`.
-/
theorem ReachableFrom.freeze {n : Nat} {V : Type} {s₁ s₂ : State n V} {c : Fin n} {v : V}
    (wf : WellFormed s₁) (hp : probe s₁.slots = some (c, v)) (h : ReachableFrom s₁ s₂) :
    FrozenAfter s₁ s₂ ∧ leastCommitted s₂.slots = some (c, v) := by
  have hf : FrozenAfter s₁ s₂ := by
    induction h with
    | refl => exact FrozenAfter.base wf hp
    | step hprev hstep ih =>
      exact ih.step (ReachableFrom.wellFormed wf hprev) hp hstep
  have hlc1 : leastCommitted s₁.slots = some (c, v) := by
    have ⟨_, hc, hmin⟩ := (probe_eq_some_iff s₁.slots c v).mp hp
    exact (leastCommitted_eq_some_iff s₁.slots c v).mpr ⟨hc, hmin⟩
  have hlc2 : leastCommitted s₂.slots = some (c, v) := by
    rw [leastCommitted_congr_committed hf.committedEq hf.committedValEq]
    exact hlc1
  exact ⟨hf, hlc2⟩

/-- Agreement between any two states linked by `ReachableFrom`. -/
theorem ReachableFrom.agreement {n : Nat} {V : Type} {s₁ s₂ : State n V}
    {c₁ c₂ : Fin n} {v₁ v₂ : V}
    (wf : WellFormed s₁)
    (hp₁ : probe s₁.slots = some (c₁, v₁))
    (hp₂ : probe s₂.slots = some (c₂, v₂))
    (h : ReachableFrom s₁ s₂) :
    c₁ = c₂ ∧ v₁ = v₂ := by
  have ⟨_, hlc2⟩ := ReachableFrom.freeze wf hp₁ h
  have ⟨_, hc2, hmin2⟩ := (probe_eq_some_iff s₂.slots c₂ v₂).mp hp₂
  have hlc2' : leastCommitted s₂.slots = some (c₂, v₂) :=
    (leastCommitted_eq_some_iff s₂.slots c₂ v₂).mpr ⟨hc2, hmin2⟩
  rw [hlc2] at hlc2'
  injection hlc2' with hpair
  injection hpair with hcc hvv
  exact ⟨hcc, hvv⟩

/-! #### Single-port progression lemmas -/

theorem other_port_preserves_state {n : Nat} {V : Type} {s s' : State n V} {a : Action n V}
    {p : Fin n} (hstep : Step s a s') (hne : a.port ≠ p) :
    s'.locals p = s.locals p ∧ s'.slots p = s.slots p := by
  cases a with
  | publish q v =>
    dsimp [Action.port] at hne
    have hpq : p ≠ q := fun h => hne h.symm
    have ⟨_, hs'⟩ := hstep
    subst hs'
    exact ⟨updateFin_ne _ _ hpq, updateFin_ne _ _ hpq⟩
  | abstractSnapshot q =>
    dsimp [Action.port] at hne
    have hpq : p ≠ q := fun h => hne h.symm
    have ⟨_, _, hs'⟩ := hstep
    subst hs'
    exact ⟨updateFin_ne _ _ hpq, rfl⟩
  | finalize q =>
    dsimp [Action.port] at hne
    have hpq : p ≠ q := fun h => hne h.symm
    have ⟨_, _, _, hs'⟩ := hstep
    subst hs'
    exact ⟨updateFin_ne _ _ hpq, updateFin_ne _ _ hpq⟩
  | abstractPoll q res =>
    have ⟨_, _, hs'⟩ := hstep
    subst hs'
    exact ⟨rfl, rfl⟩

theorem step_from_published {n : Nat} {V : Type} {s s' : State n V} {a : Action n V}
    {p : Fin n} {v : V}
    (hstep : Step s a s') (hloc : s.locals p = .published v) (hport : a.port = p) :
    a = .abstractSnapshot p ∧
    s' = { slots := s.slots
           locals := updateFin s.locals p (.snapshotted v (anyCommitted s.slots)) } := by
  cases a with
  | publish q w =>
    dsimp [Action.port] at hport; subst hport
    have ⟨hp, _⟩ := hstep; rw [hloc] at hp; cases hp
  | abstractSnapshot q =>
    dsimp [Action.port] at hport; subst hport
    have ⟨w, hp, hs'⟩ := hstep
    rw [hloc] at hp
    injection hp with hw
    subst hw
    exact ⟨rfl, hs'⟩
  | finalize q =>
    dsimp [Action.port] at hport; subst hport
    have ⟨_, _, hp, _⟩ := hstep; rw [hloc] at hp; cases hp
  | abstractPoll q res =>
    dsimp [Action.port] at hport; subst hport
    have ⟨⟨_, hp⟩, _, _⟩ := hstep; rw [hloc] at hp; cases hp

theorem step_from_snapshotted {n : Nat} {V : Type} {s s' : State n V} {a : Action n V}
    {p : Fin n} {v : V} {saw : Bool}
    (hstep : Step s a s') (hloc : s.locals p = .snapshotted v saw) (hport : a.port = p) :
    a = .finalize p ∧
    s' = { slots := updateFin s.slots p (match saw with | true => .backedOff v | false => .committed v)
           locals := updateFin s.locals p (.finalized v) } := by
  cases a with
  | publish q w =>
    dsimp [Action.port] at hport; subst hport
    have ⟨hp, _⟩ := hstep; rw [hloc] at hp; cases hp
  | abstractSnapshot q =>
    dsimp [Action.port] at hport; subst hport
    have ⟨_, hp, _⟩ := hstep; rw [hloc] at hp; cases hp
  | finalize q =>
    dsimp [Action.port] at hport; subst hport
    have ⟨w, saw', hp, hs'⟩ := hstep
    rw [hloc] at hp
    injection hp with hw hsaw
    subst hw
    subst hsaw
    cases saw <;> exact ⟨rfl, hs'⟩
  | abstractPoll q res =>
    dsimp [Action.port] at hport; subst hport
    have ⟨⟨_, hp⟩, _, _⟩ := hstep; rw [hloc] at hp; cases hp

theorem step_from_finalized {n : Nat} {V : Type} {s s' : State n V} {a : Action n V}
    {p : Fin n} {v : V}
    (hstep : Step s a s') (hloc : s.locals p = .finalized v) (hport : a.port = p) :
    a = .abstractPoll p (probeVal s.slots) ∧ s' = s := by
  cases a with
  | publish q w =>
    dsimp [Action.port] at hport; subst hport
    have ⟨hp, _⟩ := hstep; rw [hloc] at hp; cases hp
  | abstractSnapshot q =>
    dsimp [Action.port] at hport; subst hport
    have ⟨_, hp, _⟩ := hstep; rw [hloc] at hp; cases hp
  | finalize q =>
    dsimp [Action.port] at hport; subst hport
    have ⟨_, _, hp, _⟩ := hstep; rw [hloc] at hp; cases hp
  | abstractPoll q res =>
    dsimp [Action.port] at hport; subst hport
    have ⟨_, hres, hs'⟩ := hstep
    subst hres
    exact ⟨rfl, hs'⟩

theorem step_preserves_finalized {n : Nat} {V : Type} {s s' : State n V} {a : Action n V}
    {p : Fin n} {v : V} (hstep : Step s a s') (hloc : s.locals p = .finalized v) :
    s'.locals p = .finalized v := by
  by_cases hp : a.port = p
  · have ⟨_, hs'⟩ := step_from_finalized hstep hloc hp
    rw [hs', hloc]
  · have ⟨hloc', _⟩ := other_port_preserves_state hstep hp
    rw [hloc', hloc]

/-! #### Infinite executions, stopping, validity, freeze, and nonblocking -/

/-- An infinite interleaving execution of the abstract atomic-snapshot safe-agreement kernel. -/
structure Execution (n : Nat) (V : Type) where
  states : Nat → State n V
  actions : Nat → Action n V
  init : states 0 = State.init n V
  step : ∀ t : Nat, Step (states t) (actions t) (states (t + 1))

/-- A stop is expressed by never taking another scheduled step after some time `T`. -/
def Stopped {n : Nat} {V : Type} (E : Execution n V) (p : Fin n) : Prop :=
  ∃ T : Nat, ∀ t : Nat, T ≤ t → (E.actions t).port ≠ p

/-- Port `p` is cofinal (takes infinitely many steps) in execution `E`. -/
def Cofinal {n : Nat} {V : Type} (E : Execution n V) (p : Fin n) : Prop :=
  ∀ T : Nat, ∃ t : Nat, T ≤ t ∧ (E.actions t).port = p

theorem stopped_iff_not_cofinal {n : Nat} {V : Type} (E : Execution n V) (p : Fin n) :
    Stopped E p ↔ ¬ Cofinal E p := by
  constructor
  · intro ⟨T, hstop⟩ hcof
    have ⟨t, ht, hact⟩ := hcof T
    exact hstop t ht hact
  · intro hncof
    apply Classical.byContradiction
    intro hns
    apply hncof
    intro T
    apply Classical.byContradiction
    intro hne
    apply hns
    refine ⟨T, fun t ht hact => ?_⟩
    exact hne ⟨t, ht, hact⟩

/--
Exact witness that a specific port `port` permanently stopped in a specific
unsafe local phase (`published val` or `snapshotted val saw`) between
publication and finalization, keeping its slot `.offered val` forever.
-/
structure StalledUnsafeWitness {n : Nat} {V : Type} (E : Execution n V) where
  port : Fin n
  since : Nat
  val : V
  phase : LocalPhase V
  phase_unsafe : phase = .published val ∨ ∃ saw : Bool, phase = .snapshotted val saw
  locals_frozen : ∀ t : Nat, since ≤ t → (E.states t).locals port = phase
  slots_unsafe : ∀ t : Nat, since ≤ t → (E.states t).slots port = .offered val
  stopped : ∀ t : Nat, since ≤ t → (E.actions t).port ≠ port

namespace Execution

theorem wellFormed {n : Nat} {V : Type} (E : Execution n V) :
    ∀ t : Nat, WellFormed (E.states t)
  | 0 => by rw [E.init]; exact WellFormed.init n V
  | t + 1 => (E.wellFormed t).step (E.step t)

theorem reachableFrom_add {n : Nat} {V : Type} (E : Execution n V) (t₁ : Nat) :
    ∀ d : Nat, ReachableFrom (E.states t₁) (E.states (t₁ + d))
  | 0 => .refl
  | d + 1 => .step (E.reachableFrom_add t₁ d) (E.step (t₁ + d))

theorem reachableFrom_of_le {n : Nat} {V : Type} (E : Execution n V)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    ReachableFrom (E.states t₁) (E.states t₂) := by
  have heq : t₁ + (t₂ - t₁) = t₂ := by omega
  rw [← heq]
  exact E.reachableFrom_add t₁ (t₂ - t₁)

theorem reachable {n : Nat} {V : Type} (E : Execution n V) (t : Nat) :
    Reachable (E.states t) := by
  unfold Reachable
  rw [← E.init]
  exact E.reachableFrom_of_le (Nat.zero_le t)

theorem slot_le_of_le {n : Nat} {V : Type} (E : Execution n V)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) (i : Fin n) :
    Slot.Le ((E.states t₁).slots i) ((E.states t₂).slots i) :=
  ReachableFrom.slot_le (E.wellFormed t₁) (E.reachableFrom_of_le h) i

/-- Monotonic commitment across any execution. -/
theorem committed_mono {n : Nat} {V : Type} (E : Execution n V)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {i : Fin n} {v : V}
    (hc : (E.states t₁).slots i = .committed v) :
    (E.states t₂).slots i = .committed v :=
  (E.slot_le_of_le h i).committed_preserved hc

/-- Exact freeze along any execution after a successful probe. -/
theorem freeze {n : Nat} {V : Type} (E : Execution n V)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {c : Fin n} {v : V}
    (hp : probe (E.states t₁).slots = some (c, v)) :
    FrozenAfter (E.states t₁) (E.states t₂) ∧ leastCommitted (E.states t₂).slots = some (c, v) :=
  ReachableFrom.freeze (E.wellFormed t₁) hp (E.reachableFrom_of_le h)

/--
After a successful probe at `t₁`, a later idle challenger `k` can never commit,
and if `k` finalizes at `t₂ ≥ t₁` it must back off (`backedOff`).
-/
theorem challenger_cannot_commit_after_probe {n : Nat} {V : Type} (E : Execution n V)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {c : Fin n} {v : V}
    (hp : probe (E.states t₁).slots = some (c, v))
    {k : Fin n} (hk : (E.states t₁).slots k = .idle) :
    (∀ w : V, (E.states t₂).slots k ≠ .committed w) ∧
    (∀ w : V, (E.states t₂).locals k = .finalized w → (E.states t₂).slots k = .backedOff w) := by
  have ⟨hf, _⟩ := E.freeze h hp
  have hnc : ∀ w : V, (E.states t₂).slots k ≠ .committed w := by
    intro w hcw
    have heq := hf.committedEq k
    rw [hcw, hk] at heq
    cases heq
  refine ⟨hnc, ?_⟩
  intro w hfin
  have hm := (E.wellFormed t₂).slotMatch k
  rw [hfin] at hm
  cases hm with
  | inl hb => exact hb
  | inr hc => exact False.elim (hnc w hc)

/--
Even when a later challenger transiently publishes after a successful probe at `t₁`
and forces `probe (E.states t₂).slots = none`, the least committed index and value
`(c, v)` remain unchanged at `t₂`.
-/
theorem challenger_transient_none_preserves_leastCommitted {n : Nat} {V : Type}
    (E : Execution n V) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {c : Fin n} {v : V}
    (hp : probe (E.states t₁).slots = some (c, v))
    {k : Fin n} {w : V} (hchall : (E.states t₂).slots k = .offered w) :
    probe (E.states t₂).slots = none ∧ leastCommitted (E.states t₂).slots = some (c, v) := by
  have ⟨_, hlc⟩ := E.freeze h hp
  have hnone : probe (E.states t₂).slots = none :=
    (probe_eq_none_iff _).mpr (Or.inl ⟨k, by rw [hchall]; rfl⟩)
  exact ⟨hnone, hlc⟩

/-- Agreement between any two successful probes at arbitrary times in an execution. -/
theorem agreement {n : Nat} {V : Type} (E : Execution n V)
    {t₁ t₂ : Nat} {c₁ c₂ : Fin n} {v₁ v₂ : V}
    (hp₁ : probe (E.states t₁).slots = some (c₁, v₁))
    (hp₂ : probe (E.states t₂).slots = some (c₂, v₂)) :
    c₁ = c₂ ∧ v₁ = v₂ := by
  by_cases hle : t₁ ≤ t₂
  · exact ReachableFrom.agreement (E.wellFormed t₁) hp₁ hp₂ (E.reachableFrom_of_le hle)
  · have hge : t₂ ≤ t₁ := by omega
    have ⟨hc, hv⟩ := ReachableFrom.agreement (E.wellFormed t₂) hp₂ hp₁ (E.reachableFrom_of_le hge)
    exact ⟨hc.symm, hv.symm⟩

/-- Agreement between any two successful `abstractPoll` actions in an execution. -/
theorem poll_agreement {n : Nat} {V : Type} (E : Execution n V)
    {t₁ t₂ : Nat} {p₁ p₂ : Fin n} {v₁ v₂ : V}
    (h₁ : E.actions t₁ = .abstractPoll p₁ (some v₁))
    (h₂ : E.actions t₂ = .abstractPoll p₂ (some v₂)) :
    v₁ = v₂ := by
  have hs₁ := E.step t₁
  rw [h₁] at hs₁
  have ⟨_, hres₁, _⟩ := hs₁
  have ⟨c₁, hp₁⟩ := (probeVal_eq_some_iff (E.states t₁).slots v₁).mp hres₁.symm
  have hs₂ := E.step t₂
  rw [h₂] at hs₂
  have ⟨_, hres₂, _⟩ := hs₂
  have ⟨c₂, hp₂⟩ := (probeVal_eq_some_iff (E.states t₂).slots v₂).mp hres₂.symm
  exact (E.agreement hp₁ hp₂).2

/-- Every non-idle local value originates from an earlier `publish` action by that port. -/
theorem proposed_comes_from_publish {n : Nat} {V : Type} (E : Execution n V) :
    ∀ (t : Nat) (i : Fin n) (v : V),
      ((E.states t).locals i).val? = some v →
      ∃ t₀ : Nat, t₀ < t ∧ E.actions t₀ = .publish i v
  | 0, i, v, h => by
    rw [E.init] at h
    cases h
  | t + 1, i, v, h => by
    have hstep := E.step t
    cases ha : E.actions t with
    | publish p w =>
      rw [ha] at hstep
      have ⟨_, hs'⟩ := hstep
      rw [hs'] at h
      dsimp only at h
      by_cases hi : i = p
      · subst hi
        rw [updateFin_self] at h
        injection h with hw
        subst hw
        exact ⟨t, Nat.lt_succ_self t, ha⟩
      · rw [updateFin_ne _ _ hi] at h
        have ⟨t₀, ht₀, hact⟩ := E.proposed_comes_from_publish t i v h
        exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hact⟩
    | abstractSnapshot p =>
      rw [ha] at hstep
      have ⟨w, hp, hs'⟩ := hstep
      rw [hs'] at h
      dsimp only at h
      by_cases hi : i = p
      · subst hi
        rw [updateFin_self] at h
        injection h with hw
        subst hw
        have hprev : ((E.states t).locals i).val? = some w := by rw [hp]; rfl
        have ⟨t₀, ht₀, hact⟩ := E.proposed_comes_from_publish t i w hprev
        exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hact⟩
      · rw [updateFin_ne _ _ hi] at h
        have ⟨t₀, ht₀, hact⟩ := E.proposed_comes_from_publish t i v h
        exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hact⟩
    | finalize p =>
      rw [ha] at hstep
      have ⟨w, saw, hp, hs'⟩ := hstep
      rw [hs'] at h
      dsimp only at h
      by_cases hi : i = p
      · subst hi
        rw [updateFin_self] at h
        injection h with hw
        subst hw
        have hprev : ((E.states t).locals i).val? = some w := by rw [hp]; rfl
        have ⟨t₀, ht₀, hact⟩ := E.proposed_comes_from_publish t i w hprev
        exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hact⟩
      · rw [updateFin_ne _ _ hi] at h
        have ⟨t₀, ht₀, hact⟩ := E.proposed_comes_from_publish t i v h
        exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hact⟩
    | abstractPoll p res =>
      rw [ha] at hstep
      have ⟨_, _, hs'⟩ := hstep
      rw [hs'] at h
      have ⟨t₀, ht₀, hact⟩ := E.proposed_comes_from_publish t i v h
      exact ⟨t₀, Nat.lt_succ_of_lt ht₀, hact⟩

/-- Validity: any successful probe returns a value actually proposed by its winning port `c`. -/
theorem validity {n : Nat} {V : Type} (E : Execution n V)
    {t : Nat} {c : Fin n} {v : V} (hp : probe (E.states t).slots = some (c, v)) :
    ∃ t₀ : Nat, t₀ < t ∧ E.actions t₀ = .publish c v := by
  have hc : (E.states t).slots c = .committed v := ((probe_eq_some_iff _ c v).mp hp).2.1
  have hfin : (E.states t).locals c = .finalized v := (E.wellFormed t).committed_implies_finalized hc
  exact E.proposed_comes_from_publish t c v (by rw [hfin]; rfl)

/-- Validity for `abstractPoll`: any successful resolution uses an actual earlier `publish`. -/
theorem poll_validity {n : Nat} {V : Type} (E : Execution n V)
    {t : Nat} {p : Fin n} {v : V} (hp : E.actions t = .abstractPoll p (some v)) :
    ∃ c : Fin n, ∃ t₀ : Nat, t₀ < t ∧ E.actions t₀ = .publish c v := by
  have hs := E.step t
  rw [hp] at hs
  have ⟨_, hres, _⟩ := hs
  have ⟨c, hprobe⟩ := (probeVal_eq_some_iff (E.states t).slots v).mp hres.symm
  have ⟨t₀, ht₀, hpub⟩ := E.validity hprobe
  exact ⟨c, t₀, ht₀, hpub⟩

theorem finalized_mono_add {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} (t₀ : Nat) (hfin : (E.states t₀).locals p = .finalized v) :
    ∀ d : Nat, (E.states (t₀ + d)).locals p = .finalized v
  | 0 => hfin
  | d + 1 => step_preserves_finalized (E.step (t₀ + d)) (E.finalized_mono_add t₀ hfin d)

theorem finalized_mono {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hfin : (E.states t₁).locals p = .finalized v) :
    (E.states t₂).locals p = .finalized v := by
  have heq : t₁ + (t₂ - t₁) = t₂ := by omega
  rw [← heq]
  exact E.finalized_mono_add t₁ hfin (t₂ - t₁)

theorem snapshotted_mono_add {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} {saw : Bool} (t₀ : Nat)
    (hsnap : (E.states t₀).locals p = .snapshotted v saw) :
    ∀ d : Nat,
      (E.states (t₀ + d)).locals p = .snapshotted v saw ∨
      (E.states (t₀ + d)).locals p = .finalized v
  | 0 => Or.inl hsnap
  | d + 1 => by
    rw [← Nat.add_assoc t₀ d 1]
    cases E.snapshotted_mono_add t₀ hsnap d with
    | inr hfin =>
      exact Or.inr (step_preserves_finalized (E.step (t₀ + d)) hfin)
    | inl hs =>
      by_cases hport : (E.actions (t₀ + d)).port = p
      · have ⟨_, hs'⟩ := step_from_snapshotted (E.step (t₀ + d)) hs hport
        rw [hs']
        exact Or.inr (updateFin_self _ _ _)
      · have ⟨hloc', _⟩ := other_port_preserves_state (E.step (t₀ + d)) hport
        rw [hloc']
        exact Or.inl hs

theorem snapshotted_mono {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} {saw : Bool} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hsnap : (E.states t₁).locals p = .snapshotted v saw) :
    (E.states t₂).locals p = .snapshotted v saw ∨ (E.states t₂).locals p = .finalized v := by
  have heq : t₁ + (t₂ - t₁) = t₂ := by omega
  rw [← heq]
  exact E.snapshotted_mono_add t₁ hsnap (t₂ - t₁)

theorem published_mono_add {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} (t₀ : Nat) (hpub : (E.states t₀).locals p = .published v) :
    ∀ d : Nat,
      (E.states (t₀ + d)).locals p = .published v ∨
      (∃ saw : Bool, (E.states (t₀ + d)).locals p = .snapshotted v saw) ∨
      (E.states (t₀ + d)).locals p = .finalized v
  | 0 => Or.inl hpub
  | d + 1 => by
    rw [← Nat.add_assoc t₀ d 1]
    cases E.published_mono_add t₀ hpub d with
    | inl hp =>
      by_cases hport : (E.actions (t₀ + d)).port = p
      · have ⟨_, hs'⟩ := step_from_published (E.step (t₀ + d)) hp hport
        rw [hs']
        exact Or.inr (Or.inl ⟨anyCommitted (E.states (t₀ + d)).slots, updateFin_self _ _ _⟩)
      · have ⟨hloc', _⟩ := other_port_preserves_state (E.step (t₀ + d)) hport
        rw [hloc']
        exact Or.inl hp
    | inr hrest =>
      cases hrest with
      | inl hsnap =>
        have ⟨saw, hs⟩ := hsnap
        by_cases hport : (E.actions (t₀ + d)).port = p
        · have ⟨_, hs'⟩ := step_from_snapshotted (E.step (t₀ + d)) hs hport
          rw [hs']
          exact Or.inr (Or.inr (updateFin_self _ _ _))
        · have ⟨hloc', _⟩ := other_port_preserves_state (E.step (t₀ + d)) hport
          rw [hloc']
          exact Or.inr (Or.inl ⟨saw, hs⟩)
      | inr hfin =>
        exact Or.inr (Or.inr (step_preserves_finalized (E.step (t₀ + d)) hfin))

theorem published_mono {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hpub : (E.states t₁).locals p = .published v) :
    (E.states t₂).locals p = .published v ∨
    (∃ saw : Bool, (E.states t₂).locals p = .snapshotted v saw) ∨
    (E.states t₂).locals p = .finalized v := by
  have heq : t₁ + (t₂ - t₁) = t₂ := by omega
  rw [← heq]
  exact E.published_mono_add t₁ hpub (t₂ - t₁)

/-- Wait-free finalization from `snapshotted`: any cofinal port completes `finalize`. -/
theorem cofinal_snapshotted_finalizes {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} {saw : Bool} {t₀ : Nat}
    (hcof : Cofinal E p) (hsnap : (E.states t₀).locals p = .snapshotted v saw) :
    ∃ t : Nat, t₀ ≤ t ∧ (E.states t).locals p = .finalized v := by
  have ⟨t₁, ht₁, hact⟩ := hcof t₀
  cases E.snapshotted_mono ht₁ hsnap with
  | inr hfin => exact ⟨t₁, ht₁, hfin⟩
  | inl hs =>
    have ⟨_, hs'⟩ := step_from_snapshotted (E.step t₁) hs hact
    refine ⟨t₁ + 1, by omega, ?_⟩
    rw [hs']
    exact updateFin_self _ _ _

/-- Wait-free finalization from `published`: any cofinal port completes `abstractSnapshot` and `finalize`. -/
theorem cofinal_published_finalizes {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {v : V} {t₀ : Nat}
    (hcof : Cofinal E p) (hpub : (E.states t₀).locals p = .published v) :
    ∃ t : Nat, t₀ ≤ t ∧ (E.states t).locals p = .finalized v := by
  have ⟨t₁, ht₁, hact⟩ := hcof t₀
  cases E.published_mono ht₁ hpub with
  | inl hp =>
    have ⟨_, hs'⟩ := step_from_published (E.step t₁) hp hact
    have hsnap : (E.states (t₁ + 1)).locals p =
        .snapshotted v (anyCommitted (E.states t₁).slots) := by
      rw [hs']
      exact updateFin_self _ _ _
    have ⟨t₂, ht₂, hfin⟩ := E.cofinal_snapshotted_finalizes hcof hsnap
    exact ⟨t₂, by omega, hfin⟩
  | inr hrest =>
    cases hrest with
    | inl hsnap =>
      have ⟨saw, hs⟩ := hsnap
      have ⟨t₂, ht₂, hfin⟩ := E.cofinal_snapshotted_finalizes hcof hs
      exact ⟨t₂, by omega, hfin⟩
    | inr hfin => exact ⟨t₁, ht₁, hfin⟩

theorem stopped_freezes_local_add {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {T : Nat} (hstop : ∀ t : Nat, T ≤ t → (E.actions t).port ≠ p) :
    ∀ d : Nat,
      (E.states (T + d)).locals p = (E.states T).locals p ∧
      (E.states (T + d)).slots p = (E.states T).slots p
  | 0 => ⟨rfl, rfl⟩
  | d + 1 => by
    have ⟨hloc, hslot⟩ := E.stopped_freezes_local_add hstop d
    have ⟨hloc', hslot'⟩ := other_port_preserves_state (E.step (T + d)) (hstop (T + d) (by omega))
    exact ⟨hloc'.trans hloc, hslot'.trans hslot⟩

theorem stopped_freezes_local {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {T : Nat} (hstop : ∀ t : Nat, T ≤ t → (E.actions t).port ≠ p)
    {t : Nat} (ht : T ≤ t) :
    (E.states t).locals p = (E.states T).locals p ∧
    (E.states t).slots p = (E.states T).slots p := by
  have heq : T + (t - T) = t := by omega
  rw [← heq]
  exact E.stopped_freezes_local_add hstop (t - T)

/--
A port stalled between publication and finalization remains in this safe-agreement
module (never reaching `finalized` and keeping its slot unsafe) until it executes
`finalize p` and becomes safe.
-/
theorem remains_unsafe_until_finalize_add {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} (t₁ : Nat)
    (hunsafe : ((E.states t₁).slots p).isUnsafe = true) :
    ∀ d : Nat,
      (∀ t : Nat, t₁ ≤ t → t < t₁ + d → E.actions t ≠ .finalize p) →
      ((E.states (t₁ + d)).slots p).isUnsafe = true
  | 0, _ => hunsafe
  | d + 1, hnofin => by
    rw [← Nat.add_assoc t₁ d 1]
    have hu := E.remains_unsafe_until_finalize_add t₁ hunsafe d
      (fun t h1 h2 => hnofin t h1 (by omega))
    have hstep := E.step (t₁ + d)
    by_cases hport : (E.actions (t₁ + d)).port = p
    · have hm := (E.wellFormed (t₁ + d)).slotMatch p
      cases hloc : (E.states (t₁ + d)).locals p with
      | idle => rw [hloc] at hm; rw [hm] at hu; cases hu
      | finalized _ =>
        rw [hloc] at hm
        cases hm with
        | inl hb => rw [hb] at hu; cases hu
        | inr hc => rw [hc] at hu; cases hu
      | published v =>
        have ⟨_, hs'⟩ := step_from_published hstep hloc hport
        rw [hs']
        exact hu
      | snapshotted v saw =>
        have ⟨hact, _⟩ := step_from_snapshotted hstep hloc hport
        exact False.elim (hnofin (t₁ + d) (by omega) (by omega) hact)
    · have ⟨_, hslot'⟩ := other_port_preserves_state hstep hport
      rw [hslot']
      exact hu

theorem remains_unsafe_until_finalize {n : Nat} {V : Type} (E : Execution n V)
    {p : Fin n} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hunsafe : ((E.states t₁).slots p).isUnsafe = true)
    (hnofin : ∀ t : Nat, t₁ ≤ t → t < t₂ → E.actions t ≠ .finalize p) :
    ((E.states t₂).slots p).isUnsafe = true ∧ ((E.states t₂).locals p).isFinalized = false := by
  have heq : t₁ + (t₂ - t₁) = t₂ := by omega
  have hu : ((E.states t₂).slots p).isUnsafe = true := by
    rw [← heq]
    exact E.remains_unsafe_until_finalize_add t₁ hunsafe (t₂ - t₁)
      (fun t h1 h2 => hnofin t h1 (by omega))
  exact ⟨hu, (E.wellFormed t₂).unsafe_implies_not_finalized hu⟩

/--
If port `p` is unsafe infinitely often in `E`, then `p` permanently stops in an
exact unsafe phase (`published` or `snapshotted`), yielding a `StalledUnsafeWitness`.
-/
theorem stalled_witness_of_infinitely_unsafe {n : Nat} {V : Type} (E : Execution n V)
    (p : Fin n) (hinf : ∀ T : Nat, ∃ t : Nat, T ≤ t ∧ ((E.states t).slots p).isUnsafe = true) :
    ∃ w : StalledUnsafeWitness E, w.port = p := by
  have ⟨t₀, _, hu₀⟩ := hinf 0
  have hncof : ¬ Cofinal E p := by
    intro hcof
    have hslot0 := (E.wellFormed t₀).slotMatch p
    cases hloc0 : (E.states t₀).locals p with
    | idle => rw [hloc0] at hslot0; rw [hslot0] at hu₀; cases hu₀
    | finalized v =>
      rw [hloc0] at hslot0
      cases hslot0 with
      | inl hb => rw [hb] at hu₀; cases hu₀
      | inr hc => rw [hc] at hu₀; cases hu₀
    | published v =>
      have ⟨tfin, _, hfin⟩ := E.cofinal_published_finalizes hcof hloc0
      have ⟨t₁, ht₁, hu₁⟩ := hinf tfin
      have hfin₁ := E.finalized_mono ht₁ hfin
      have hslot1 := (E.wellFormed t₁).slotMatch p
      rw [hfin₁] at hslot1
      cases hslot1 with
      | inl hb => rw [hb] at hu₁; cases hu₁
      | inr hc => rw [hc] at hu₁; cases hu₁
    | snapshotted v saw =>
      have ⟨tfin, _, hfin⟩ := E.cofinal_snapshotted_finalizes hcof hloc0
      have ⟨t₁, ht₁, hu₁⟩ := hinf tfin
      have hfin₁ := E.finalized_mono ht₁ hfin
      have hslot1 := (E.wellFormed t₁).slotMatch p
      rw [hfin₁] at hslot1
      cases hslot1 with
      | inl hb => rw [hb] at hu₁; cases hu₁
      | inr hc => rw [hc] at hu₁; cases hu₁
  have ⟨T, hstop⟩ := (stopped_iff_not_cofinal E p).mpr hncof
  have ⟨t₁, ht₁, hu₁⟩ := hinf T
  have ⟨_, hslotEq⟩ := E.stopped_freezes_local hstop ht₁
  have huT : ((E.states T).slots p).isUnsafe = true := by
    rw [← hslotEq]
    exact hu₁
  have hslotT := (E.wellFormed T).slotMatch p
  cases hlocT : (E.states T).locals p with
  | idle => rw [hlocT] at hslotT; rw [hslotT] at huT; cases huT
  | finalized v =>
    rw [hlocT] at hslotT
    cases hslotT with
    | inl hb => rw [hb] at huT; cases huT
    | inr hc => rw [hc] at huT; cases huT
  | published v =>
    rw [hlocT] at hslotT
    refine ⟨{
      port := p
      since := T
      val := v
      phase := .published v
      phase_unsafe := Or.inl rfl
      locals_frozen := fun t ht => by
        rw [(E.stopped_freezes_local hstop ht).1, hlocT]
      slots_unsafe := fun t ht => by
        rw [(E.stopped_freezes_local hstop ht).2, hslotT]
      stopped := hstop
    }, rfl⟩
  | snapshotted v saw =>
    rw [hlocT] at hslotT
    refine ⟨{
      port := p
      since := T
      val := v
      phase := .snapshotted v saw
      phase_unsafe := Or.inr ⟨saw, rfl⟩
      locals_frozen := fun t ht => by
        rw [(E.stopped_freezes_local hstop ht).1, hlocT]
      slots_unsafe := fun t ht => by
        rw [(E.stopped_freezes_local hstop ht).2, hslotT]
      stopped := hstop
    }, rfl⟩

/--
Nonblocking theorem (without any global progress axiom):
whenever at least one proposal has completed at some time `T₀`, either
- there exists a time `T` and frozen winner `(c, v)` such that `probe` succeeds
  with `some (c, v)` at every time `t ≥ T`, OR
- there is an exact `StalledUnsafeWitness` of a port that permanently stopped in
  an unsafe phase (`published` or `snapshotted`) between publication and finalization.
-/
theorem nonblocking_or_stalled_unsafe_witness {n : Nat} {V : Type} (E : Execution n V)
    {T₀ : Nat} (hdone : ∃ q : Fin n, ((E.states T₀).locals q).isFinalized = true) :
    (∃ T : Nat, ∃ c : Fin n, ∃ v : V, ∀ t : Nat, T ≤ t → probe (E.states t).slots = some (c, v)) ∨
    Nonempty (StalledUnsafeWitness E) := by
  cases Classical.em
      (∃ p : Fin n, ∀ T : Nat, ∃ t : Nat, T ≤ t ∧ ((E.states t).slots p).isUnsafe = true) with
  | inl hex =>
    have ⟨p, hp⟩ := hex
    have ⟨w, _⟩ := E.stalled_witness_of_infinitely_unsafe p hp
    exact Or.inr ⟨w⟩
  | inr hno =>
    have hev : ∀ p : Fin n, ∃ Tp : Nat, ∀ t : Nat, Tp ≤ t → ((E.states t).slots p).isUnsafe = false := by
      intro p
      apply Classical.byContradiction
      intro hne
      apply hno
      refine ⟨p, fun T => ?_⟩
      apply Classical.byContradiction
      intro hnt
      apply hne
      refine ⟨T, fun t ht => ?_⟩
      cases hu : ((E.states t).slots p).isUnsafe with
      | false => rfl
      | true => exact False.elim (hnt ⟨t, ht, hu⟩)
    have ⟨T₁, hT₁⟩ := exists_uniform_time (fun p t => ((E.states t).slots p).isUnsafe = false) hev
    let T := T₀ + T₁
    have hdoneT : ∃ q : Fin n, ((E.states T).locals q).isFinalized = true := by
      have ⟨q, hq⟩ := hdone
      cases hloc : (E.states T₀).locals q with
      | idle => rw [hloc] at hq; cases hq
      | published _ => rw [hloc] at hq; cases hq
      | snapshotted _ _ => rw [hloc] at hq; cases hq
      | finalized v =>
        have hfinT := E.finalized_mono (by omega : T₀ ≤ T) hloc
        exact ⟨q, by rw [hfinT]; rfl⟩
    have ⟨c, v, hpT⟩ := (E.wellFormed T).readiness hdoneT (fun j => hT₁ j T (by omega))
    refine Or.inl ⟨T, c, v, fun t ht => ?_⟩
    have ⟨_, hlc⟩ := E.freeze ht hpT
    unfold probe
    have hu : anyUnsafe (E.states t).slots = false :=
      (anyUnsafe_eq_false_iff _).mpr (fun j => hT₁ j t (by omega))
    rw [hu]
    exact hlc

/--
Any cofinal port `q` that has started proposing (`locals q ≠ .idle`) either
eventually resolves via `abstractPoll q (some v)` or there is an exact
`StalledUnsafeWitness` of a permanently stopped unsafe participant.
-/
theorem cofinal_poll_resolves_or_stalled_unsafe {n : Nat} {V : Type} (E : Execution n V)
    {q : Fin n} {t₀ : Nat} (hcof : Cofinal E q) (hstarted : (E.states t₀).locals q ≠ .idle) :
    (∃ t : Nat, ∃ v : V, E.actions t = .abstractPoll q (some v)) ∨
    Nonempty (StalledUnsafeWitness E) := by
  have ⟨T₀, vq, hfin0⟩ : ∃ T₀ : Nat, ∃ vq : V, (E.states T₀).locals q = .finalized vq := by
    cases hloc : (E.states t₀).locals q with
    | idle => exact False.elim (hstarted hloc)
    | published v =>
      have ⟨T₀, _, hfin⟩ := E.cofinal_published_finalizes hcof hloc
      exact ⟨T₀, v, hfin⟩
    | snapshotted v saw =>
      have ⟨T₀, _, hfin⟩ := E.cofinal_snapshotted_finalizes hcof hloc
      exact ⟨T₀, v, hfin⟩
    | finalized v => exact ⟨t₀, v, hloc⟩
  cases E.nonblocking_or_stalled_unsafe_witness (T₀ := T₀) ⟨q, by rw [hfin0]; rfl⟩ with
  | inr hw => exact Or.inr hw
  | inl hready =>
    have ⟨T, c, v, hprobe⟩ := hready
    have ⟨t, ht, hport⟩ := hcof (T₀ + T)
    have hfin := E.finalized_mono (by omega : T₀ ≤ t) hfin0
    have ⟨hact, _⟩ := step_from_finalized (E.step t) hfin hport
    have hpt : probe (E.states t).slots = some (c, v) := hprobe t (by omega)
    have hpv : probeVal (E.states t).slots = some v :=
      (probeVal_eq_some_iff _ v).mpr ⟨c, hpt⟩
    rw [hpv] at hact
    exact Or.inl ⟨t, v, hact⟩

end Execution

end DistributedAlgorithms.SharedMemory.SafeAgreement

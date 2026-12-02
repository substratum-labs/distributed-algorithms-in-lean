import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous
import DistributedAlgorithms.SharedMemory.RegisterTimestampLinearization

/-!
# Read/Write-to-Snapshot Compiler and Operational Invariants (Theorem 12.13)

This module implements the concrete compiler from an arbitrary deterministic read/write
register program `ReadWriteWaitFree.Program n Addr Val Local V` into a deterministic
single-writer atomic-snapshot program
`SnapshotToWeaklySynchronous.SnapshotProgram n V (CompiledLocal n Addr Val Local) (OwnedRow n Addr Val) V`.

The construction belongs to the unbounded-timestamp family (Vitányi and Awerbuch,
https://hdl.handle.net/1721.1/149123), implemented over atomic snapshots of per-actor
owned rows so as to avoid bounded timestamps while preserving arbitrary MWMR executions,
wait-free and `k`-failure schedules, and unconstrained value/decision types `Val` and `V`.

## Main Components

1. **Clock-free compiler (`compileProgram`)**:
   - Each actor owns a single shared row `OwnedRow n Addr Val := Addr → Option (Tag n × Val)`,
     initially `emptyRow := fun _ => none`, where `Tag n := ℕ ×ₗ Fin n` is ordered
     lexicographically by natural counter first and owner ID second.
   - `.read addr cont` performs one atomic snapshot scan and returns the value associated with
     the greatest published tag at `addr`, or `P.initHeap addr` if no actor has published at `addr`.
   - `.write addr val next` executes in two actor steps: a selecting scan choosing counter
     `maxCounter mem addr + 1` (at least `1`) paired with the actor's ID, stored in `pending`,
     followed on the actor's next step by a `.put` updating only its own row at `addr` and
     advancing to `next`.
   - `.decide v next` directly emits `v` while preserving the actor's owned row.
   - `.noop next` executes a scan ignoring the result and advancing to `next`.

2. **Mathematical trace exposure and operational invariants**:
   - `execConfig`, `MicroStep`, `execMicroStep`, `PublishStep`, `selectTime`.
   - Owner-row coherence (`memory_eq_row`) and single-address/single-owner frame lemmas
     (`memory_succ_of_not_publish`, `memory_succ_of_publish`, `memory_changed_only_at_publish`).
   - Strict monotonicity of counters in each owner's address slot
     (`slot_publish_counter_lt`, `slot_mono_of_le`, `same_owner_publish_counter_strictMono`).
   - Exact pairing of selecting scans and publications (`pending_spec`, `selectTime_microStep`,
     `no_actor_step_between_select_and_publish`, `publish_before_any_other_original_step`),
     and liveness for actors scheduled infinitely often (`originalStep_infinitely_often`,
     `writeSelect_completes_of_infinitelyOften`).

3. **Concrete `WriteHistory` instantiation and effective-time bridge**:
   - `completedWrite` and `writeHistory : WriteHistory (PublishStep P inputs σ) Addr (Tag n) Val`,
     deriving `tag_lt_of_publish_le_start` and `same_addr_tag_injective` directly from slot
     ownership and monotonicity.
   - Soundness and completeness of `maxCounter`, `maxEntry`, and `readSnapshotVal` relative to
     actual publications (`maxEntry_eq_none_iff_no_published`,
     `maxEntry_some_imp_exists_isMaxPublishedTag`, `isMaxPublishedTag_imp_maxEntry_some`,
     `readSnapshotVal_effective_characterization`).
   - Effective-time actor ordering (`stepLinKey`, `stepLinKey_strictMono_same_actor`,
     `stepLinKey_publish_lt_nonPublish_iff`, `stepLinKey_cone_bound`) for a follow-up sorted
     infinite-schedule replay module.
-/

namespace DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot

open ReadWriteWaitFree (Schedule)
open SnapshotToWeaklySynchronous
  (SnapshotProgram SnapshotConfig EmittedDecision snapshotStep snapshotRun
   setAt setAt_self setAt_ne)
open RegisterTimestampLinearization (CompletedWrite WriteHistory)

universe u v w x

/-! ## Section 1: Tags, Owned Rows, and Snapshot Scanning Primitives -/

/-- Lexicographic timestamp tag `(counter, owner)` ordered by counter first, owner ID second. -/
abbrev Tag (n : ℕ) : Type := ℕ ×ₗ Fin n

private theorem toLex_le_iff {α : Type u} {β : Type v} [LT α] [LE β]
    {a₁ a₂ : α} {b₁ b₂ : β} :
    toLex (a₁, b₁) ≤ toLex (a₂, b₂) ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ ≤ b₂) := by
  constructor
  · intro h
    change Prod.Lex (· < ·) (· ≤ ·) (a₁, b₁) (a₂, b₂) at h
    cases h
    · left
      assumption
    · right
      exact ⟨rfl, by assumption⟩
  · rintro (hlt | ⟨rfl, hle⟩)
    · exact Prod.Lex.left _ _ hlt
    · exact Prod.Lex.right _ hle

private theorem toLex_lt_iff {α : Type u} {β : Type v} [LT α] [LT β]
    {a₁ a₂ : α} {b₁ b₂ : β} :
    toLex (a₁, b₁) < toLex (a₂, b₂) ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
  constructor
  · intro h
    change Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) at h
    cases h
    · left
      assumption
    · right
      exact ⟨rfl, by assumption⟩
  · rintro (hlt | ⟨rfl, hlt⟩)
    · exact Prod.Lex.left _ _ hlt
    · exact Prod.Lex.right _ hlt

theorem tag_le_iff {n : ℕ} {t₁ t₂ : Tag n} :
    t₁ ≤ t₂ ↔ (ofLex t₁).1 < (ofLex t₂).1 ∨
      ((ofLex t₁).1 = (ofLex t₂).1 ∧ (ofLex t₁).2 ≤ (ofLex t₂).2) := by
  change Prod.Lex (· < ·) (· ≤ ·) (ofLex t₁) (ofLex t₂) ↔ _
  rcases ofLex t₁ with ⟨a₁, b₁⟩
  rcases ofLex t₂ with ⟨a₂, b₂⟩
  exact toLex_le_iff

theorem tag_lt_iff {n : ℕ} {t₁ t₂ : Tag n} :
    t₁ < t₂ ↔ (ofLex t₁).1 < (ofLex t₂).1 ∨
      ((ofLex t₁).1 = (ofLex t₂).1 ∧ (ofLex t₁).2 < (ofLex t₂).2) := by
  change Prod.Lex (· < ·) (· < ·) (ofLex t₁) (ofLex t₂) ↔ _
  rcases ofLex t₁ with ⟨a₁, b₁⟩
  rcases ofLex t₂ with ⟨a₂, b₂⟩
  exact toLex_lt_iff

theorem tag_lt_of_counter_lt {n : ℕ} {t₁ t₂ : Tag n}
    (h : (ofLex t₁).1 < (ofLex t₂).1) : t₁ < t₂ :=
  tag_lt_iff.mpr (Or.inl h)

theorem tag_counter_le_of_le {n : ℕ} {t₁ t₂ : Tag n}
    (h : t₁ ≤ t₂) : (ofLex t₁).1 ≤ (ofLex t₂).1 := by
  rcases tag_le_iff.mp h with hlt | ⟨heq, _⟩
  · exact Nat.le_of_lt hlt
  · exact Nat.le_of_eq heq

@[simp] theorem ofLex_toLex_fst {n : ℕ} (c : ℕ) (i : Fin n) :
    (ofLex (toLex (c, i) : Tag n)).1 = c := rfl

@[simp] theorem ofLex_toLex_snd {n : ℕ} (c : ℕ) (i : Fin n) :
    (ofLex (toLex (c, i) : Tag n)).2 = i := rfl

/-- Single-writer shared row owned by one actor: maps each logical register address to
the actor's latest published `(tag, value)` pair, or `none` before its first write there. -/
abbrev OwnedRow (n : ℕ) (Addr : Type u) (Val : Type v) :=
  Addr → Option (Tag n × Val)

/-- Initial empty owned row with no published writes at any address. -/
def emptyRow {n : ℕ} {Addr : Type u} {Val : Type v} : OwnedRow n Addr Val :=
  fun _ => none

/-- Pointwise update of an owned row at a single address `addr`. -/
def updateRow {n : ℕ} {Addr : Type u} {Val : Type v} [DecidableEq Addr]
    (row : OwnedRow n Addr Val) (addr : Addr) (entry : Option (Tag n × Val)) :
    OwnedRow n Addr Val :=
  fun a => if a = addr then entry else row a

@[simp] theorem updateRow_self {n : ℕ} {Addr : Type u} {Val : Type v} [DecidableEq Addr]
    (row : OwnedRow n Addr Val) (addr : Addr) (entry : Option (Tag n × Val)) :
    updateRow row addr entry addr = entry := by
  simp [updateRow]

@[simp] theorem updateRow_ne {n : ℕ} {Addr : Type u} {Val : Type v} [DecidableEq Addr]
    (row : OwnedRow n Addr Val) {addr a : Addr} (h : a ≠ addr)
    (entry : Option (Tag n × Val)) :
    updateRow row addr entry a = row a := by
  simp [updateRow, h]

/-- Auxiliary prefix fold computing the maximum published counter at `addr` among owners `< m`. -/
def maxCounterAux {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) : (m : ℕ) → m ≤ n → ℕ
  | 0, _ => 0
  | m + 1, hm =>
      let prev := maxCounterAux mem addr m (Nat.le_of_succ_le hm)
      let cur := match mem ⟨m, hm⟩ addr with
        | none => 0
        | some (t, _) => (ofLex t).1
      max prev cur

/-- Maximum published counter at `addr` across all owner rows (or `0` if none are published). -/
def maxCounter {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) : ℕ :=
  maxCounterAux mem addr n (Nat.le_refl n)

private theorem le_maxCounterAux {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    ∀ (m : ℕ) (hm : m ≤ n) (j : Fin n), j.val < m →
      ∀ {t : Tag n} {v : Val}, mem j addr = some (t, v) →
        (ofLex t).1 ≤ maxCounterAux mem addr m hm
  | 0, _, _, hj, _, _, _ => by omega
  | m + 1, hm, j, hj, t, v, hmem => by
      dsimp only [maxCounterAux]
      by_cases hlt : j.val < m
      · have hprev := le_maxCounterAux mem addr m (Nat.le_of_succ_le hm) j hlt hmem
        exact Nat.le_trans hprev (Nat.le_max_left _ _)
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext (by change j.val = m; omega)
        subst hjeq
        rw [hmem]
        exact Nat.le_max_right _ _

/-- Every published entry at `addr` has counter at most `maxCounter mem addr`. -/
theorem le_maxCounter {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr)
    (j : Fin n) {t : Tag n} {v : Val} (hmem : mem j addr = some (t, v)) :
    (ofLex t).1 ≤ maxCounter mem addr :=
  le_maxCounterAux mem addr n (Nat.le_refl n) j j.isLt hmem

private theorem maxCounterAux_eq_zero_or_exists {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    ∀ (m : ℕ) (hm : m ≤ n),
      maxCounterAux mem addr m hm = 0 ∨
        ∃ j : Fin n, j.val < m ∧ ∃ t v, mem j addr = some (t, v) ∧
          (ofLex t).1 = maxCounterAux mem addr m hm
  | 0, _ => Or.inl rfl
  | m + 1, hm => by
      dsimp only [maxCounterAux]
      cases hmem : mem ⟨m, hm⟩ addr with
      | none =>
          have hmax :
              max (maxCounterAux mem addr m (Nat.le_of_succ_le hm)) 0 =
                maxCounterAux mem addr m (Nat.le_of_succ_le hm) := by omega
          rw [hmax]
          rcases maxCounterAux_eq_zero_or_exists mem addr m (Nat.le_of_succ_le hm) with
            h0 | ⟨j, hj, t, v, hmj, hcnt⟩
          · exact Or.inl h0
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, t, v, hmj, hcnt⟩
      | some tv =>
          rcases tv with ⟨t, v⟩
          by_cases hle : maxCounterAux mem addr m (Nat.le_of_succ_le hm) ≤ (ofLex t).1
          · have hmax :
                max (maxCounterAux mem addr m (Nat.le_of_succ_le hm)) (ofLex t).1 =
                  (ofLex t).1 := by omega
            rw [hmax]
            exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, t, v, hmem, rfl⟩
          · have hmax :
                max (maxCounterAux mem addr m (Nat.le_of_succ_le hm)) (ofLex t).1 =
                  maxCounterAux mem addr m (Nat.le_of_succ_le hm) := by omega
            rw [hmax]
            rcases maxCounterAux_eq_zero_or_exists mem addr m (Nat.le_of_succ_le hm) with
              h0 | ⟨j, hj, t', v', hmj, hcnt⟩
            · exact Or.inl h0
            · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, t', v', hmj, hcnt⟩

/-- `maxCounter mem addr` is either `0` or attained by some owner's published entry at `addr`. -/
theorem maxCounter_eq_zero_or_exists {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    maxCounter mem addr = 0 ∨
      ∃ j : Fin n, ∃ t v, mem j addr = some (t, v) ∧ (ofLex t).1 = maxCounter mem addr := by
  rcases maxCounterAux_eq_zero_or_exists mem addr n (Nat.le_refl n) with
    h0 | ⟨j, _, t, v, hmem, hcnt⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, t, v, hmem, hcnt⟩

/-- Keep the published entry whose tag is greatest, preferring the earlier
entry on a tie. -/
def pickGreaterEntry {n : ℕ} {Val : Type v}
    (a b : Option (Tag n × Val)) : Option (Tag n × Val) :=
  match a, b with
  | none, _ => b
  | _, none => a
  | some x, some y => if x.1 < y.1 then b else a

theorem pickGreaterEntry_eq_none_iff {n : ℕ} {Val : Type v}
    (a b : Option (Tag n × Val)) :
    pickGreaterEntry a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [pickGreaterEntry]
  split <;> simp

theorem pickGreaterEntry_some_mem {n : ℕ} {Val : Type v}
    {a b : Option (Tag n × Val)} {e : Tag n × Val}
    (h : pickGreaterEntry a b = some e) :
    a = some e ∨ b = some e := by
  cases a with
  | none => exact Or.inr h
  | some x =>
    cases b with
    | none => exact Or.inl (by simpa [pickGreaterEntry] using h)
    | some y =>
      simp only [pickGreaterEntry] at h
      split at h
      · exact Or.inr h
      · exact Or.inl h

theorem pickGreaterEntry_left_le {n : ℕ} {Val : Type v}
    {a b : Option (Tag n × Val)} {t t₁ : Tag n} {v v₁ : Val}
    (h : pickGreaterEntry a b = some (t, v)) (ha : a = some (t₁, v₁)) :
    t₁ ≤ t := by
  subst a
  cases b with
  | none =>
    have eq := congrArg Prod.fst (Option.some.inj (show some (t₁, v₁) = some (t, v) from h))
    exact le_of_eq eq
  | some y =>
    simp only [pickGreaterEntry] at h
    split at h
    · rename_i smaller
      have eq := congrArg Prod.fst (Option.some.inj h)
      change y.1 = t at eq
      rw [← eq]
      exact le_of_lt smaller
    · exact le_of_eq (congrArg Prod.fst (Option.some.inj h))

theorem pickGreaterEntry_right_le {n : ℕ} {Val : Type v}
    {a b : Option (Tag n × Val)} {t t₂ : Tag n} {v v₂ : Val}
    (h : pickGreaterEntry a b = some (t, v)) (hb : b = some (t₂, v₂)) :
    t₂ ≤ t := by
  subst b
  cases a with
  | none =>
    have eq := congrArg Prod.fst (Option.some.inj (show some (t₂, v₂) = some (t, v) from h))
    exact le_of_eq eq
  | some x =>
    simp only [pickGreaterEntry] at h
    split at h
    · exact le_of_eq (congrArg Prod.fst (Option.some.inj h))
    · rename_i smaller
      have eq := congrArg Prod.fst (Option.some.inj h)
      change x.1 = t at eq
      rw [← eq]
      exact le_of_not_gt smaller

/-- Auxiliary prefix fold computing the greatest-tag published entry at `addr` among owners `< m`. -/
def maxEntryAux {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    (m : ℕ) → m ≤ n → Option (Tag n × Val)
  | 0, _ => none
  | m + 1, hm =>
      pickGreaterEntry (maxEntryAux mem addr m (Nat.le_of_succ_le hm)) (mem ⟨m, hm⟩ addr)

/-- Published `(tag, val)` entry at `addr` with the greatest tag across all owner rows. -/
def maxEntry {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) : Option (Tag n × Val) :=
  maxEntryAux mem addr n (Nat.le_refl n)

private theorem maxEntryAux_eq_none_iff {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    ∀ (m : ℕ) (hm : m ≤ n),
      maxEntryAux mem addr m hm = none ↔ ∀ j : Fin n, j.val < m → mem j addr = none
  | 0, _ => by
      constructor
      · intro _ j hj
        omega
      · intro _
        rfl
  | m + 1, hm => by
      dsimp only [maxEntryAux]
      rw [pickGreaterEntry_eq_none_iff, maxEntryAux_eq_none_iff mem addr m (Nat.le_of_succ_le hm)]
      constructor
      · rintro ⟨hprev, hcur⟩ j hj
        by_cases hlt : j.val < m
        · exact hprev j hlt
        · have hjeq : j = ⟨m, hm⟩ := Fin.ext (by change j.val = m; omega)
          subst hjeq
          exact hcur
      · intro hall
        exact ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall ⟨m, hm⟩ (Nat.lt_succ_self m)⟩

theorem maxEntry_eq_none_iff {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    maxEntry mem addr = none ↔ ∀ j : Fin n, mem j addr = none := by
  unfold maxEntry
  rw [maxEntryAux_eq_none_iff]
  constructor
  · intro h j
    exact h j j.isLt
  · intro h j _
    exact h j

private theorem maxEntryAux_some_exists {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    ∀ (m : ℕ) (hm : m ≤ n) {t : Tag n} {v : Val},
      maxEntryAux mem addr m hm = some (t, v) →
        ∃ j : Fin n, j.val < m ∧ mem j addr = some (t, v)
  | 0, _, _, _, h => by simp [maxEntryAux] at h
  | m + 1, hm, t, v, h => by
      dsimp only [maxEntryAux] at h
      rcases pickGreaterEntry_some_mem h with hprev | hcur
      · rcases maxEntryAux_some_exists mem addr m (Nat.le_of_succ_le hm) hprev with
          ⟨j, hj, hmem⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hcur⟩

theorem maxEntry_some_exists {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) {t : Tag n} {v : Val}
    (h : maxEntry mem addr = some (t, v)) :
    ∃ j : Fin n, mem j addr = some (t, v) := by
  rcases maxEntryAux_some_exists mem addr n (Nat.le_refl n) h with ⟨j, _, hmem⟩
  exact ⟨j, hmem⟩

private theorem maxEntryAux_some_le {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) :
    ∀ (m : ℕ) (hm : m ≤ n) {t : Tag n} {v : Val},
      maxEntryAux mem addr m hm = some (t, v) →
        ∀ j : Fin n, j.val < m → ∀ {t' : Tag n} {v' : Val},
          mem j addr = some (t', v') → t' ≤ t
  | 0, _, _, _, _, _, hj, _, _, _ => by omega
  | m + 1, hm, t, v, h, j, hj, t', v', hmem => by
      dsimp only [maxEntryAux] at h
      by_cases hlt : j.val < m
      · cases hprev : maxEntryAux mem addr m (Nat.le_of_succ_le hm) with
        | none =>
            have hnone := (maxEntryAux_eq_none_iff mem addr m (Nat.le_of_succ_le hm)).mp hprev j hlt
            rw [hmem] at hnone
            cases hnone
        | some e₁ =>
            rcases e₁ with ⟨t₁, v₁⟩
            have hle₁ := maxEntryAux_some_le mem addr m (Nat.le_of_succ_le hm) hprev j hlt hmem
            have hle₂ := pickGreaterEntry_left_le h hprev
            exact le_trans hle₁ hle₂
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext (by change j.val = m; omega)
        subst hjeq
        exact pickGreaterEntry_right_le h hmem

theorem maxEntry_some_le {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) {t : Tag n} {v : Val}
    (h : maxEntry mem addr = some (t, v))
    (j : Fin n) {t' : Tag n} {v' : Val} (hmem : mem j addr = some (t', v')) :
    t' ≤ t :=
  maxEntryAux_some_le mem addr n (Nat.le_refl n) h j j.isLt hmem

theorem maxEntry_eq_some_of_mem_some {n : ℕ} {Addr : Type u} {Val : Type v}
    (mem : Fin n → OwnedRow n Addr Val) (addr : Addr)
    (j : Fin n) {t' : Tag n} {v' : Val} (hmem : mem j addr = some (t', v')) :
    ∃ t v, maxEntry mem addr = some (t, v) ∧ t' ≤ t := by
  cases hmax : maxEntry mem addr with
  | none =>
      have hnone := (maxEntry_eq_none_iff mem addr).mp hmax j
      rw [hmem] at hnone
      cases hnone
  | some tv =>
      rcases tv with ⟨t, v⟩
      exact ⟨t, v, rfl, maxEntry_some_le mem addr hmax j hmem⟩

/-- Value returned by a compiled `.read` scanning snapshot `mem` at `addr`. -/
def readSnapshotVal {n : ℕ} {Addr : Type u} {Val : Type v}
    (initHeap : Addr → Val) (mem : Fin n → OwnedRow n Addr Val) (addr : Addr) : Val :=
  match maxEntry mem addr with
  | none => initHeap addr
  | some (_, v) => v

theorem readSnapshotVal_eq_initHeap_of_none {n : ℕ} {Addr : Type u} {Val : Type v}
    (initHeap : Addr → Val) (mem : Fin n → OwnedRow n Addr Val) (addr : Addr)
    (h : maxEntry mem addr = none) :
    readSnapshotVal initHeap mem addr = initHeap addr := by
  simp [readSnapshotVal, h]

theorem readSnapshotVal_eq_of_some {n : ℕ} {Addr : Type u} {Val : Type v}
    (initHeap : Addr → Val) (mem : Fin n → OwnedRow n Addr Val) (addr : Addr)
    {t : Tag n} {v : Val} (h : maxEntry mem addr = some (t, v)) :
    readSnapshotVal initHeap mem addr = v := by
  simp [readSnapshotVal, h]

/-! ## Section 2: Clock-Free Read/Write-to-Snapshot Compiler -/

/-- A write whose timestamp has been selected during the scan phase and is awaiting
publication into the actor's owned row on its next scheduled step. -/
structure PendingWrite (n : ℕ) (Addr : Type u) (Val : Type v) (Local : Type w) where
  addr : Addr
  tag : Tag n
  val : Val
  next : Local

/-- Private compiled actor state: original local state, local mirror of the actor's owned
shared row, and optional pending write between selection and publication. No global clock
or step counter is stored. -/
structure CompiledLocal (n : ℕ) (Addr : Type u) (Val : Type v) (Local : Type w) where
  localState : Local
  row : OwnedRow n Addr Val
  pending : Option (PendingWrite n Addr Val Local)

/-- Compiled single-writer atomic-snapshot operation for actor `i` in state `s`. -/
def compileOp {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (i : Fin n) (s : CompiledLocal n Addr Val Local) :
    SnapshotToWeaklySynchronous.Op n (CompiledLocal n Addr Val Local) (OwnedRow n Addr Val) V :=
  match s.pending with
  | some pw =>
      let row' := updateRow s.row pw.addr (some (pw.tag, pw.val))
      .put row' { localState := pw.next, row := row', pending := none }
  | none =>
      match P.stepOp i s.localState with
      | .read addr next =>
          .read fun mem =>
            { localState := next (readSnapshotVal P.initHeap mem addr)
              row := s.row
              pending := none }
      | .write addr val next =>
          .read fun mem =>
            let tag : Tag n := toLex (maxCounter mem addr + 1, i)
            { localState := s.localState
              row := s.row
              pending := some { addr := addr, tag := tag, val := val, next := next } }
      | .decide v next =>
          .decide v
            { localState := next
              row := s.row
              pending := none }
      | .noop next =>
          .read fun _ =>
            { localState := next
              row := s.row
              pending := none }

/-- Compile an arbitrary MWMR read/write program `P` into a single-writer atomic-snapshot
program storing one `OwnedRow` per actor. -/
def compileProgram {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V) :
    SnapshotProgram n V (CompiledLocal n Addr Val Local) (OwnedRow n Addr Val) V where
  initState := fun i input =>
    { localState := P.initState i input
      row := emptyRow
      pending := none }
  initMemory := fun _ => emptyRow
  op := compileOp P

/-! ## Section 3: Execution Configuration and Mathematical Trace Exposure -/

private theorem snapshotRun_append_local {n : ℕ} {Input : Type x} {Local : Type u}
    {Shared : Type v} {V : Type w}
    (Q : SnapshotProgram n Input Local Shared V) (c : SnapshotConfig n Local Shared V)
    (xs ys : List (Fin n)) :
    snapshotRun Q c (xs ++ ys) = snapshotRun Q (snapshotRun Q c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.cons_append, SnapshotToWeaklySynchronous.snapshotRun_cons]
      exact ih (snapshotStep Q c a)

private theorem option_eq_some_get {α : Type u} {o : Option α} (h : o.isSome = true) :
    o = some (o.get h) := by
  cases o with
  | none => simp at h
  | some _ => rfl

private theorem option_get_eq_of_eq_some {α : Type u} {o : Option α} {a : α}
    (h : o = some a) (hs : o.isSome = true) : o.get hs = a := by
  subst h
  rfl

/-- Snapshot configuration reached after executing the length-`t` prefix of `σ` from `inputs`. -/
def execConfig {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) :
    SnapshotConfig n (CompiledLocal n Addr Val Local) (OwnedRow n Addr Val) V :=
  snapshotRun (compileProgram P) (SnapshotConfig.init (compileProgram P) inputs)
    (ReadWriteWaitFree.Schedule.take σ t)

@[simp] theorem execConfig_zero {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) :
    execConfig P inputs σ 0 = SnapshotConfig.init (compileProgram P) inputs := rfl

theorem execConfig_succ {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) :
    execConfig P inputs σ (t + 1) =
      snapshotStep (compileProgram P) (execConfig P inputs σ t) (σ t) := by
  unfold execConfig
  rw [ReadWriteWaitFree.Schedule.take, snapshotRun_append_local]
  rfl

/-- Mathematical classification of one compiled snapshot microstep. -/
inductive MicroStep (n : ℕ) (Addr : Type u) (Val : Type v) (Local : Type w) (V : Type) where
  | read (actor : Fin n) (addr : Addr) (val : Val) (next : Local)
  | writeSelect (actor : Fin n) (addr : Addr) (tag : Tag n) (val : Val) (next : Local)
  | writePublish (actor : Fin n) (addr : Addr) (tag : Tag n) (val : Val) (next : Local)
  | decide (actor : Fin n) (val : V) (next : Local)
  | noop (actor : Fin n) (next : Local)

/-- Actor executing a microstep. -/
def MicroStep.actor {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type} :
    MicroStep n Addr Val Local V → Fin n
  | .read i _ _ _ => i
  | .writeSelect i _ _ _ _ => i
  | .writePublish i _ _ _ _ => i
  | .decide i _ _ => i
  | .noop i _ => i

/-- `true` iff the microstep completes an original-level operation of `P`
(`.read`, `.writePublish`, `.decide`, or `.noop`); `false` only for the internal
timestamp-selection scan `.writeSelect`. -/
def MicroStep.isOriginalStep {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type} :
    MicroStep n Addr Val Local V → Bool
  | .writeSelect _ _ _ _ _ => false
  | _ => true

def MicroStep.isWriteSelect {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type} :
    MicroStep n Addr Val Local V → Bool
  | .writeSelect _ _ _ _ _ => true
  | _ => false

def MicroStep.isWritePublish {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type} :
    MicroStep n Addr Val Local V → Bool
  | .writePublish _ _ _ _ _ => true
  | _ => false

/-- Microstep executed by actor `i` from snapshot configuration `c`. -/
def stepMicroStep {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (c : SnapshotConfig n (CompiledLocal n Addr Val Local) (OwnedRow n Addr Val) V)
    (i : Fin n) : MicroStep n Addr Val Local V :=
  match (c.state i).pending with
  | some pw => .writePublish i pw.addr pw.tag pw.val pw.next
  | none =>
      match P.stepOp i (c.state i).localState with
      | .read addr next =>
          let v := readSnapshotVal P.initHeap c.memory addr
          .read i addr v (next v)
      | .write addr val next =>
          let tag : Tag n := toLex (maxCounter c.memory addr + 1, i)
          .writeSelect i addr tag val next
      | .decide v next =>
          .decide i v next
      | .noop next =>
          .noop i next

/-- Microstep realized at discrete time `t` in the compiled snapshot run `(P, inputs, σ)`. -/
def execMicroStep {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) :
    MicroStep n Addr Val Local V :=
  stepMicroStep P (execConfig P inputs σ t) (σ t)

theorem execMicroStep_actor {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) :
    (execMicroStep P inputs σ t).actor = σ t := by
  unfold execMicroStep stepMicroStep
  cases ((execConfig P inputs σ t).state (σ t)).pending with
  | some _ => rfl
  | none =>
      cases P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState <;> rfl

/-- Pending write (if any) held by the scheduled actor `σ t` immediately before step `t`. -/
def pendingAt {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) :
    Option (PendingWrite n Addr Val Local) :=
  ((execConfig P inputs σ t).state (σ t)).pending

/-- Index type of all completed writes in the execution `(P, inputs, σ)`, identified
uniquely by their publication step index `p : ℕ`. -/
abbrev PublishStep {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) : Type :=
  { p : ℕ // (pendingAt P inputs σ p).isSome = true }

theorem execMicroStep_eq_read_iff {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (i : Fin n) (addr : Addr) (val : Val) (next : Local) :
    execMicroStep P inputs σ t = .read i addr val next ↔
      σ t = i ∧
      pendingAt P inputs σ t = none ∧
      ∃ cont,
        P.stepOp i ((execConfig P inputs σ t).state i).localState = .read addr cont ∧
        val = readSnapshotVal P.initHeap (execConfig P inputs σ t).memory addr ∧
        next = cont val := by
  constructor
  · intro h
    unfold execMicroStep stepMicroStep at h
    cases hpend : ((execConfig P inputs σ t).state (σ t)).pending with
    | some pw =>
        rw [hpend] at h
        cases h
    | none =>
        rw [hpend] at h
        cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
        | read a cont =>
            rw [hop] at h
            dsimp only at h
            injection h with hi ha hv hnx
            subst hi
            subst ha
            subst hv
            subst hnx
            exact ⟨rfl, hpend, cont, hop, rfl, rfl⟩
        | write _ _ _ =>
            rw [hop] at h
            cases h
        | decide _ _ =>
            rw [hop] at h
            cases h
        | noop _ =>
            rw [hop] at h
            cases h
  · rintro ⟨rfl, hpend, cont, hop, rfl, rfl⟩
    unfold execMicroStep stepMicroStep
    unfold pendingAt at hpend
    rw [hpend, hop]

theorem execMicroStep_eq_writeSelect_iff
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (i : Fin n) (addr : Addr) (tag : Tag n) (val : Val) (next : Local) :
    execMicroStep P inputs σ t = .writeSelect i addr tag val next ↔
      σ t = i ∧
      pendingAt P inputs σ t = none ∧
      P.stepOp i ((execConfig P inputs σ t).state i).localState = .write addr val next ∧
      tag = toLex (maxCounter (execConfig P inputs σ t).memory addr + 1, i) := by
  constructor
  · intro h
    unfold execMicroStep stepMicroStep at h
    cases hpend : ((execConfig P inputs σ t).state (σ t)).pending with
    | some pw =>
        rw [hpend] at h
        cases h
    | none =>
        rw [hpend] at h
        cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
        | read _ _ =>
            rw [hop] at h
            cases h
        | write a v nx =>
            rw [hop] at h
            dsimp only at h
            injection h with hi ha htag hv hnx
            subst hi
            subst ha
            subst htag
            subst hv
            subst hnx
            exact ⟨rfl, hpend, hop, rfl⟩
        | decide _ _ =>
            rw [hop] at h
            cases h
        | noop _ =>
            rw [hop] at h
            cases h
  · rintro ⟨rfl, hpend, hop, rfl⟩
    unfold execMicroStep stepMicroStep
    unfold pendingAt at hpend
    rw [hpend, hop]

theorem execMicroStep_eq_writePublish_iff
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (i : Fin n) (addr : Addr) (tag : Tag n) (val : Val) (next : Local) :
    execMicroStep P inputs σ t = .writePublish i addr tag val next ↔
      σ t = i ∧
      pendingAt P inputs σ t = some { addr := addr, tag := tag, val := val, next := next } := by
  constructor
  · intro h
    unfold execMicroStep stepMicroStep at h
    cases hpend : ((execConfig P inputs σ t).state (σ t)).pending with
    | none =>
        rw [hpend] at h
        cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState <;>
          rw [hop] at h <;> cases h
    | some pw =>
        rw [hpend] at h
        cases pw with
        | mk a tg v nx =>
            dsimp only at h
            injection h with hi ha htag hv hnx
            subst hi
            subst ha
            subst htag
            subst hv
            subst hnx
            exact ⟨rfl, hpend⟩
  · rintro ⟨rfl, hpend⟩
    unfold execMicroStep stepMicroStep
    unfold pendingAt at hpend
    rw [hpend]

theorem execMicroStep_eq_decide_iff
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (i : Fin n) (v : V) (next : Local) :
    execMicroStep P inputs σ t = .decide i v next ↔
      σ t = i ∧
      pendingAt P inputs σ t = none ∧
      P.stepOp i ((execConfig P inputs σ t).state i).localState = .decide v next := by
  constructor
  · intro h
    unfold execMicroStep stepMicroStep at h
    cases hpend : ((execConfig P inputs σ t).state (σ t)).pending with
    | some _ =>
        rw [hpend] at h
        cases h
    | none =>
        rw [hpend] at h
        cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
        | decide v' nx =>
            rw [hop] at h
            injection h with hi hv hnx
            subst hi
            subst hv
            subst hnx
            exact ⟨rfl, hpend, hop⟩
        | read _ _ => rw [hop] at h; cases h
        | write _ _ _ => rw [hop] at h; cases h
        | noop _ => rw [hop] at h; cases h
  · rintro ⟨rfl, hpend, hop⟩
    unfold execMicroStep stepMicroStep
    unfold pendingAt at hpend
    rw [hpend, hop]

theorem execMicroStep_eq_noop_iff
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (i : Fin n) (next : Local) :
    execMicroStep P inputs σ t = .noop i next ↔
      σ t = i ∧
      pendingAt P inputs σ t = none ∧
      P.stepOp i ((execConfig P inputs σ t).state i).localState = .noop next := by
  constructor
  · intro h
    unfold execMicroStep stepMicroStep at h
    cases hpend : ((execConfig P inputs σ t).state (σ t)).pending with
    | some _ =>
        rw [hpend] at h
        cases h
    | none =>
        rw [hpend] at h
        cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
        | noop nx =>
            rw [hop] at h
            injection h with hi hnx
            subst hi
            subst hnx
            exact ⟨rfl, hpend, hop⟩
        | read _ _ => rw [hop] at h; cases h
        | write _ _ _ => rw [hop] at h; cases h
        | decide _ _ => rw [hop] at h; cases h
  · rintro ⟨rfl, hpend, hop⟩
    unfold execMicroStep stepMicroStep
    unfold pendingAt at hpend
    rw [hpend, hop]

theorem execConfig_succ_state_ne
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) {i : Fin n} (hi : i ≠ σ t) :
    (execConfig P inputs σ (t + 1)).state i = (execConfig P inputs σ t).state i := by
  rw [execConfig_succ]
  unfold snapshotStep
  cases (compileProgram P).op (σ t) ((execConfig P inputs σ t).state (σ t)) <;>
    simp [hi]

theorem execConfig_succ_memory_ne
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) {i : Fin n} (hi : i ≠ σ t) :
    (execConfig P inputs σ (t + 1)).memory i = (execConfig P inputs σ t).memory i := by
  rw [execConfig_succ]
  unfold snapshotStep
  cases (compileProgram P).op (σ t) ((execConfig P inputs σ t).state (σ t)) <;>
    simp [hi]

theorem execConfig_succ_of_writePublish
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {pw : PendingWrite n Addr Val Local}
    (hpend : pendingAt P inputs σ t = some pw) :
    execConfig P inputs σ (t + 1) =
      { state := setAt (execConfig P inputs σ t).state (σ t)
          { localState := pw.next
            row := updateRow ((execConfig P inputs σ t).state (σ t)).row pw.addr
              (some (pw.tag, pw.val))
            pending := none }
        memory := setAt (execConfig P inputs σ t).memory (σ t)
          (updateRow ((execConfig P inputs σ t).state (σ t)).row pw.addr
            (some (pw.tag, pw.val)))
        decisions := (execConfig P inputs σ t).decisions } := by
  rw [execConfig_succ]
  unfold pendingAt at hpend
  simp only [snapshotStep, compileProgram, compileOp, hpend]

theorem execConfig_succ_of_read
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {addr : Addr} {cont : Val → Local}
    (hpend : pendingAt P inputs σ t = none)
    (hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState = .read addr cont) :
    execConfig P inputs σ (t + 1) =
      { state := setAt (execConfig P inputs σ t).state (σ t)
          { localState := cont (readSnapshotVal P.initHeap (execConfig P inputs σ t).memory addr)
            row := ((execConfig P inputs σ t).state (σ t)).row
            pending := none }
        memory := (execConfig P inputs σ t).memory
        decisions := (execConfig P inputs σ t).decisions } := by
  rw [execConfig_succ]
  unfold pendingAt at hpend
  simp only [snapshotStep, compileProgram, compileOp, hpend, hop]

theorem execConfig_succ_of_writeSelect
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {addr : Addr} {val : Val} {next : Local}
    (hpend : pendingAt P inputs σ t = none)
    (hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState = .write addr val next) :
    execConfig P inputs σ (t + 1) =
      { state := setAt (execConfig P inputs σ t).state (σ t)
          { localState := ((execConfig P inputs σ t).state (σ t)).localState
            row := ((execConfig P inputs σ t).state (σ t)).row
            pending := some
              { addr := addr
                tag := toLex (maxCounter (execConfig P inputs σ t).memory addr + 1, σ t)
                val := val
                next := next } }
        memory := (execConfig P inputs σ t).memory
        decisions := (execConfig P inputs σ t).decisions } := by
  rw [execConfig_succ]
  unfold pendingAt at hpend
  simp only [snapshotStep, compileProgram, compileOp, hpend, hop]

theorem execConfig_succ_of_decide
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {v : V} {next : Local}
    (hpend : pendingAt P inputs σ t = none)
    (hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState = .decide v next) :
    execConfig P inputs σ (t + 1) =
      { state := setAt (execConfig P inputs σ t).state (σ t)
          { localState := next
            row := ((execConfig P inputs σ t).state (σ t)).row
            pending := none }
        memory := (execConfig P inputs σ t).memory
        decisions := (execConfig P inputs σ t).decisions ++ [⟨σ t, v⟩] } := by
  rw [execConfig_succ]
  unfold pendingAt at hpend
  simp only [snapshotStep, compileProgram, compileOp, hpend, hop]

theorem execConfig_succ_of_noop
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {next : Local}
    (hpend : pendingAt P inputs σ t = none)
    (hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState = .noop next) :
    execConfig P inputs σ (t + 1) =
      { state := setAt (execConfig P inputs σ t).state (σ t)
          { localState := next
            row := ((execConfig P inputs σ t).state (σ t)).row
            pending := none }
        memory := (execConfig P inputs σ t).memory
        decisions := (execConfig P inputs σ t).decisions } := by
  rw [execConfig_succ]
  unfold pendingAt at hpend
  simp only [snapshotStep, compileProgram, compileOp, hpend, hop]

theorem decisions_succ_of_decide
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {i : Fin n} {v : V} {next : Local}
    (h : execMicroStep P inputs σ t = .decide i v next) :
    (execConfig P inputs σ (t + 1)).decisions =
      (execConfig P inputs σ t).decisions ++ [⟨i, v⟩] := by
  rcases (execMicroStep_eq_decide_iff P inputs σ t i v next).mp h with ⟨rfl, hpend, hop⟩
  rw [execConfig_succ_of_decide P inputs σ t hpend hop]

theorem decisions_succ_of_not_decide
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (h : ∀ i v next, execMicroStep P inputs σ t ≠ .decide i v next) :
    (execConfig P inputs σ (t + 1)).decisions = (execConfig P inputs σ t).decisions := by
  cases hpend : pendingAt P inputs σ t with
  | some pw =>
      rw [execConfig_succ_of_writePublish P inputs σ t hpend]
  | none =>
      cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
      | read addr cont =>
          rw [execConfig_succ_of_read P inputs σ t hpend hop]
      | write addr val next =>
          rw [execConfig_succ_of_writeSelect P inputs σ t hpend hop]
      | decide v next =>
          exact absurd ((execMicroStep_eq_decide_iff P inputs σ t (σ t) v next).mpr
            ⟨rfl, hpend, hop⟩) (h (σ t) v next)
      | noop next =>
          rw [execConfig_succ_of_noop P inputs σ t hpend hop]

/-- Exact characterization of emitted decisions in a compiled snapshot prefix: a decision
`⟨i, v⟩` appears in `decisions` by time `t` iff actor `i` executes a `.decide i v next`
microstep at some step `r < t`. -/
theorem mem_decisions_iff
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (d : EmittedDecision n V) :
    d ∈ (execConfig P inputs σ t).decisions ↔
      ∃ r < t, ∃ next, execMicroStep P inputs σ r = .decide d.actor d.value next := by
  induction t with
  | zero =>
      simp only [execConfig_zero, SnapshotConfig.init, List.not_mem_nil, false_iff]
      rintro ⟨r, hr, _⟩
      omega
  | succ t ih =>
      cases hstep : execMicroStep P inputs σ t with
      | decide i v next =>
          rw [decisions_succ_of_decide P inputs σ t hstep, List.mem_append, List.mem_singleton, ih]
          constructor
          · rintro (⟨r, hr, nx, hms⟩ | rfl)
            · exact ⟨r, Nat.lt_succ_of_lt hr, nx, hms⟩
            · exact ⟨t, Nat.lt_succ_self t, next, hstep⟩
          · rintro ⟨r, hr, nx, hms⟩
            by_cases hrt : r < t
            · exact Or.inl ⟨r, hrt, nx, hms⟩
            · have hreq : r = t := by omega
              subst hreq
              rw [hstep] at hms
              injection hms with hi hv _
              right
              cases d with
              | mk di dv =>
                  dsimp only at hi hv
                  subst hi
                  subst hv
                  rfl
      | read _ _ _ _ =>
          rw [decisions_succ_of_not_decide P inputs σ t (by intro _ _ _; rw [hstep]; simp), ih]
          constructor
          · rintro ⟨r, hr, nx, hms⟩
            exact ⟨r, Nat.lt_succ_of_lt hr, nx, hms⟩
          · rintro ⟨r, hr, nx, hms⟩
            by_cases hrt : r < t
            · exact ⟨r, hrt, nx, hms⟩
            · have hreq : r = t := by omega
              subst hreq
              rw [hstep] at hms
              cases hms
      | writeSelect _ _ _ _ _ =>
          rw [decisions_succ_of_not_decide P inputs σ t (by intro _ _ _; rw [hstep]; simp), ih]
          constructor
          · rintro ⟨r, hr, nx, hms⟩
            exact ⟨r, Nat.lt_succ_of_lt hr, nx, hms⟩
          · rintro ⟨r, hr, nx, hms⟩
            by_cases hrt : r < t
            · exact ⟨r, hrt, nx, hms⟩
            · have hreq : r = t := by omega
              subst hreq
              rw [hstep] at hms
              cases hms
      | writePublish _ _ _ _ _ =>
          rw [decisions_succ_of_not_decide P inputs σ t (by intro _ _ _; rw [hstep]; simp), ih]
          constructor
          · rintro ⟨r, hr, nx, hms⟩
            exact ⟨r, Nat.lt_succ_of_lt hr, nx, hms⟩
          · rintro ⟨r, hr, nx, hms⟩
            by_cases hrt : r < t
            · exact ⟨r, hrt, nx, hms⟩
            · have hreq : r = t := by omega
              subst hreq
              rw [hstep] at hms
              cases hms
      | noop _ _ =>
          rw [decisions_succ_of_not_decide P inputs σ t (by intro _ _ _; rw [hstep]; simp), ih]
          constructor
          · rintro ⟨r, hr, nx, hms⟩
            exact ⟨r, Nat.lt_succ_of_lt hr, nx, hms⟩
          · rintro ⟨r, hr, nx, hms⟩
            by_cases hrt : r < t
            · exact ⟨r, hrt, nx, hms⟩
            · have hreq : r = t := by omega
              subst hreq
              rw [hstep] at hms
              cases hms

/-! ## Section 4: Owner-Row Coherence, Frame Properties, and Ownership Invariants -/

/-- **Owner-row coherence invariant**: at every step `t`, actor `i`'s shared snapshot cell
equals its private `row` mirror. -/
theorem memory_eq_row
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (i : Fin n) :
    (execConfig P inputs σ t).memory i = ((execConfig P inputs σ t).state i).row := by
  induction t generalizing i with
  | zero =>
      rfl
  | succ t ih =>
      by_cases hi : i = σ t
      · subst hi
        cases hpend : pendingAt P inputs σ t with
        | some pw =>
            rw [execConfig_succ_of_writePublish P inputs σ t hpend]
            simp only [setAt_self]
        | none =>
            cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
            | read addr cont =>
                rw [execConfig_succ_of_read P inputs σ t hpend hop]
                simp only [setAt_self]
                exact ih (σ t)
            | write addr val next =>
                rw [execConfig_succ_of_writeSelect P inputs σ t hpend hop]
                simp only [setAt_self]
                exact ih (σ t)
            | decide v next =>
                rw [execConfig_succ_of_decide P inputs σ t hpend hop]
                simp only [setAt_self]
                exact ih (σ t)
            | noop next =>
                rw [execConfig_succ_of_noop P inputs σ t hpend hop]
                simp only [setAt_self]
                exact ih (σ t)
      · rw [execConfig_succ_memory_ne P inputs σ t hi,
            execConfig_succ_state_ne P inputs σ t hi]
        exact ih i

/-- Non-publishing steps leave the entire shared memory unchanged. -/
theorem memory_succ_of_not_publish
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (hpend : pendingAt P inputs σ t = none) :
    (execConfig P inputs σ (t + 1)).memory = (execConfig P inputs σ t).memory := by
  cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
  | read addr cont =>
      rw [execConfig_succ_of_read P inputs σ t hpend hop]
  | write addr val next =>
      rw [execConfig_succ_of_writeSelect P inputs σ t hpend hop]
  | decide v next =>
      rw [execConfig_succ_of_decide P inputs σ t hpend hop]
  | noop next =>
      rw [execConfig_succ_of_noop P inputs σ t hpend hop]

/-- A publishing step updates only actor `σ t`'s row at the single requested address `pw.addr`. -/
theorem memory_succ_of_publish
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {pw : PendingWrite n Addr Val Local}
    (hpend : pendingAt P inputs σ t = some pw) :
    (execConfig P inputs σ (t + 1)).memory =
      setAt (execConfig P inputs σ t).memory (σ t)
        (updateRow ((execConfig P inputs σ t).memory (σ t)) pw.addr (some (pw.tag, pw.val))) := by
  rw [execConfig_succ_of_writePublish P inputs σ t hpend]
  dsimp only
  rw [← memory_eq_row P inputs σ t (σ t)]

theorem memory_succ_ne_addr_of_publish
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    {pw : PendingWrite n Addr Val Local}
    (hpend : pendingAt P inputs σ t = some pw)
    {a : Addr} (ha : a ≠ pw.addr) :
    (execConfig P inputs σ (t + 1)).memory (σ t) a =
      (execConfig P inputs σ t).memory (σ t) a := by
  rw [memory_succ_of_publish P inputs σ t hpend, setAt_self, updateRow_ne _ ha]

/-- **Frame invariant**: shared memory cell `(j, a)` can change at step `t` only if `j = σ t`
and `σ t` is publishing a pending write targeting `a`. -/
theorem memory_changed_only_at_publish
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (j : Fin n) (a : Addr)
    (hchg : (execConfig P inputs σ (t + 1)).memory j a ≠
      (execConfig P inputs σ t).memory j a) :
    σ t = j ∧ ∃ pw, pendingAt P inputs σ t = some pw ∧ pw.addr = a := by
  cases hpend : pendingAt P inputs σ t with
  | none =>
      rw [memory_succ_of_not_publish P inputs σ t hpend] at hchg
      exact absurd rfl hchg
  | some pw =>
      by_cases hj : j = σ t
      · subst hj
        by_cases ha : a = pw.addr
        · exact ⟨rfl, pw, rfl, ha.symm⟩
        · rw [memory_succ_ne_addr_of_publish P inputs σ t hpend ha] at hchg
          exact absurd rfl hchg
      · rw [execConfig_succ_memory_ne P inputs σ t hj] at hchg
        exact absurd rfl hchg

/-- An actor's compiled local state is unchanged over any interval in which it takes no steps. -/
theorem state_unchanged_of_no_actor_step
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (i : Fin n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hno : ∀ k, t₁ ≤ k → k < t₂ → σ k ≠ i) :
    (execConfig P inputs σ t₂).state i = (execConfig P inputs σ t₁).state i := by
  induction t₂ with
  | zero =>
      have h0 : t₁ = 0 := by omega
      subst h0
      rfl
  | succ t₂ ih =>
      by_cases heq : t₁ = t₂ + 1
      · subst heq
        rfl
      · have hne : i ≠ σ t₂ := Ne.symm (hno t₂ (by omega) (Nat.lt_succ_self t₂))
        rw [execConfig_succ_state_ne P inputs σ t₂ hne]
        exact ih (by omega) (fun k hk1 hk2 => hno k hk1 (Nat.lt_succ_of_lt hk2))

/-- An actor's owned shared row is unchanged over any interval in which it takes no steps. -/
theorem memory_unchanged_of_no_actor_step
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (i : Fin n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hno : ∀ k, t₁ ≤ k → k < t₂ → σ k ≠ i) :
    (execConfig P inputs σ t₂).memory i = (execConfig P inputs σ t₁).memory i := by
  rw [memory_eq_row, memory_eq_row, state_unchanged_of_no_actor_step P inputs σ i hle hno]

private theorem slot_and_pending_owner_pos
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) :
    (∀ (j : Fin n) (a : Addr) (tg : Tag n) (v : Val),
      (execConfig P inputs σ t).memory j a = some (tg, v) →
        (ofLex tg).2 = j ∧ 0 < (ofLex tg).1) ∧
    (∀ (j : Fin n) (pw : PendingWrite n Addr Val Local),
      ((execConfig P inputs σ t).state j).pending = some pw →
        (ofLex pw.tag).2 = j ∧ 0 < (ofLex pw.tag).1) := by
  induction t with
  | zero =>
      constructor
      · intro j a tg v hmem
        simp [execConfig_zero, SnapshotConfig.init, compileProgram, emptyRow] at hmem
      · intro j pw hpend
        simp [execConfig_zero, SnapshotConfig.init, compileProgram] at hpend
  | succ t ih =>
      rcases ih with ⟨ihSlot, ihPend⟩
      cases hpend : pendingAt P inputs σ t with
      | some pw =>
          constructor
          · intro j a tg v hmem
            rw [memory_succ_of_publish P inputs σ t hpend] at hmem
            by_cases hj : j = σ t
            · subst hj
              rw [setAt_self] at hmem
              by_cases ha : a = pw.addr
              · subst ha
                rw [updateRow_self] at hmem
                injection hmem with heq
                injection heq with htg _
                subst htg
                exact ihPend (σ t) pw hpend
              · rw [updateRow_ne _ ha] at hmem
                exact ihSlot (σ t) a tg v hmem
            · rw [setAt_ne _ hj] at hmem
              exact ihSlot j a tg v hmem
          · intro j pw' hpend'
            by_cases hj : j = σ t
            · subst hj
              rw [execConfig_succ_of_writePublish P inputs σ t hpend] at hpend'
              simp at hpend'
            · rw [execConfig_succ_state_ne P inputs σ t hj] at hpend'
              exact ihPend j pw' hpend'
      | none =>
          constructor
          · intro j a tg v hmem
            rw [memory_succ_of_not_publish P inputs σ t hpend] at hmem
            exact ihSlot j a tg v hmem
          · intro j pw' hpend'
            by_cases hj : j = σ t
            · subst hj
              cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
              | read addr cont =>
                  rw [execConfig_succ_of_read P inputs σ t hpend hop] at hpend'
                  simp at hpend'
              | write addr val next =>
                  rw [execConfig_succ_of_writeSelect P inputs σ t hpend hop] at hpend'
                  simp only [setAt_self] at hpend'
                  injection hpend' with hpw
                  subst hpw
                  exact ⟨rfl, Nat.succ_pos _⟩
              | decide v next =>
                  rw [execConfig_succ_of_decide P inputs σ t hpend hop] at hpend'
                  simp at hpend'
              | noop next =>
                  rw [execConfig_succ_of_noop P inputs σ t hpend hop] at hpend'
                  simp at hpend'
            · rw [execConfig_succ_state_ne P inputs σ t hj] at hpend'
              exact ihPend j pw' hpend'

/-- Every entry in owner `j`'s row carries owner ID `j` and a positive counter. -/
theorem slot_owner_and_pos
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (j : Fin n) (a : Addr) {tg : Tag n} {v : Val}
    (hmem : (execConfig P inputs σ t).memory j a = some (tg, v)) :
    (ofLex tg).2 = j ∧ 0 < (ofLex tg).1 :=
  (slot_and_pending_owner_pos P inputs σ t).1 j a tg v hmem

/-- Every pending write of actor `j` carries owner ID `j` and a positive counter. -/
theorem pending_owner_and_pos
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (j : Fin n) {pw : PendingWrite n Addr Val Local}
    (hpend : ((execConfig P inputs σ t).state j).pending = some pw) :
    (ofLex pw.tag).2 = j ∧ 0 < (ofLex pw.tag).1 :=
  (slot_and_pending_owner_pos P inputs σ t).2 j pw hpend

/-! ## Section 5: Selecting-to-Publishing Pairing and Cofinal Liveness -/

/-- Most recent step strictly before `t` taken by actor `i`, if any. -/
def lastActorStepBefore {n : ℕ} (σ : Schedule n) (i : Fin n) : ℕ → Option ℕ
  | 0 => none
  | t + 1 => if σ t = i then some t else lastActorStepBefore σ i t

theorem lastActorStepBefore_eq_some_spec {n : ℕ} (σ : Schedule n) (i : Fin n) :
    ∀ {t s : ℕ}, lastActorStepBefore σ i t = some s →
      s < t ∧ σ s = i ∧ ∀ k, s < k → k < t → σ k ≠ i
  | 0, _, h => by simp [lastActorStepBefore] at h
  | t + 1, s, h => by
      unfold lastActorStepBefore at h
      split at h
      · rename_i hσ
        injection h with hs
        subst hs
        exact ⟨Nat.lt_succ_self t, hσ, fun k hk1 hk2 => by omega⟩
      · rename_i hne
        rcases lastActorStepBefore_eq_some_spec σ i h with ⟨hlt, hσs, hno⟩
        refine ⟨Nat.lt_succ_of_lt hlt, hσs, fun k hk1 hk2 => ?_⟩
        by_cases hkt : k < t
        · exact hno k hk1 hkt
        · have hkeq : k = t := by omega
          subst hkeq
          exact hne

theorem lastActorStepBefore_eq_some_of_spec {n : ℕ} (σ : Schedule n) (i : Fin n) :
    ∀ {t s : ℕ}, s < t → σ s = i → (∀ k, s < k → k < t → σ k ≠ i) →
      lastActorStepBefore σ i t = some s
  | 0, _, hlt, _, _ => by omega
  | t + 1, s, hlt, hσs, hno => by
      unfold lastActorStepBefore
      by_cases hst : s = t
      · subst hst
        simp [hσs]
      · have hne : σ t ≠ i := hno t (by omega) (Nat.lt_succ_self t)
        simp only [hne, ↓reduceIte]
        exact lastActorStepBefore_eq_some_of_spec σ i (by omega) hσs
          (fun k hk1 hk2 => hno k hk1 (Nat.lt_succ_of_lt hk2))

theorem lastActorStepBefore_eq_none_iff {n : ℕ} (σ : Schedule n) (i : Fin n) :
    ∀ t : ℕ, lastActorStepBefore σ i t = none ↔ ∀ k, k < t → σ k ≠ i
  | 0 => by
      constructor
      · intro _ k hk; omega
      · intro _; rfl
  | t + 1 => by
      unfold lastActorStepBefore
      by_cases hσ : σ t = i
      · simp only [hσ, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro hall; exact absurd hσ (hall t (Nat.lt_succ_self t))
      · simp only [hσ, ↓reduceIte, lastActorStepBefore_eq_none_iff σ i t]
        constructor
        · intro hall k hk
          by_cases hkt : k < t
          · exact hall k hkt
          · have hkeq : k = t := by omega
            subst hkeq
            exact hσ
        · intro hall k hk
          exact hall k (Nat.lt_succ_of_lt hk)

/-- Every pending write held by actor `i` at time `t` was created at the immediately
preceding step of actor `i` (i.e. `lastActorStepBefore σ i t`), which was a matching
`.writeSelect` microstep. -/
theorem pending_spec
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (i : Fin n)
    (pw : PendingWrite n Addr Val Local)
    (hpend : ((execConfig P inputs σ t).state i).pending = some pw) :
    ∃ s, lastActorStepBefore σ i t = some s ∧
      execMicroStep P inputs σ s = .writeSelect i pw.addr pw.tag pw.val pw.next := by
  induction t with
  | zero =>
      simp [execConfig_zero, SnapshotConfig.init, compileProgram] at hpend
  | succ t ih =>
      by_cases hi : i = σ t
      · subst hi
        cases hprev : pendingAt P inputs σ t with
        | some pw₀ =>
            rw [execConfig_succ_of_writePublish P inputs σ t hprev] at hpend
            simp at hpend
        | none =>
            cases hop : P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState with
            | read addr cont =>
                rw [execConfig_succ_of_read P inputs σ t hprev hop] at hpend
                simp at hpend
            | decide v next =>
                rw [execConfig_succ_of_decide P inputs σ t hprev hop] at hpend
                simp at hpend
            | noop next =>
                rw [execConfig_succ_of_noop P inputs σ t hprev hop] at hpend
                simp at hpend
            | write addr val next =>
                rw [execConfig_succ_of_writeSelect P inputs σ t hprev hop] at hpend
                simp only [setAt_self] at hpend
                injection hpend with hpw
                subst hpw
                refine ⟨t, ?_, ?_⟩
                · simp [lastActorStepBefore]
                · exact (execMicroStep_eq_writeSelect_iff P inputs σ t (σ t) addr _ val next).mpr
                    ⟨rfl, hprev, hop, rfl⟩
      · rw [execConfig_succ_state_ne P inputs σ t hi] at hpend
        rcases ih hpend with ⟨s, hs, hms⟩
        refine ⟨s, ?_, hms⟩
        have hne : σ t ≠ i := Ne.symm hi
        simp [lastActorStepBefore, hne, hs]

theorem lastActorStepBefore_isSome_of_publishStep
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    (lastActorStepBefore σ (σ w.1) w.1).isSome = true := by
  have hpend := option_eq_some_get w.2
  rcases pending_spec P inputs σ w.1 (σ w.1) _ hpend with ⟨s, hs, _⟩
  rw [hs]
  rfl

/-- Discrete time of the selecting snapshot microstep corresponding to a completed write `w`. -/
def selectTime {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) : ℕ :=
  (lastActorStepBefore σ (σ w.1) w.1).get
    (lastActorStepBefore_isSome_of_publishStep P inputs σ w)

theorem lastActorStepBefore_selectTime
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    lastActorStepBefore σ (σ w.1) w.1 = some (selectTime P inputs σ w) :=
  option_eq_some_get (lastActorStepBefore_isSome_of_publishStep P inputs σ w)

theorem selectTime_lt_publishStep
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    selectTime P inputs σ w < w.1 :=
  (lastActorStepBefore_eq_some_spec σ (σ w.1) (lastActorStepBefore_selectTime P inputs σ w)).1

theorem selectTime_actor
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    σ (selectTime P inputs σ w) = σ w.1 :=
  (lastActorStepBefore_eq_some_spec σ (σ w.1) (lastActorStepBefore_selectTime P inputs σ w)).2.1

theorem no_actor_step_between_select_and_publish
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    ∀ k, selectTime P inputs σ w < k → k < w.1 → σ k ≠ σ w.1 :=
  (lastActorStepBefore_eq_some_spec σ (σ w.1) (lastActorStepBefore_selectTime P inputs σ w)).2.2

theorem selectTime_microStep
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    let pw := (pendingAt P inputs σ w.1).get w.2
    execMicroStep P inputs σ (selectTime P inputs σ w) =
      .writeSelect (σ w.1) pw.addr pw.tag pw.val pw.next := by
  have hpend := option_eq_some_get w.2
  rcases pending_spec P inputs σ w.1 (σ w.1) _ hpend with ⟨s, hs, hms⟩
  have hsel := lastActorStepBefore_selectTime P inputs σ w
  rw [hs] at hsel
  injection hsel with hseq
  subst hseq
  exact hms

theorem selectTime_tag
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    let pw := (pendingAt P inputs σ w.1).get w.2
    pw.tag = toLex
      (maxCounter (execConfig P inputs σ (selectTime P inputs σ w)).memory pw.addr + 1, σ w.1) := by
  have hms := selectTime_microStep P inputs σ w
  exact ((execMicroStep_eq_writeSelect_iff P inputs σ _ _ _ _ _ _).mp hms).2.2.2

/-- Distinct completed writes have distinct selection times. -/
theorem selectTime_injective
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {w₁ w₂ : PublishStep P inputs σ}
    (h : selectTime P inputs σ w₁ = selectTime P inputs σ w₂) :
    w₁ = w₂ := by
  have hact : σ w₁.1 = σ w₂.1 := by
    rw [← selectTime_actor P inputs σ w₁, h, selectTime_actor P inputs σ w₂]
  rcases lt_trichotomy w₁.1 w₂.1 with hlt | heq | hgt
  · have hlt₁ := selectTime_lt_publishStep P inputs σ w₁
    rw [h] at hlt₁
    exact absurd hact (no_actor_step_between_select_and_publish P inputs σ w₂ w₁.1 hlt₁ hlt)
  · exact Subtype.ext heq
  · have hlt₂ := selectTime_lt_publishStep P inputs σ w₂
    rw [← h] at hlt₂
    exact absurd hact.symm
      (no_actor_step_between_select_and_publish P inputs σ w₁ w₂.1 hlt₂ hgt)

theorem state_at_publish_eq_state_after_select
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    (execConfig P inputs σ w.1).state (σ w.1) =
      (execConfig P inputs σ (selectTime P inputs σ w + 1)).state (σ w.1) := by
  apply state_unchanged_of_no_actor_step P inputs σ (σ w.1)
  · exact selectTime_lt_publishStep P inputs σ w
  · intro k hk1 hk2
    exact no_actor_step_between_select_and_publish P inputs σ w k (by omega) hk2

theorem localState_at_publish_eq_select
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    ((execConfig P inputs σ w.1).state (σ w.1)).localState =
      ((execConfig P inputs σ (selectTime P inputs σ w)).state (σ w.1)).localState := by
  rw [state_at_publish_eq_state_after_select P inputs σ w]
  have hms := selectTime_microStep P inputs σ w
  rcases (execMicroStep_eq_writeSelect_iff P inputs σ _ _ _ _ _ _).mp hms with
    ⟨hσ, hpend, hop, _⟩
  rw [← hσ]
  rw [execConfig_succ_of_writeSelect P inputs σ (selectTime P inputs σ w) hpend
    (by rw [hσ]; exact hop)]
  simp only [setAt_self]

theorem memory_at_publish_eq_select
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    (execConfig P inputs σ w.1).memory (σ w.1) =
      (execConfig P inputs σ (selectTime P inputs σ w)).memory (σ w.1) := by
  rw [memory_eq_row, state_at_publish_eq_state_after_select P inputs σ w, ← memory_eq_row]
  have hms := selectTime_microStep P inputs σ w
  rcases (execMicroStep_eq_writeSelect_iff P inputs σ _ _ _ _ _ _).mp hms with
    ⟨_, hpend, _, _⟩
  rw [memory_succ_of_not_publish P inputs σ (selectTime P inputs σ w) hpend]

/-- At a publication step `w`, the actor's original local state still requests the exact
`.write pw.addr pw.val pw.next` operation that was selected at `selectTime`. -/
theorem writePublish_stepOp
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    let pw := (pendingAt P inputs σ w.1).get w.2
    P.stepOp (σ w.1) ((execConfig P inputs σ w.1).state (σ w.1)).localState =
      .write pw.addr pw.val pw.next := by
  rw [localState_at_publish_eq_select P inputs σ w]
  have hms := selectTime_microStep P inputs σ w
  exact ((execMicroStep_eq_writeSelect_iff P inputs σ _ _ _ _ _ _).mp hms).2.2.1

/-- Given any step `t > s` of actor `i`, there is a unique first step `p` of `i` strictly
after `s` (with `s < p ≤ t`). -/
theorem exists_first_actor_step_after {n : ℕ} (σ : Schedule n) (i : Fin n)
    {s t : ℕ} (hlt : s < t) (ht : σ t = i) :
    ∃ p, s < p ∧ p ≤ t ∧ σ p = i ∧ ∀ k, s < k → k < p → σ k ≠ i := by
  have hex : ∃ p, s < p ∧ σ p = i := ⟨t, hlt, ht⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hlt, ht⟩,
    (Nat.find_spec hex).2, ?_⟩
  intro k hsk hkp hki
  have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨hsk, hki⟩
  omega

/-- The first step of actor `i` after a `.writeSelect` microstep at `s` is necessarily its
matching `.writePublish` microstep, whose `selectTime` is `s`. -/
theorem publish_at_first_actor_step_after_select
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {s p : ℕ} {i : Fin n} {addr : Addr} {tag : Tag n} {val : Val} {next : Local}
    (hsel : execMicroStep P inputs σ s = .writeSelect i addr tag val next)
    (hlt : s < p) (hp : σ p = i) (hno : ∀ k, s < k → k < p → σ k ≠ i) :
    pendingAt P inputs σ p = some { addr := addr, tag := tag, val := val, next := next } ∧
    execMicroStep P inputs σ p = .writePublish i addr tag val next ∧
    lastActorStepBefore σ i p = some s := by
  rcases (execMicroStep_eq_writeSelect_iff P inputs σ s i addr tag val next).mp hsel with
    ⟨hσs, hpend_s, hop_s, htag⟩
  have hstate_after :
      ((execConfig P inputs σ (s + 1)).state i).pending =
        some { addr := addr, tag := tag, val := val, next := next } := by
    rw [← hσs]
    rw [execConfig_succ_of_writeSelect P inputs σ s hpend_s (by rw [hσs]; exact hop_s)]
    simp only [setAt_self, hσs, htag]
  have hstate_p :
      (execConfig P inputs σ p).state i = (execConfig P inputs σ (s + 1)).state i :=
    state_unchanged_of_no_actor_step P inputs σ i hlt
      (fun k hk1 hk2 => hno k (by omega) hk2)
  have hpend_p :
      pendingAt P inputs σ p = some { addr := addr, tag := tag, val := val, next := next } := by
    unfold pendingAt
    rw [hp, hstate_p, hstate_after]
  refine ⟨hpend_p, ?_, lastActorStepBefore_eq_some_of_spec σ i hlt hσs hno⟩
  exact (execMicroStep_eq_writePublish_iff P inputs σ p i addr tag val next).mpr ⟨hp, hpend_p⟩

/-- **Publication ordering relative to other original steps**: after actor `i` executes a
selecting snapshot at `s`, if actor `i` executes any original-level step at `t > s`, then
its matching publication occurs strictly after `s` and at or before `t` (either at `t`
itself or strictly before `t`), with no step of actor `i` between `s` and that publication. -/
theorem publish_before_any_other_original_step
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {s t : ℕ} {i : Fin n} {addr : Addr} {tag : Tag n} {val : Val} {next : Local}
    (hsel : execMicroStep P inputs σ s = .writeSelect i addr tag val next)
    (hlt : s < t) (ht : σ t = i) :
    ∃ p, s < p ∧ p ≤ t ∧ σ p = i ∧
      execMicroStep P inputs σ p = .writePublish i addr tag val next ∧
      (∀ k, s < k → k < p → σ k ≠ i) := by
  rcases exists_first_actor_step_after σ i hlt ht with ⟨p, hsp, hpt, hp, hno⟩
  rcases publish_at_first_actor_step_after_select P inputs σ hsel hsp hp hno with
    ⟨_, hpub, _⟩
  exact ⟨p, hsp, hpt, hp, hpub, hno⟩

/-- Schedule liveness predicate: actor `i` is scheduled infinitely often. -/
def AppearsInfinitelyOften {n : ℕ} (σ : Schedule n) (i : Fin n) : Prop :=
  ∀ m : ℕ, ∃ t : ℕ, m ≤ t ∧ σ t = i

/-- Between any two steps `t₁ < t₂` of actor `i`, actor `i` emits at least one
original-level step. -/
theorem exists_originalStep_between_two_actor_steps
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {t₁ t₂ : ℕ} {i : Fin n} (hlt : t₁ < t₂) (h₁ : σ t₁ = i) (h₂ : σ t₂ = i) :
    ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ σ t = i ∧
      (execMicroStep P inputs σ t).isOriginalStep = true := by
  cases hms : execMicroStep P inputs σ t₁ with
  | read _ _ _ _ =>
      exact ⟨t₁, Nat.le_refl _, Nat.le_of_lt hlt, h₁, by simp [hms, MicroStep.isOriginalStep]⟩
  | writePublish _ _ _ _ _ =>
      exact ⟨t₁, Nat.le_refl _, Nat.le_of_lt hlt, h₁, by simp [hms, MicroStep.isOriginalStep]⟩
  | decide _ _ _ =>
      exact ⟨t₁, Nat.le_refl _, Nat.le_of_lt hlt, h₁, by simp [hms, MicroStep.isOriginalStep]⟩
  | noop _ _ =>
      exact ⟨t₁, Nat.le_refl _, Nat.le_of_lt hlt, h₁, by simp [hms, MicroStep.isOriginalStep]⟩
  | writeSelect j addr tag val next =>
      have hj : j = i := by
        have hact := execMicroStep_actor P inputs σ t₁
        rw [hms, h₁] at hact
        exact hact
      subst hj
      rcases publish_before_any_other_original_step P inputs σ hms hlt h₂ with
        ⟨p, hsp, hpt, hp, hpub, _⟩
      exact ⟨p, Nat.le_of_lt hsp, hpt, hp, by simp [hpub, MicroStep.isOriginalStep]⟩

/-- **Cofinal liveness**: every actor scheduled infinitely often emits infinitely many
original-level steps. -/
theorem originalStep_infinitely_often
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) {i : Fin n}
    (hinf : AppearsInfinitelyOften σ i) :
    ∀ m : ℕ, ∃ t : ℕ, m ≤ t ∧ σ t = i ∧
      (execMicroStep P inputs σ t).isOriginalStep = true := by
  intro m
  rcases hinf m with ⟨t₁, hm1, h₁⟩
  rcases hinf (t₁ + 1) with ⟨t₂, h12, h₂⟩
  rcases exists_originalStep_between_two_actor_steps P inputs σ (by omega) h₁ h₂ with
    ⟨t, ht1, _, hti, horig⟩
  exact ⟨t, Nat.le_trans hm1 ht1, hti, horig⟩

/-- Every selecting write microstep of a live actor eventually completes as a `PublishStep`. -/
theorem writeSelect_completes_of_infinitelyOften
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {s : ℕ} {i : Fin n} {addr : Addr} {tag : Tag n} {val : Val} {next : Local}
    (hinf : AppearsInfinitelyOften σ i)
    (hsel : execMicroStep P inputs σ s = .writeSelect i addr tag val next) :
    ∃ w : PublishStep P inputs σ,
      s < w.1 ∧ σ w.1 = i ∧
      selectTime P inputs σ w = s ∧
      execMicroStep P inputs σ w.1 = .writePublish i addr tag val next := by
  rcases hinf (s + 1) with ⟨t, hst, ht⟩
  rcases exists_first_actor_step_after σ i (s := s) (t := t) (Nat.lt_of_succ_le hst) ht with ⟨p, hsp, _, hp, hno⟩
  rcases publish_at_first_actor_step_after_select P inputs σ hsel hsp hp hno with
    ⟨hpend, hpub, hlast⟩
  have his : (pendingAt P inputs σ p).isSome = true := by simp [hpend]
  refine ⟨⟨p, his⟩, hsp, hp, ?_, hpub⟩
  have hselEq := lastActorStepBefore_selectTime P inputs σ ⟨p, his⟩
  dsimp only at hselEq
  rw [hp, hlast] at hselEq
  injection hselEq with hs
  exact hs.symm

/-! ## Section 6: Monotonicity of Timestamps and `WriteHistory` Instantiation -/

/-- **Strict slot increase at publication**: if owner `σ p` already holds an entry at
`pw.addr` immediately before publishing `pw`, then the published counter is strictly larger
than the overwritten counter. -/
theorem slot_publish_counter_lt
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (p : ℕ)
    {pw : PendingWrite n Addr Val Local}
    (hpend : pendingAt P inputs σ p = some pw)
    {tag₀ : Tag n} {val₀ : Val}
    (hmem : (execConfig P inputs σ p).memory (σ p) pw.addr = some (tag₀, val₀)) :
    (ofLex tag₀).1 < (ofLex pw.tag).1 := by
  have his : (pendingAt P inputs σ p).isSome = true := by simp [hpend]
  let w : PublishStep P inputs σ := ⟨p, his⟩
  have hpw : (pendingAt P inputs σ w.1).get w.2 = pw := option_get_eq_of_eq_some hpend his
  have hmem_sel :
      (execConfig P inputs σ (selectTime P inputs σ w)).memory (σ p) pw.addr =
        some (tag₀, val₀) := by
    rw [← memory_at_publish_eq_select P inputs σ w]
    exact hmem
  have hle :
      (ofLex tag₀).1 ≤
        maxCounter (execConfig P inputs σ (selectTime P inputs σ w)).memory pw.addr :=
    le_maxCounter _ _ (σ p) hmem_sel
  have htag := selectTime_tag P inputs σ w
  dsimp only at htag
  rw [hpw] at htag
  rw [htag, ofLex_toLex_fst]
  omega

theorem slot_publish_tag_lt
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (p : ℕ)
    {pw : PendingWrite n Addr Val Local}
    (hpend : pendingAt P inputs σ p = some pw)
    {tag₀ : Tag n} {val₀ : Val}
    (hmem : (execConfig P inputs σ p).memory (σ p) pw.addr = some (tag₀, val₀)) :
    tag₀ < pw.tag :=
  tag_lt_of_counter_lt (slot_publish_counter_lt P inputs σ p hpend hmem)

/-- One-step monotonicity of every owner's address slot (counters and tags never decrease
and occupied slots never revert to `none`). -/
theorem slot_step_mono
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (j : Fin n) (a : Addr) {tag₁ : Tag n} {val₁ : Val}
    (hmem : (execConfig P inputs σ t).memory j a = some (tag₁, val₁)) :
    ∃ tag₂ val₂, (execConfig P inputs σ (t + 1)).memory j a = some (tag₂, val₂) ∧
      (ofLex tag₁).1 ≤ (ofLex tag₂).1 ∧ tag₁ ≤ tag₂ := by
  cases hpend : pendingAt P inputs σ t with
  | none =>
      rw [memory_succ_of_not_publish P inputs σ t hpend]
      exact ⟨tag₁, val₁, hmem, Nat.le_refl _, le_rfl⟩
  | some pw =>
      by_cases hj : j = σ t
      · subst hj
        by_cases ha : a = pw.addr
        · subst ha
          have hmem' :
              (execConfig P inputs σ (t + 1)).memory (σ t) pw.addr =
                some (pw.tag, pw.val) := by
            rw [memory_succ_of_publish P inputs σ t hpend, setAt_self, updateRow_self]
          have hlt := slot_publish_counter_lt P inputs σ t hpend hmem
          exact ⟨pw.tag, pw.val, hmem', Nat.le_of_lt hlt, le_of_lt (tag_lt_of_counter_lt hlt)⟩
        · rw [memory_succ_ne_addr_of_publish P inputs σ t hpend ha]
          exact ⟨tag₁, val₁, hmem, Nat.le_refl _, le_rfl⟩
      · rw [execConfig_succ_memory_ne P inputs σ t hj]
        exact ⟨tag₁, val₁, hmem, Nat.le_refl _, le_rfl⟩

/-- Multi-step monotonicity of every owner's address slot across any `t₁ ≤ t₂`. -/
theorem slot_mono_of_le
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (j : Fin n) (a : Addr) {tag₁ : Tag n} {val₁ : Val}
    (hmem : (execConfig P inputs σ t₁).memory j a = some (tag₁, val₁)) :
    ∃ tag₂ val₂, (execConfig P inputs σ t₂).memory j a = some (tag₂, val₂) ∧
      (ofLex tag₁).1 ≤ (ofLex tag₂).1 ∧ tag₁ ≤ tag₂ := by
  induction t₂ with
  | zero =>
      have h0 : t₁ = 0 := by omega
      subst h0
      exact ⟨tag₁, val₁, hmem, Nat.le_refl _, le_rfl⟩
  | succ t₂ ih =>
      by_cases heq : t₁ = t₂ + 1
      · subst heq
        exact ⟨tag₁, val₁, hmem, Nat.le_refl _, le_rfl⟩
      · rcases ih (by omega) with ⟨tag', val', hmem', hcnt', htag'⟩
        rcases slot_step_mono P inputs σ t₂ j a hmem' with ⟨tag₂, val₂, hmem₂, hcnt₂, htag₂⟩
        exact ⟨tag₂, val₂, hmem₂, Nat.le_trans hcnt' hcnt₂, le_trans htag' htag₂⟩

/-- Extract the `CompletedWrite` record associated with a `PublishStep`.
Convention: `start` is the selecting scan step `s` (scanning `execConfig ... s`), and
`publish := w.1 + 1` is the first configuration time at which the publication is visible
in shared memory (`execConfig ... (w.1 + 1)`). -/
def completedWrite {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) :
    CompletedWrite Addr (Tag n) Val :=
  let pw := (pendingAt P inputs σ w.1).get w.2
  { addr := pw.addr
    start := selectTime P inputs σ w
    publish := w.1 + 1
    tag := pw.tag
    val := pw.val }

@[simp] theorem completedWrite_addr
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (w : PublishStep P inputs σ) :
    (completedWrite P inputs σ w).addr = ((pendingAt P inputs σ w.1).get w.2).addr := rfl

@[simp] theorem completedWrite_start
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (w : PublishStep P inputs σ) :
    (completedWrite P inputs σ w).start = selectTime P inputs σ w := rfl

@[simp] theorem completedWrite_publish
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (w : PublishStep P inputs σ) :
    (completedWrite P inputs σ w).publish = w.1 + 1 := rfl

@[simp] theorem completedWrite_tag
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (w : PublishStep P inputs σ) :
    (completedWrite P inputs σ w).tag = ((pendingAt P inputs σ w.1).get w.2).tag := rfl

@[simp] theorem completedWrite_val
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (w : PublishStep P inputs σ) :
    (completedWrite P inputs σ w).val = ((pendingAt P inputs σ w.1).get w.2).val := rfl

theorem completedWrite_owner
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (w : PublishStep P inputs σ) :
    (ofLex (completedWrite P inputs σ w).tag).2 = σ w.1 :=
  (pending_owner_and_pos P inputs σ w.1 (σ w.1) (option_eq_some_get w.2)).1

theorem completedWrite_published_in_memory
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (w : PublishStep P inputs σ) :
    (execConfig P inputs σ (completedWrite P inputs σ w).publish).memory
      (σ w.1) (completedWrite P inputs σ w).addr =
      some ((completedWrite P inputs σ w).tag, (completedWrite P inputs σ w).val) := by
  have hpend := option_eq_some_get w.2
  simp only [completedWrite_publish, completedWrite_addr, completedWrite_tag, completedWrite_val]
  rw [memory_succ_of_publish P inputs σ w.1 hpend, setAt_self, updateRow_self]

/-- **Strict monotonicity for repeated same-owner writes to the same address**. -/
theorem same_owner_publish_counter_strictMono
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {w₁ w₂ : PublishStep P inputs σ}
    (haddr : (completedWrite P inputs σ w₁).addr = (completedWrite P inputs σ w₂).addr)
    (hown : σ w₁.1 = σ w₂.1)
    (hlt : w₁.1 < w₂.1) :
    (ofLex (completedWrite P inputs σ w₁).tag).1 <
      (ofLex (completedWrite P inputs σ w₂).tag).1 := by
  have hmem₁ := completedWrite_published_in_memory P inputs σ w₁
  rcases slot_mono_of_le P inputs σ (by simp only [completedWrite_publish]; omega :
      (completedWrite P inputs σ w₁).publish ≤ w₂.1) (σ w₁.1) _ hmem₁ with
    ⟨tag', val', hmem', hcnt', _⟩
  rw [hown, haddr] at hmem'
  have hpend₂ := option_eq_some_get w₂.2
  have hlt' := slot_publish_counter_lt P inputs σ w₂.1 hpend₂ hmem'
  have ltNew : (ofLex tag').1 < (ofLex (completedWrite P inputs σ w₂).tag).1 := by
    simpa only [completedWrite_tag] using hlt'
  exact lt_of_le_of_lt hcnt' ltNew

theorem same_owner_publish_tag_strictMono
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {w₁ w₂ : PublishStep P inputs σ}
    (haddr : (completedWrite P inputs σ w₁).addr = (completedWrite P inputs σ w₂).addr)
    (hown : σ w₁.1 = σ w₂.1)
    (hlt : w₁.1 < w₂.1) :
    (completedWrite P inputs σ w₁).tag < (completedWrite P inputs σ w₂).tag :=
  tag_lt_of_counter_lt (same_owner_publish_counter_strictMono P inputs σ haddr hown hlt)

/-- **WriteHistory precedence hypothesis derived from slot ownership and monotonicity**:
any same-address write physically published by the selection of a new write carries a
strictly smaller tag. -/
theorem tag_lt_of_publish_le_start_concrete
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {w₁ w₂ : PublishStep P inputs σ}
    (haddr : (completedWrite P inputs σ w₁).addr = (completedWrite P inputs σ w₂).addr)
    (hle : (completedWrite P inputs σ w₁).publish ≤ (completedWrite P inputs σ w₂).start) :
    (completedWrite P inputs σ w₁).tag < (completedWrite P inputs σ w₂).tag := by
  have hmem₁ := completedWrite_published_in_memory P inputs σ w₁
  rcases slot_mono_of_le P inputs σ hle (σ w₁.1) _ hmem₁ with
    ⟨tag', val', hmem', hcnt', _⟩
  rw [haddr] at hmem'
  have hle_max :
      (ofLex tag').1 ≤
        maxCounter (execConfig P inputs σ (selectTime P inputs σ w₂)).memory
          (completedWrite P inputs σ w₂).addr :=
    le_maxCounter _ _ (σ w₁.1) hmem'
  have tag₂Eq : (completedWrite P inputs σ w₂).tag =
      toLex (maxCounter (execConfig P inputs σ (selectTime P inputs σ w₂)).memory
        (completedWrite P inputs σ w₂).addr + 1, σ w₂.1) := by
    simpa only [completedWrite_tag, completedWrite_addr] using selectTime_tag P inputs σ w₂
  apply tag_lt_of_counter_lt
  rw [tag₂Eq, ofLex_toLex_fst]
  exact Nat.lt_succ_of_le (hcnt'.trans hle_max)

/-- **Injectivity of tags on same-address completed writes**: distinct owners are separated
by the owner-ID tiebreak and repeated writes by the same owner have strictly larger counters. -/
theorem same_addr_tag_injective_concrete
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) :
    ∀ {w₁ w₂ : PublishStep P inputs σ},
      (completedWrite P inputs σ w₁).addr = (completedWrite P inputs σ w₂).addr →
      (completedWrite P inputs σ w₁).tag = (completedWrite P inputs σ w₂).tag →
      w₁ = w₂ := by
  apply RegisterTimestampLinearization.same_addr_tag_injective_of_owner_strictMono
    (completedWrite P inputs σ)
  · intro w₁ w₂ _ _ hpub
    simp only [completedWrite_publish] at hpub
    exact Subtype.ext (by omega)
  · intro w₁ w₂ haddr hown hlt
    rw [completedWrite_owner, completedWrite_owner] at hown
    simp only [completedWrite_publish] at hlt
    exact same_owner_publish_counter_strictMono P inputs σ haddr hown (by omega)

/-- Concrete `RegisterTimestampLinearization.WriteHistory` instantiated by the actual
completed writes of the compiled snapshot run `(P, inputs, σ)`. -/
def writeHistory {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) :
    WriteHistory (PublishStep P inputs σ) Addr (Tag n) Val where
  write := completedWrite P inputs σ
  start_lt_publish := fun w => by
    simp only [completedWrite_start, completedWrite_publish]
    exact Nat.lt_succ_of_lt (selectTime_lt_publishStep P inputs σ w)
  tag_lt_of_publish_le_start := fun haddr hle =>
    tag_lt_of_publish_le_start_concrete P inputs σ haddr hle
  same_addr_tag_injective := fun haddr htag =>
    same_addr_tag_injective_concrete P inputs σ haddr htag

@[simp] theorem writeHistory_write
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) :
    (writeHistory P inputs σ).write = completedWrite P inputs σ := rfl

/-! ## Section 7: Soundness & Completeness of Observed Max and Effective-Time Bridge -/

/-- **Soundness of shared memory slots**: every entry present in owner `j`'s slot at address `a`
at time `t` comes from an actual completed write by `j` published by time `t`. -/
theorem memory_some_imp_exists_publishedBy
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ)
    (j : Fin n) (a : Addr) {tag : Tag n} {val : Val}
    (hmem : (execConfig P inputs σ t).memory j a = some (tag, val)) :
    ∃ w : PublishStep P inputs σ,
      σ w.1 = j ∧
      (writeHistory P inputs σ).PublishedBy a t w ∧
      ((writeHistory P inputs σ).write w).tag = tag ∧
      ((writeHistory P inputs σ).write w).val = val := by
  induction t with
  | zero =>
      simp [execConfig_zero, SnapshotConfig.init, compileProgram, emptyRow] at hmem
  | succ t ih =>
      cases hpend : pendingAt P inputs σ t with
      | none =>
          rw [memory_succ_of_not_publish P inputs σ t hpend] at hmem
          rcases ih hmem with ⟨w, hown, ⟨haddr, hpub⟩, htag, hval⟩
          exact ⟨w, hown, ⟨haddr, Nat.le_succ_of_le hpub⟩, htag, hval⟩
      | some pw =>
          rw [memory_succ_of_publish P inputs σ t hpend] at hmem
          by_cases hj : j = σ t
          · subst hj
            rw [setAt_self] at hmem
            by_cases ha : a = pw.addr
            · subst ha
              rw [updateRow_self] at hmem
              injection hmem with heq
              injection heq with htag hval
              have his : (pendingAt P inputs σ t).isSome = true := by simp [hpend]
              refine ⟨⟨t, his⟩, rfl, ⟨?_, Nat.le_refl _⟩, ?_, ?_⟩
              · simp only [writeHistory_write, completedWrite_addr]
                rw [option_get_eq_of_eq_some hpend his]
              · simp only [writeHistory_write, completedWrite_tag]
                rw [option_get_eq_of_eq_some hpend his]
                exact htag
              · simp only [writeHistory_write, completedWrite_val]
                rw [option_get_eq_of_eq_some hpend his]
                exact hval
            · rw [updateRow_ne _ ha] at hmem
              rcases ih hmem with ⟨w, hown, ⟨haddr, hpub⟩, htag, hval⟩
              exact ⟨w, hown, ⟨haddr, Nat.le_succ_of_le hpub⟩, htag, hval⟩
          · rw [setAt_ne _ hj] at hmem
            rcases ih hmem with ⟨w, hown, ⟨haddr, hpub⟩, htag, hval⟩
            exact ⟨w, hown, ⟨haddr, Nat.le_succ_of_le hpub⟩, htag, hval⟩

/-- **Completeness of shared memory slots**: every completed write `w` to address `a`
published by time `t` is dominated in owner `σ w.1`'s slot at time `t` by a tag `≥ w.tag`. -/
theorem publishedBy_imp_memory_some_le
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    {w : PublishStep P inputs σ}
    (hpub : (writeHistory P inputs σ).PublishedBy a t w) :
    ∃ tag val,
      (execConfig P inputs σ t).memory (σ w.1) a = some (tag, val) ∧
      (ofLex ((writeHistory P inputs σ).write w).tag).1 ≤ (ofLex tag).1 ∧
      ((writeHistory P inputs σ).write w).tag ≤ tag := by
  rcases hpub with ⟨haddr, hle⟩
  have hmem := completedWrite_published_in_memory P inputs σ w
  change (completedWrite P inputs σ w).addr = a at haddr
  rw [haddr] at hmem
  exact slot_mono_of_le P inputs σ hle (σ w.1) a hmem

/-- **Completeness of `maxCounter`**: every write to `a` published by time `t` has counter
at most `maxCounter (execConfig P inputs σ t).memory a`. -/
theorem maxCounter_ge_of_publishedBy
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    {w : PublishStep P inputs σ}
    (hpub : (writeHistory P inputs σ).PublishedBy a t w) :
    (ofLex ((writeHistory P inputs σ).write w).tag).1 ≤
      maxCounter (execConfig P inputs σ t).memory a := by
  rcases publishedBy_imp_memory_some_le P inputs σ t a hpub with ⟨tag, val, hmem, hcnt, _⟩
  exact Nat.le_trans hcnt (le_maxCounter _ a (σ w.1) hmem)

/-- **Soundness of `maxCounter`**: `maxCounter` at time `t` is either `0` or attained by an
actual completed write to `a` published by time `t`. -/
theorem maxCounter_eq_zero_or_exists_publishedBy
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr) :
    maxCounter (execConfig P inputs σ t).memory a = 0 ∨
      ∃ w : PublishStep P inputs σ,
        (writeHistory P inputs σ).PublishedBy a t w ∧
        (ofLex ((writeHistory P inputs σ).write w).tag).1 =
          maxCounter (execConfig P inputs σ t).memory a := by
  rcases maxCounter_eq_zero_or_exists (execConfig P inputs σ t).memory a with
    h0 | ⟨j, tag, val, hmem, hcnt⟩
  · exact Or.inl h0
  · rcases memory_some_imp_exists_publishedBy P inputs σ t j a hmem with
      ⟨w, _, hpub, htag, _⟩
    exact Or.inr ⟨w, hpub, by rw [htag, hcnt]⟩

/-- `maxEntry` is `none` at `(t, a)` iff no write to `a` has been published by time `t`. -/
theorem maxEntry_eq_none_iff_no_published
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr) :
    maxEntry (execConfig P inputs σ t).memory a = none ↔
      ∀ w : PublishStep P inputs σ, ¬ (writeHistory P inputs σ).PublishedBy a t w := by
  rw [maxEntry_eq_none_iff]
  constructor
  · intro hall w hpub
    rcases publishedBy_imp_memory_some_le P inputs σ t a hpub with ⟨tag, val, hmem, _, _⟩
    rw [hall (σ w.1)] at hmem
    cases hmem
  · intro hnone j
    cases hmem : (execConfig P inputs σ t).memory j a with
    | none => rfl
    | some tv =>
        rcases tv with ⟨tag, val⟩
        rcases memory_some_imp_exists_publishedBy P inputs σ t j a hmem with ⟨w, _, hpub, _, _⟩
        exact absurd hpub (hnone w)

/-- **Soundness of `maxEntry`**: whenever `maxEntry` returns `some (tag, val)` at `(t, a)`,
`(tag, val)` belongs to an actual completed write `w` satisfying `IsMaxPublishedTag a t w`. -/
theorem maxEntry_some_imp_exists_isMaxPublishedTag
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    {tag : Tag n} {val : Val}
    (hmax : maxEntry (execConfig P inputs σ t).memory a = some (tag, val)) :
    ∃ w : PublishStep P inputs σ,
      (writeHistory P inputs σ).IsMaxPublishedTag a t w ∧
      ((writeHistory P inputs σ).write w).tag = tag ∧
      ((writeHistory P inputs σ).write w).val = val := by
  rcases maxEntry_some_exists (execConfig P inputs σ t).memory a hmax with ⟨j, hmem⟩
  rcases memory_some_imp_exists_publishedBy P inputs σ t j a hmem with
    ⟨w, _, hpub, htag, hval⟩
  refine ⟨w, ⟨hpub, ?_⟩, htag, hval⟩
  intro v hv_pub
  rcases publishedBy_imp_memory_some_le P inputs σ t a hv_pub with ⟨tag', val', hmem', _, hle'⟩
  have hle_max := maxEntry_some_le (execConfig P inputs σ t).memory a hmax (σ v.1) hmem'
  rw [htag]
  exact le_trans hle' hle_max

theorem isMaxPublishedTag_unique_concrete
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    {w₁ w₂ : PublishStep P inputs σ}
    (h₁ : (writeHistory P inputs σ).IsMaxPublishedTag a t w₁)
    (h₂ : (writeHistory P inputs σ).IsMaxPublishedTag a t w₂) :
    w₁ = w₂ := by
  have hle₁ := h₂.2 w₁ h₁.1
  have hle₂ := h₁.2 w₂ h₂.1
  exact (writeHistory P inputs σ).same_addr_tag_injective
    (h₁.1.1.trans h₂.1.1.symm) (le_antisymm hle₁ hle₂)

/-- **Completeness of `maxEntry`**: if `w` is the maximum published write to `a` by time `t`,
then scanning memory at time `t` observes `some (w.tag, w.val)`. -/
theorem isMaxPublishedTag_imp_maxEntry_some
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    {w : PublishStep P inputs σ}
    (hw : (writeHistory P inputs σ).IsMaxPublishedTag a t w) :
    maxEntry (execConfig P inputs σ t).memory a =
      some (((writeHistory P inputs σ).write w).tag,
            ((writeHistory P inputs σ).write w).val) := by
  rcases publishedBy_imp_memory_some_le P inputs σ t a hw.1 with ⟨tag', val', hmem', _, _⟩
  rcases maxEntry_eq_some_of_mem_some (execConfig P inputs σ t).memory a (σ w.1) hmem' with
    ⟨tag, val, hmax, _⟩
  rcases maxEntry_some_imp_exists_isMaxPublishedTag P inputs σ t a hmax with
    ⟨w', hw', htag', hval'⟩
  have hweq : w' = w := isMaxPublishedTag_unique_concrete P inputs σ t a hw' hw
  subst hweq
  rw [hmax, htag', hval']

theorem exists_isMaxPublishedTag_of_publishedBy
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    {v : PublishStep P inputs σ}
    (hv : (writeHistory P inputs σ).PublishedBy a t v) :
    ∃ w : PublishStep P inputs σ, (writeHistory P inputs σ).IsMaxPublishedTag a t w := by
  rcases publishedBy_imp_memory_some_le P inputs σ t a hv with ⟨tag', val', hmem', _, _⟩
  rcases maxEntry_eq_some_of_mem_some (execConfig P inputs σ t).memory a (σ v.1) hmem' with
    ⟨tag, val, hmax, _⟩
  rcases maxEntry_some_imp_exists_isMaxPublishedTag P inputs σ t a hmax with ⟨w, hw, _, _⟩
  exact ⟨w, hw⟩

theorem readSnapshotVal_eq_initHeap_of_no_published
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    (hnone : ∀ w : PublishStep P inputs σ, ¬ (writeHistory P inputs σ).PublishedBy a t w) :
    readSnapshotVal P.initHeap (execConfig P inputs σ t).memory a = P.initHeap a :=
  readSnapshotVal_eq_initHeap_of_none P.initHeap _ a
    ((maxEntry_eq_none_iff_no_published P inputs σ t a).mpr hnone)

theorem readSnapshotVal_eq_of_isMaxPublishedTag
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr)
    {w : PublishStep P inputs σ}
    (hw : (writeHistory P inputs σ).IsMaxPublishedTag a t w) :
    readSnapshotVal P.initHeap (execConfig P inputs σ t).memory a =
      ((writeHistory P inputs σ).write w).val :=
  readSnapshotVal_eq_of_some P.initHeap _ a
    (isMaxPublishedTag_imp_maxEntry_some P inputs σ t a hw)

/-- **Effective-time read characterization**: at any scan time `t` and address `a`, either
no write to `a` has `effective ≤ t` and the read returns `P.initHeap a`, or there is a unique
write `w` with `effective w ≤ t` that is maximal in `(effective, tag)` order among all writes
to `a` with `effective ≤ t`, and the read returns `w.val`. -/
theorem readSnapshotVal_effective_characterization
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) (a : Addr) :
    ((∀ w : PublishStep P inputs σ,
        ((writeHistory P inputs σ).write w).addr = a →
          ¬ (writeHistory P inputs σ).effective w ≤ t) ∧
      readSnapshotVal P.initHeap (execConfig P inputs σ t).memory a = P.initHeap a) ∨
    ∃ w : PublishStep P inputs σ,
      (writeHistory P inputs σ).IsMaxPublishedTag a t w ∧
      readSnapshotVal P.initHeap (execConfig P inputs σ t).memory a =
        ((writeHistory P inputs σ).write w).val ∧
      (writeHistory P inputs σ).effective w ≤ t ∧
      ∀ u : PublishStep P inputs σ,
        ((writeHistory P inputs σ).write u).addr = a →
        (writeHistory P inputs σ).effective u ≤ t →
        ((writeHistory P inputs σ).write u).tag ≤ ((writeHistory P inputs σ).write w).tag ∧
          (writeHistory P inputs σ).effective u ≤ (writeHistory P inputs σ).effective w ∧
          (writeHistory P inputs σ).SameAddrLinLe u w := by
  cases hmax : maxEntry (execConfig P inputs σ t).memory a with
  | none =>
      left
      have hnone : ∀ v : PublishStep P inputs σ,
          ¬ (writeHistory P inputs σ).PublishedBy a t v :=
        (maxEntry_eq_none_iff_no_published P inputs σ t a).mp hmax
      refine ⟨?_, readSnapshotVal_eq_initHeap_of_none P.initHeap _ a hmax⟩
      intro w hw_addr hw_eff
      rw [(writeHistory P inputs σ).effective_le_iff_exists_publishedBy] at hw_eff
      rcases hw_eff with ⟨v, hv_pub, _⟩
      rw [hw_addr] at hv_pub
      exact hnone v hv_pub
  | some tv =>
      rcases tv with ⟨tag, val⟩
      right
      rcases maxEntry_some_imp_exists_isMaxPublishedTag P inputs σ t a hmax with
        ⟨w, hw_max, _, hw_val⟩
      have hlast := (writeHistory P inputs σ).isMaxPublishedTag_last_write hw_max
      refine ⟨w, hw_max, ?_, hlast.1, hlast.2⟩
      rw [readSnapshotVal_eq_of_some P.initHeap _ a hmax, hw_val]

/-- Analysis-level effective-time key for original-level steps: a completed write `w` is placed
at `(effective(w), 0)` while non-write original steps (`.read`, `.decide`, `.noop`) at time
`t` are placed at `(t, 1)`. -/
noncomputable def stepLinKey
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) (t : ℕ) : ℕ ×ₗ ℕ :=
  if hpub : (pendingAt P inputs σ t).isSome = true then
    toLex ((writeHistory P inputs σ).effective ⟨t, hpub⟩, 0)
  else
    toLex (t, 1)

/-- **Same-actor order preservation**: for any two original-level steps `t₁ < t₂` of the same
actor, `stepLinKey t₁ < stepLinKey t₂`. -/
theorem stepLinKey_strictMono_same_actor
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (hact : σ t₁ = σ t₂)
    (horig₁ : (execMicroStep P inputs σ t₁).isOriginalStep = true) :
    stepLinKey P inputs σ t₁ < stepLinKey P inputs σ t₂ := by
  by_cases hpub₁ : (pendingAt P inputs σ t₁).isSome = true
  · by_cases hpub₂ : (pendingAt P inputs σ t₂).isSome = true
    · simp only [stepLinKey, dite_eq_left hpub₁, dite_eq_left hpub₂]
      let w₁ : PublishStep P inputs σ := ⟨t₁, hpub₁⟩
      let w₂ : PublishStep P inputs σ := ⟨t₂, hpub₂⟩
      have ht₁_lt_s₂ : t₁ < selectTime P inputs σ w₂ := by
        rcases lt_trichotomy t₁ (selectTime P inputs σ w₂) with h | heq | hgt
        · exact h
        · have hms := selectTime_microStep P inputs σ w₂
          have hpend_s := ((execMicroStep_eq_writeSelect_iff P inputs σ _ _ _ _ _ _).mp hms).2.1
          rw [← heq] at hpend_s
          rw [hpend_s] at hpub₁
          simp at hpub₁
        · exact absurd hact
            (no_actor_step_between_select_and_publish P inputs σ w₂ t₁ hgt hlt)
      have heff₁ : (writeHistory P inputs σ).effective w₁ ≤ t₁ + 1 :=
        (writeHistory P inputs σ).effective_le_publish w₁
      have heff₂ : selectTime P inputs σ w₂ < (writeHistory P inputs σ).effective w₂ :=
        (writeHistory P inputs σ).start_lt_effective w₂
      have ltKey : (writeHistory P inputs σ).effective w₁ <
          (writeHistory P inputs σ).effective w₂ := by omega
      exact toLex_lt_iff.mpr (Or.inl ltKey)
    · simp only [stepLinKey, dite_eq_left hpub₁, dite_eq_right hpub₂]
      let w₁ : PublishStep P inputs σ := ⟨t₁, hpub₁⟩
      have heff₁ : (writeHistory P inputs σ).effective w₁ ≤ t₁ + 1 :=
        (writeHistory P inputs σ).effective_le_publish w₁
      by_cases hlt' : (writeHistory P inputs σ).effective w₁ < t₂
      · exact toLex_lt_iff.mpr (Or.inl hlt')
      · have leKey : (writeHistory P inputs σ).effective w₁ ≤ t₂ := heff₁.trans (by omega)
        exact toLex_lt_iff.mpr (Or.inr ⟨le_antisymm leKey (Nat.le_of_not_gt hlt'), by decide⟩)
  · by_cases hpub₂ : (pendingAt P inputs σ t₂).isSome = true
    · simp only [stepLinKey, dite_eq_right hpub₁, dite_eq_left hpub₂]
      let w₂ : PublishStep P inputs σ := ⟨t₂, hpub₂⟩
      have ht₁_lt_s₂ : t₁ < selectTime P inputs σ w₂ := by
        rcases lt_trichotomy t₁ (selectTime P inputs σ w₂) with h | heq | hgt
        · exact h
        · have hms := selectTime_microStep P inputs σ w₂
          rw [← heq] at hms
          rw [hms] at horig₁
          simp [MicroStep.isOriginalStep] at horig₁
        · exact absurd hact
            (no_actor_step_between_select_and_publish P inputs σ w₂ t₁ hgt hlt)
      have heff₂ : selectTime P inputs σ w₂ < (writeHistory P inputs σ).effective w₂ :=
        (writeHistory P inputs σ).start_lt_effective w₂
      exact toLex_lt_iff.mpr (Or.inl (Nat.lt_trans ht₁_lt_s₂ heff₂))
    · simp only [stepLinKey, dite_eq_right hpub₁, dite_eq_right hpub₂]
      exact toLex_lt_iff.mpr (Or.inl hlt)

/-- A completed write `w` precedes a non-write step `r` in `stepLinKey` order iff
`effective(w) ≤ r`. -/
theorem stepLinKey_publish_lt_nonPublish_iff
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n)
    (w : PublishStep P inputs σ) {r : ℕ} (hr : pendingAt P inputs σ r = none) :
    stepLinKey P inputs σ w.1 < stepLinKey P inputs σ r ↔
      (writeHistory P inputs σ).effective w ≤ r := by
  have hr_neg : ¬ (pendingAt P inputs σ r).isSome = true := by simp [hr]
  simp only [stepLinKey, dite_eq_left w.2, dite_eq_right hr_neg, toLex_lt_iff]
  change ((writeHistory P inputs σ).effective w < r ∨
    ((writeHistory P inputs σ).effective w = r ∧ 0 < 1)) ↔
    (writeHistory P inputs σ).effective w ≤ r
  omega

/-- **Downward-cone bound** (used with `selectTime_injective` to show every effective-time
prefix is finite): any step with first key component `≤ T` is either a non-publish step
`t ≤ T`, or a publish step whose injective `selectTime` is strictly below `T`. -/
theorem stepLinKey_cone_bound
    {n : ℕ} {Addr : Type u} {Val : Type v} {Local : Type w} {V : Type}
    [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local V)
    (inputs : Fin n → V) (σ : Schedule n) {t T : ℕ}
    (hle : (ofLex (stepLinKey P inputs σ t)).1 ≤ T) :
    (pendingAt P inputs σ t = none ∧ t ≤ T) ∨
      ∃ hpub : (pendingAt P inputs σ t).isSome = true,
        selectTime P inputs σ ⟨t, hpub⟩ < T := by
  by_cases hpub : (pendingAt P inputs σ t).isSome = true
  · right
    refine ⟨hpub, ?_⟩
    simp only [stepLinKey, dite_eq_left hpub] at hle
    have hlt := (writeHistory P inputs σ).start_lt_effective ⟨t, hpub⟩
    simp only [writeHistory_write, completedWrite_start] at hlt
    change (writeHistory P inputs σ).effective ⟨t, hpub⟩ ≤ T at hle
    omega
  · left
    simp only [stepLinKey, dite_eq_right hpub] at hle
    have hnone : pendingAt P inputs σ t = none := by
      cases hp : pendingAt P inputs σ t with
      | none => rfl
      | some _ =>
          exfalso
          exact hpub (by simp [hp])
    exact ⟨hnone, hle⟩

end DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot

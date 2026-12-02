import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Register Timestamp Linearization

Pure timestamp-linearization lemma supporting the read/write-to-single-writer-snapshot
refinement for Lynch Theorem 12.13 (multi-writer/multi-reader atomic registers from
single-writer atomic snapshots using unbounded lexicographic `(counter, writerId)` tags).

## Source and scope

The construction uses unbounded timestamp tags in the register implementation
family of Vitányi and Awerbuch, *Atomic Shared Register Access by Asynchronous
Hardware* (MIT/LCS/TM-314, 1986). The formal results here concern the effective
times of completed writes and their read order in timestamp histories.

## Main Definitions and Results

* `CompletedWrite`: a completed write carrying address, selection time `start`,
  publication time `publish`, linearly ordered `tag`, and an arbitrary uncompared
  payload `val`.
* `WriteHistory`: an arbitrary (possibly infinite) history of completed writes over
  arbitrary index, address, and value types, with no global order on addresses.
* `WriteHistory.effective`: for a completed write `w`, the earliest publication time
  of a same-address write `v` with `tag(w) ≤ tag(v)`.
* `WriteHistory.start_lt_effective` and `WriteHistory.effective_le_publish`:
  `start(w) < effective(w) ≤ publish(w)` (no write is linearized at or before its own
  timestamp selection).
* `WriteHistory.effective_le_iff`: `effective(w) ≤ readTime` iff some same-address
  write `v` with `tag(w) ≤ tag(v)` actually publishes at or before `readTime`.
* `WriteHistory.linKey_lt_iff_tag_lt` and `WriteHistory.linKey_le_iff_tag_le`:
  ordering same-address writes by `(effective(w), tag(w))` lexicographically agrees
  with tag order.
* `WriteHistory.isMaxPublishedTag_last_write`: if a read at `readTime` observes the
  maximum actual published tag `w` for address `a`, then `effective(w) ≤ readTime` and
  `w` is the unique last write to `a` with `effective ≤ readTime` under `(effective, tag)`.
* `WriteHistory.readTime_lt_effective_of_no_published`: if no write to `a` has
  published by `readTime`, every write to `a` has `readTime < effective(w)`.
* Independent bounded-index finiteness (`WriteHistory.finite_start_le`,
  `WriteHistory.finite_effective_le`, `WriteHistory.exists_isMaxPublishedTag_of_nonempty`)
  when `(start, owner)` is injective with `[Fintype Owner]`.
* `Counterexample`: a concrete two-write history where a smaller tag selected first
  publishes after a greater tag, refuting publish-time linearization while verifying
  that both effective times coincide at the greater tag's earlier publication and the
  greater tag is last.
-/

namespace DistributedAlgorithms.SharedMemory.RegisterTimestampLinearization

universe r u v w u₁ u₂

/-- A completed write operation in a discrete-time execution history.
The payload `val : Val` is completely unconstrained and never compared. -/
structure CompletedWrite (Addr : Type u) (Tag : Type v) (Val : Type w) where
  /-- Logical register address targeted by the write. -/
  addr : Addr
  /-- Discrete time at which the writer sampled owner slots and selected `tag`. -/
  start : ℕ
  /-- Discrete time at which the writer published `(tag, val)` into its owner slot. -/
  publish : ℕ
  /-- Timestamp tag chosen by the writer. -/
  tag : Tag
  /-- Register payload written by the operation (never compared). -/
  val : Val

/--
An arbitrary (possibly infinite) history of completed writes indexed by `ι`.
No global order is required on `Addr` or `ι`, and no structure is required on `Val`.
-/
structure WriteHistory (ι : Type r) (Addr : Type u) (Tag : Type v) (Val : Type w)
    [LinearOrder Tag] where
  /-- The completed write associated with index `i`. -/
  write : ι → CompletedWrite Addr Tag Val
  /-- Every completed write selects its timestamp strictly before publishing. -/
  start_lt_publish : ∀ i : ι, (write i).start < (write i).publish
  /-- Any write to the same address published at or before a write's selection time
  carries a strictly smaller tag. -/
  tag_lt_of_publish_le_start :
    ∀ {i j : ι}, (write i).addr = (write j).addr →
      (write i).publish ≤ (write j).start →
      (write i).tag < (write j).tag
  /-- Distinct writes to the same address have distinct tags. -/
  same_addr_tag_injective :
    ∀ {i j : ι}, (write i).addr = (write j).addr →
      (write i).tag = (write j).tag → i = j

/-- Helper to instantiate `WriteHistory.same_addr_tag_injective` when tags are
lexicographic `(counter, owner)` pairs and `(counter, owner)` uniquely identifies
same-address writes. -/
theorem same_addr_tag_injective_of_lex_owner
    {ι : Type r} {Addr : Type u} {Counter : Type u₁} {Owner : Type u₂} {Val : Type w}
    (write : ι → CompletedWrite Addr (Counter ×ₗ Owner) Val)
    (howner : ∀ {i j : ι}, (write i).addr = (write j).addr →
      (ofLex (write i).tag).2 = (ofLex (write j).tag).2 →
      (ofLex (write i).tag).1 = (ofLex (write j).tag).1 → i = j) :
    ∀ {i j : ι}, (write i).addr = (write j).addr →
      (write i).tag = (write j).tag → i = j := by
  intro i j haddr htag
  have hof : ofLex (write i).tag = ofLex (write j).tag := congrArg ofLex htag
  exact howner haddr (congrArg Prod.snd hof) (congrArg Prod.fst hof)

/-- Helper to instantiate `WriteHistory.same_addr_tag_injective` from writer-local
strict monotonicity of counters in publication time with owner-ID tie breaking. -/
theorem same_addr_tag_injective_of_owner_strictMono
    {ι : Type r} {Addr : Type u} {Counter : Type u₁} [Preorder Counter]
    {Owner : Type u₂} {Val : Type w}
    (write : ι → CompletedWrite Addr (Counter ×ₗ Owner) Val)
    (hpub_inj : ∀ {i j : ι}, (write i).addr = (write j).addr →
      (ofLex (write i).tag).2 = (ofLex (write j).tag).2 →
      (write i).publish = (write j).publish → i = j)
    (hmono : ∀ {i j : ι}, (write i).addr = (write j).addr →
      (ofLex (write i).tag).2 = (ofLex (write j).tag).2 →
      (write i).publish < (write j).publish →
      (ofLex (write i).tag).1 < (ofLex (write j).tag).1) :
    ∀ {i j : ι}, (write i).addr = (write j).addr →
      (write i).tag = (write j).tag → i = j := by
  apply same_addr_tag_injective_of_lex_owner write
  intro i j haddr hown hcnt
  rcases lt_trichotomy (write i).publish (write j).publish with hlt | heq | hgt
  · exact absurd hcnt (ne_of_lt (hmono haddr hown hlt))
  · exact hpub_inj haddr hown heq
  · exact absurd hcnt.symm (ne_of_lt (hmono haddr.symm hown.symm hgt))

private theorem toLex_le_iff {α : Type u₁} {β : Type u₂} [LT α] [LE β]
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

private theorem toLex_lt_iff {α : Type u₁} {β : Type u₂} [LT α] [LT β]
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

namespace WriteHistory

variable {ι : Type r} {Addr : Type u} {Tag : Type v} {Val : Type w} [LinearOrder Tag]

/-- Write `i` targets address `a` and has actually published at or before `readTime`. -/
def PublishedBy (h : WriteHistory ι Addr Tag Val) (a : Addr) (readTime : ℕ) (i : ι) : Prop :=
  (h.write i).addr = a ∧ (h.write i).publish ≤ readTime

/-- Write `w` is an actual write to `a` published at or before `readTime` whose tag
is maximum among all writes to `a` published at or before `readTime`. -/
def IsMaxPublishedTag (h : WriteHistory ι Addr Tag Val) (a : Addr) (readTime : ℕ) (w : ι) :
    Prop :=
  h.PublishedBy a readTime w ∧
    ∀ v : ι, h.PublishedBy a readTime v → (h.write v).tag ≤ (h.write w).tag

/-- Distinct writes to the same address carry distinct tags. -/
theorem tag_ne_of_ne (h : WriteHistory ι Addr Tag Val) {i j : ι}
    (haddr : (h.write i).addr = (h.write j).addr) (hne : i ≠ j) :
    (h.write i).tag ≠ (h.write j).tag :=
  fun htag => hne (h.same_addr_tag_injective haddr htag)

/-- The maximum actual published write to `a` at `readTime`, when it exists, is unique. -/
theorem isMaxPublishedTag_unique (h : WriteHistory ι Addr Tag Val) {a : Addr} {readTime : ℕ}
    {w₁ w₂ : ι} (h₁ : h.IsMaxPublishedTag a readTime w₁)
    (h₂ : h.IsMaxPublishedTag a readTime w₂) :
    w₁ = w₂ := by
  have hle₁ : (h.write w₁).tag ≤ (h.write w₂).tag := h₂.2 w₁ h₁.1
  have hle₂ : (h.write w₂).tag ≤ (h.write w₁).tag := h₁.2 w₂ h₂.1
  exact h.same_addr_tag_injective (h₁.1.1.trans h₂.1.1.symm) (le_antisymm hle₁ hle₂)

/-- Predicate asserting that some write `v` to the same address as `w` with `tag(w) ≤ tag(v)`
publishes at discrete time `t`. -/
def HasThresholdPublishAt (h : WriteHistory ι Addr Tag Val) (w : ι) (t : ℕ) : Prop :=
  ∃ v : ι, (h.write v).addr = (h.write w).addr ∧
    (h.write w).tag ≤ (h.write v).tag ∧
    (h.write v).publish = t

/-- A threshold publication time exists for every write `w`, witnessed by `w` itself. -/
theorem exists_thresholdPublishAt (h : WriteHistory ι Addr Tag Val) (w : ι) :
    ∃ t : ℕ, h.HasThresholdPublishAt w t :=
  ⟨(h.write w).publish, w, rfl, le_rfl, rfl⟩

open scoped Classical in
/-- The effective linearization time `effective(w)`: the earliest publication time of a
write `v` to the same address with `tag(w) ≤ tag(v)`. -/
noncomputable def effective (h : WriteHistory ι Addr Tag Val) (w : ι) : ℕ :=
  Nat.find (h.exists_thresholdPublishAt w)

open scoped Classical in
/-- `effective(w)` is achieved by an actual same-address write `v` with `tag(w) ≤ tag(v)`. -/
theorem effective_spec (h : WriteHistory ι Addr Tag Val) (w : ι) :
    h.HasThresholdPublishAt w (h.effective w) :=
  Nat.find_spec (h.exists_thresholdPublishAt w)

open scoped Classical in
/-- `effective(w)` is at most any threshold publication time for `w`. -/
theorem effective_le_of_thresholdPublishAt (h : WriteHistory ι Addr Tag Val) {w : ι} {t : ℕ}
    (ht : h.HasThresholdPublishAt w t) :
    h.effective w ≤ t :=
  Nat.find_min' (h.exists_thresholdPublishAt w) ht

/-- Any same-address write `v` with `tag(w) ≤ tag(v)` upper-bounds `effective(w)` by `publish(v)`. -/
theorem effective_le_of_le_tag (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write v).addr = (h.write w).addr)
    (htag : (h.write w).tag ≤ (h.write v).tag) :
    h.effective w ≤ (h.write v).publish :=
  h.effective_le_of_thresholdPublishAt ⟨v, haddr, htag, rfl⟩

/-- Any lower bound on all threshold publication times for `w` lower-bounds `effective(w)`. -/
theorem le_effective_of_forall (h : WriteHistory ι Addr Tag Val) {w : ι} {t : ℕ}
    (hall : ∀ v : ι, (h.write v).addr = (h.write w).addr →
      (h.write w).tag ≤ (h.write v).tag → t ≤ (h.write v).publish) :
    t ≤ h.effective w := by
  rcases h.effective_spec w with ⟨v, haddr, htag, hpub⟩
  rw [← hpub]
  exact hall v haddr htag

/-- `effective(w) ≤ publish(w)`. -/
theorem effective_le_publish (h : WriteHistory ι Addr Tag Val) (w : ι) :
    h.effective w ≤ (h.write w).publish :=
  h.effective_le_of_le_tag rfl le_rfl

/-- `start(w) < effective(w)`: a write cannot be linearized at or before its own
timestamp selection. -/
theorem start_lt_effective (h : WriteHistory ι Addr Tag Val) (w : ι) :
    (h.write w).start < h.effective w := by
  rcases h.effective_spec w with ⟨v, haddr, htag, hpub⟩
  rw [← hpub]
  by_contra hnot
  have hle : (h.write v).publish ≤ (h.write w).start := by omega
  have hlt : (h.write v).tag < (h.write w).tag :=
    h.tag_lt_of_publish_le_start haddr hle
  exact not_lt_of_ge htag hlt

/-- Combined interval bound `start(w) < effective(w) ≤ publish(w)`. -/
theorem start_lt_effective_le_publish (h : WriteHistory ι Addr Tag Val) (w : ι) :
    (h.write w).start < h.effective w ∧ h.effective w ≤ (h.write w).publish :=
  ⟨h.start_lt_effective w, h.effective_le_publish w⟩

/-- A write cannot be linearized at or before its own timestamp selection. -/
theorem not_effective_le_start (h : WriteHistory ι Addr Tag Val) (w : ι) :
    ¬ h.effective w ≤ (h.write w).start := by
  have hlt := h.start_lt_effective w
  omega

/-- Threshold characterization: `effective(w) ≤ readTime` iff some same-address write `v`
with `tag(w) ≤ tag(v)` actually published at or before `readTime`. -/
theorem effective_le_iff (h : WriteHistory ι Addr Tag Val) (w : ι) (readTime : ℕ) :
    h.effective w ≤ readTime ↔
      ∃ v : ι, (h.write v).addr = (h.write w).addr ∧
        (h.write w).tag ≤ (h.write v).tag ∧
        (h.write v).publish ≤ readTime := by
  constructor
  · intro heff
    rcases h.effective_spec w with ⟨v, haddr, htag, hpub⟩
    refine ⟨v, haddr, htag, ?_⟩
    rw [hpub]
    exact heff
  · rintro ⟨v, haddr, htag, hpub⟩
    exact le_trans (h.effective_le_of_le_tag haddr htag) hpub

/-- Equivalent threshold characterization phrased via `PublishedBy`. -/
theorem effective_le_iff_exists_publishedBy (h : WriteHistory ι Addr Tag Val) (w : ι)
    (readTime : ℕ) :
    h.effective w ≤ readTime ↔
      ∃ v : ι, h.PublishedBy (h.write w).addr readTime v ∧
        (h.write w).tag ≤ (h.write v).tag := by
  rw [h.effective_le_iff]
  constructor
  · rintro ⟨v, haddr, htag, hpub⟩
    exact ⟨v, ⟨haddr, hpub⟩, htag⟩
  · rintro ⟨v, ⟨haddr, hpub⟩, htag⟩
    exact ⟨v, haddr, htag, hpub⟩

/-- Monotonicity of `effective` in the tag order for same-address writes. -/
theorem effective_mono_of_le_tag (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr)
    (htag : (h.write w).tag ≤ (h.write v).tag) :
    h.effective w ≤ h.effective v := by
  rcases h.effective_spec v with ⟨u, hu_addr, hu_tag, hu_pub⟩
  rw [← hu_pub]
  exact h.effective_le_of_le_tag (hu_addr.trans haddr.symm) (le_trans htag hu_tag)

/-- For distinct tags on the same address, `tag(w) < tag(v)` implies
`effective(w) ≤ effective(v)`. -/
theorem effective_le_of_lt_tag (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr)
    (htag : (h.write w).tag < (h.write v).tag) :
    h.effective w ≤ h.effective v :=
  h.effective_mono_of_le_tag haddr (le_of_lt htag)

/-- Linearization key `(effective(w), tag(w))`, ordered lexicographically by effective time
first and tag second. Only same-address writes are compared; tie breaking across distinct
addresses is left to the scheduler. -/
noncomputable def linKey (h : WriteHistory ι Addr Tag Val) (w : ι) : ℕ ×ₗ Tag :=
  toLex (h.effective w, (h.write w).tag)

/-- Same-address non-strict linearization order: `w` and `v` target the same address and
`(effective(w), tag(w)) ≤ (effective(v), tag(v))` lexicographically. -/
def SameAddrLinLe (h : WriteHistory ι Addr Tag Val) (w v : ι) : Prop :=
  (h.write w).addr = (h.write v).addr ∧ h.linKey w ≤ h.linKey v

/-- Same-address strict linearization order: `w` and `v` target the same address and
`(effective(w), tag(w)) < (effective(v), tag(v))` lexicographically. -/
def SameAddrLinLt (h : WriteHistory ι Addr Tag Val) (w v : ι) : Prop :=
  (h.write w).addr = (h.write v).addr ∧ h.linKey w < h.linKey v

theorem linKey_le_iff (h : WriteHistory ι Addr Tag Val) {w v : ι} :
    h.linKey w ≤ h.linKey v ↔
      h.effective w < h.effective v ∨
        (h.effective w = h.effective v ∧ (h.write w).tag ≤ (h.write v).tag) :=
  toLex_le_iff

theorem linKey_lt_iff (h : WriteHistory ι Addr Tag Val) {w v : ι} :
    h.linKey w < h.linKey v ↔
      h.effective w < h.effective v ∨
        (h.effective w = h.effective v ∧ (h.write w).tag < (h.write v).tag) :=
  toLex_lt_iff

/-- On same-address writes, strict tag order implies strict `(effective, tag)` order. -/
theorem linKey_lt_of_tag_lt (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr)
    (htag : (h.write w).tag < (h.write v).tag) :
    h.linKey w < h.linKey v := by
  rw [h.linKey_lt_iff]
  rcases lt_or_eq_of_le (h.effective_le_of_lt_tag haddr htag) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, htag⟩

/-- On same-address writes, non-strict tag order implies non-strict `(effective, tag)` order. -/
theorem linKey_le_of_tag_le (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr)
    (htag : (h.write w).tag ≤ (h.write v).tag) :
    h.linKey w ≤ h.linKey v := by
  rw [h.linKey_le_iff]
  rcases lt_or_eq_of_le (h.effective_mono_of_le_tag haddr htag) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, htag⟩

/-- On same-address writes, the strict `(effective, tag)` order agrees exactly with strict
tag order. -/
theorem linKey_lt_iff_tag_lt (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr) :
    h.linKey w < h.linKey v ↔ (h.write w).tag < (h.write v).tag := by
  constructor
  · intro hlt
    by_contra hnot
    have hge : (h.write v).tag ≤ (h.write w).tag := le_of_not_gt hnot
    have hle : h.linKey v ≤ h.linKey w := h.linKey_le_of_tag_le haddr.symm hge
    exact not_lt_of_ge hle hlt
  · exact h.linKey_lt_of_tag_lt haddr

/-- On same-address writes, the non-strict `(effective, tag)` order agrees exactly with
non-strict tag order. -/
theorem linKey_le_iff_tag_le (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr) :
    h.linKey w ≤ h.linKey v ↔ (h.write w).tag ≤ (h.write v).tag := by
  constructor
  · intro hle
    by_contra hnot
    have hgt : (h.write v).tag < (h.write w).tag := lt_of_not_ge hnot
    have hlt : h.linKey v < h.linKey w := h.linKey_lt_of_tag_lt haddr.symm hgt
    exact not_lt_of_ge hle hlt
  · exact h.linKey_le_of_tag_le haddr

/-- On writes to the same address, `linKey` is injective. -/
theorem same_addr_linKey_injective (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr)
    (hkey : h.linKey w = h.linKey v) :
    w = v :=
  h.same_addr_tag_injective haddr (congrArg (fun x => (ofLex x).2) hkey)

/-- Trichotomy of `SameAddrLinLt` on writes to the same address. -/
theorem sameAddrLinLt_trichotomy (h : WriteHistory ι Addr Tag Val) {w v : ι}
    (haddr : (h.write w).addr = (h.write v).addr) :
    h.SameAddrLinLt w v ∨ w = v ∨ h.SameAddrLinLt v w := by
  rcases lt_trichotomy (h.write w).tag (h.write v).tag with hlt | heq | hgt
  · exact Or.inl ⟨haddr, h.linKey_lt_of_tag_lt haddr hlt⟩
  · exact Or.inr (Or.inl (h.same_addr_tag_injective haddr heq))
  · exact Or.inr (Or.inr ⟨haddr.symm, h.linKey_lt_of_tag_lt haddr.symm hgt⟩)

/-- If a read at `readTime` observes the maximum actual published write `w` at address `a`,
then `effective(w) ≤ readTime`. -/
theorem effective_le_of_isMaxPublishedTag (h : WriteHistory ι Addr Tag Val)
    {a : Addr} {readTime : ℕ} {w : ι}
    (hw : h.IsMaxPublishedTag a readTime w) :
    h.effective w ≤ readTime :=
  le_trans (h.effective_le_publish w) hw.1.2

/-- If a read at `readTime` observes the maximum actual published write `w` at address `a`,
then every write `u` to `a` with `effective(u) ≤ readTime` has `tag(u) ≤ tag(w)`. -/
theorem tag_le_of_effective_le_of_isMaxPublishedTag (h : WriteHistory ι Addr Tag Val)
    {a : Addr} {readTime : ℕ} {w u : ι}
    (hw : h.IsMaxPublishedTag a readTime w)
    (hu_addr : (h.write u).addr = a)
    (hu_eff : h.effective u ≤ readTime) :
    (h.write u).tag ≤ (h.write w).tag := by
  rw [h.effective_le_iff] at hu_eff
  rcases hu_eff with ⟨v, hv_addr, hv_tag, hv_pub⟩
  have hv_pubBy : h.PublishedBy a readTime v := ⟨hv_addr.trans hu_addr, hv_pub⟩
  exact le_trans hv_tag (hw.2 v hv_pubBy)

/-- Under the same hypotheses, every write `u` to `a` with `effective(u) ≤ readTime` has
`effective(u) ≤ effective(w)`. -/
theorem effective_le_of_effective_le_of_isMaxPublishedTag (h : WriteHistory ι Addr Tag Val)
    {a : Addr} {readTime : ℕ} {w u : ι}
    (hw : h.IsMaxPublishedTag a readTime w)
    (hu_addr : (h.write u).addr = a)
    (hu_eff : h.effective u ≤ readTime) :
    h.effective u ≤ h.effective w :=
  h.effective_mono_of_le_tag (hu_addr.trans hw.1.1.symm)
    (h.tag_le_of_effective_le_of_isMaxPublishedTag hw hu_addr hu_eff)

/-- Main last-write theorem: if a read at `readTime` observes the maximum actual published
write `w` to address `a`, then `effective(w) ≤ readTime` and `w` is the last write to `a`
with `effective ≤ readTime` when ordering by effective time first and tag second. -/
theorem isMaxPublishedTag_last_write (h : WriteHistory ι Addr Tag Val)
    {a : Addr} {readTime : ℕ} {w : ι}
    (hw : h.IsMaxPublishedTag a readTime w) :
    h.effective w ≤ readTime ∧
      ∀ u : ι, (h.write u).addr = a → h.effective u ≤ readTime →
        (h.write u).tag ≤ (h.write w).tag ∧
          h.effective u ≤ h.effective w ∧
          h.SameAddrLinLe u w := by
  refine ⟨h.effective_le_of_isMaxPublishedTag hw, ?_⟩
  intro u hu_addr hu_eff
  have haddr_uw : (h.write u).addr = (h.write w).addr := hu_addr.trans hw.1.1.symm
  have htag : (h.write u).tag ≤ (h.write w).tag :=
    h.tag_le_of_effective_le_of_isMaxPublishedTag hw hu_addr hu_eff
  have heff : h.effective u ≤ h.effective w :=
    h.effective_mono_of_le_tag haddr_uw htag
  have hlin : h.SameAddrLinLe u w := ⟨haddr_uw, h.linKey_le_of_tag_le haddr_uw htag⟩
  exact ⟨htag, heff, hlin⟩

/-- Strict predecessor form: any write `u ≠ w` to `a` with `effective(u) ≤ readTime`
strictly precedes the maximum actual published write `w` in `(effective, tag)` order. -/
theorem sameAddrLinLt_of_ne_of_effective_le_of_isMaxPublishedTag
    (h : WriteHistory ι Addr Tag Val) {a : Addr} {readTime : ℕ} {w u : ι}
    (hw : h.IsMaxPublishedTag a readTime w)
    (hu_addr : (h.write u).addr = a)
    (hu_eff : h.effective u ≤ readTime)
    (hne : u ≠ w) :
    h.SameAddrLinLt u w := by
  have haddr_uw : (h.write u).addr = (h.write w).addr := hu_addr.trans hw.1.1.symm
  have htag_le : (h.write u).tag ≤ (h.write w).tag :=
    h.tag_le_of_effective_le_of_isMaxPublishedTag hw hu_addr hu_eff
  have htag_ne : (h.write u).tag ≠ (h.write w).tag := h.tag_ne_of_ne haddr_uw hne
  exact ⟨haddr_uw, h.linKey_lt_of_tag_lt haddr_uw (lt_of_le_of_ne htag_le htag_ne)⟩

/-- Empty-publication theorem: if no write to address `a` has actually published at or
before `readTime`, then every write to `a` has effective time strictly after `readTime`. -/
theorem readTime_lt_effective_of_no_published (h : WriteHistory ι Addr Tag Val)
    {a : Addr} {readTime : ℕ}
    (hno : ∀ v : ι, ¬ h.PublishedBy a readTime v) :
    ∀ w : ι, (h.write w).addr = a → readTime < h.effective w := by
  intro w hw_addr
  rcases h.effective_spec w with ⟨v, hv_addr, _, hv_pub⟩
  rw [← hv_pub]
  by_contra hnot
  have hle : (h.write v).publish ≤ readTime := by omega
  exact hno v ⟨hv_addr.trans hw_addr, hle⟩

/-- Variant of `readTime_lt_effective_of_no_published` using an explicit strict-inequality
hypothesis on publication times. -/
theorem readTime_lt_effective_of_forall_readTime_lt_publish (h : WriteHistory ι Addr Tag Val)
    {a : Addr} {readTime : ℕ}
    (hno : ∀ v : ι, (h.write v).addr = a → readTime < (h.write v).publish) :
    ∀ w : ι, (h.write w).addr = a → readTime < h.effective w :=
  h.readTime_lt_effective_of_no_published fun v hv => by
    have hlt := hno v hv.1
    have hle := hv.2
    omega

/-! ### Bounded-Index Finiteness (Independent of Core Ordered Read Claims) -/

section BoundedIndexFiniteness

variable {Owner : Type u₁} [Fintype Owner]

/-- If `(start, owner)` is injective on write indices and `Owner` is finite, then only
finitely many writes have selection time at most `t`. -/
theorem finite_start_le (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    (t : ℕ) :
    ({i : ι | (h.write i).start ≤ t} : Set ι).Finite := by
  let S : Set ι := {i : ι | (h.write i).start ≤ t}
  let f : S → Fin (t + 1) × Owner :=
    fun x => (⟨(h.write x.1).start, Nat.lt_succ_of_le x.2⟩, owner x.1)
  have hf : Function.Injective f := by
    intro x y hxy
    have hpair : ((h.write x.1).start, owner x.1) = ((h.write y.1).start, owner y.1) :=
      Prod.ext (congrArg (fun p => p.1.val) hxy) (congrArg (fun p : Fin _ × Owner => p.2) hxy)
    exact Subtype.ext (hinj hpair)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- Only finitely many writes have effective time at most `t` (since `start < effective`). -/
theorem finite_effective_le (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    (t : ℕ) :
    ({i : ι | h.effective i ≤ t} : Set ι).Finite :=
  (h.finite_start_le owner hinj t).subset fun i hi =>
    le_of_lt (lt_of_lt_of_le (h.start_lt_effective i) hi)

/-- Only finitely many writes publish at or before `t` (since `start < publish`). -/
theorem finite_publish_le (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    (t : ℕ) :
    ({i : ι | (h.write i).publish ≤ t} : Set ι).Finite :=
  (h.finite_start_le owner hinj t).subset fun i hi =>
    le_of_lt (lt_of_lt_of_le (h.start_lt_publish i) hi)

/-- Only finitely many writes target address `a` and publish at or before `t`. -/
theorem finite_publishedBy (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    (a : Addr) (t : ℕ) :
    ({i : ι | h.PublishedBy a t i} : Set ι).Finite :=
  (h.finite_publish_le owner hinj t).subset fun _ hi => hi.2

/-- Only finitely many writes target address `a` and have effective time at most `t`. -/
theorem finite_addr_and_effective_le (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    (a : Addr) (t : ℕ) :
    ({i : ι | (h.write i).addr = a ∧ h.effective i ≤ t} : Set ι).Finite :=
  (h.finite_effective_le owner hinj t).subset fun _ hi => hi.2

/-- Cardinality bound on writes with selection time at most `t`. -/
theorem card_toFinset_start_le (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    (t : ℕ) :
    (h.finite_start_le owner hinj t).toFinset.card ≤ (t + 1) * Fintype.card Owner := by
  let hfin := h.finite_start_le owner hinj t
  let s : Finset ι := hfin.toFinset
  let f : s → Fin (t + 1) × Owner := fun x =>
    (⟨(h.write x.1).start, Nat.lt_succ_of_le (hfin.mem_toFinset.mp x.2)⟩, owner x.1)
  have hf : Function.Injective f := by
    intro x y hxy
    have hpair : ((h.write x.1).start, owner x.1) = ((h.write y.1).start, owner y.1) :=
      Prod.ext (congrArg (fun p => p.1.val) hxy) (congrArg (fun p : Fin _ × Owner => p.2) hxy)
    exact Subtype.ext (hinj hpair)
  calc
    s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Fin (t + 1) × Owner) := Fintype.card_le_of_injective f hf
    _ = (t + 1) * Fintype.card Owner := by rw [Fintype.card_prod, Fintype.card_fin]

/-- Sharp cardinality bound on writes with effective time at most `t` (using `start < effective ≤ t`). -/
theorem card_toFinset_effective_le (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    (t : ℕ) :
    (h.finite_effective_le owner hinj t).toFinset.card ≤ t * Fintype.card Owner := by
  let hfin := h.finite_effective_le owner hinj t
  let s : Finset ι := hfin.toFinset
  let f : s → Fin t × Owner := fun x =>
    (⟨(h.write x.1).start, lt_of_lt_of_le (h.start_lt_effective x.1) (hfin.mem_toFinset.mp x.2)⟩,
      owner x.1)
  have hf : Function.Injective f := by
    intro x y hxy
    have hpair : ((h.write x.1).start, owner x.1) = ((h.write y.1).start, owner y.1) :=
      Prod.ext (congrArg (fun p => p.1.val) hxy) (congrArg (fun p : Fin _ × Owner => p.2) hxy)
    exact Subtype.ext (hinj hpair)
  calc
    s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Fin t × Owner) := Fintype.card_le_of_injective f hf
    _ = t * Fintype.card Owner := by rw [Fintype.card_prod, Fintype.card_fin]

/-- Under bounded-index finiteness, whenever at least one write to `a` has published at or
before `readTime`, a maximum published write to `a` exists. -/
theorem exists_isMaxPublishedTag_of_nonempty (h : WriteHistory ι Addr Tag Val)
    (owner : ι → Owner)
    (hinj : Function.Injective (fun i => ((h.write i).start, owner i)))
    {a : Addr} {readTime : ℕ}
    (hne : ∃ v : ι, h.PublishedBy a readTime v) :
    ∃ w : ι, h.IsMaxPublishedTag a readTime w := by
  let hfin := h.finite_publishedBy owner hinj a readTime
  let s : Finset ι := hfin.toFinset
  have hs_ne : s.Nonempty := by
    rcases hne with ⟨v, hv⟩
    exact ⟨v, hfin.mem_toFinset.mpr hv⟩
  let tags : Finset Tag := s.image (fun v => (h.write v).tag)
  have htags_ne : tags.Nonempty := hs_ne.image _
  have hmax_mem : tags.max' htags_ne ∈ tags := Finset.max'_mem tags htags_ne
  rcases Finset.mem_image.mp hmax_mem with ⟨w, hw_mem, hw_tag⟩
  refine ⟨w, hfin.mem_toFinset.mp hw_mem, ?_⟩
  intro v hv
  have hv_mem : v ∈ s := hfin.mem_toFinset.mpr hv
  have hv_tag_mem : (h.write v).tag ∈ tags := Finset.mem_image_of_mem _ hv_mem
  rw [hw_tag]
  exact Finset.le_max' tags (h.write v).tag hv_tag_mem

end BoundedIndexFiniteness

end WriteHistory

/-! ### Concrete Counterexample to Publish-Time Linearization -/

namespace Counterexample

/-- Write `0`: smaller tag `(1, 0)`, selected first (`start = 0`), published late (`publish = 3`). -/
abbrev w₀ : Fin 2 := ⟨0, by omega⟩

/-- Write `1`: greater tag `(1, 1)`, selected second (`start = 1`), published early (`publish = 2`). -/
abbrev w₁ : Fin 2 := ⟨1, by omega⟩

private theorem fin2_eq_w₀_or_w₁ (i : Fin 2) : i = w₀ ∨ i = w₁ := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact Or.inl (Fin.ext rfl)
  | 1 => exact Or.inr (Fin.ext rfl)
  | _ + 2 => omega

/-- Two concurrent writes to the single register `()`, parameterized over arbitrary
(uncompared) payloads `v₀ v₁ : Val`. -/
def writes {Val : Type w} (v₀ v₁ : Val) (i : Fin 2) : CompletedWrite Unit (ℕ ×ₗ Fin 2) Val :=
  match i.val with
  | 0 => { addr := (), start := 0, publish := 3, tag := toLex (1, w₀), val := v₀ }
  | _ => { addr := (), start := 1, publish := 2, tag := toLex (1, w₁), val := v₁ }

@[simp] theorem writes_w₀ {Val : Type w} (v₀ v₁ : Val) :
    writes v₀ v₁ w₀ =
      { addr := (), start := 0, publish := 3, tag := toLex (1, w₀), val := v₀ } := rfl

@[simp] theorem writes_w₁ {Val : Type w} (v₀ v₁ : Val) :
    writes v₀ v₁ w₁ =
      { addr := (), start := 1, publish := 2, tag := toLex (1, w₁), val := v₁ } := rfl

theorem tag_w₀_lt_w₁ {Val : Type w} (v₀ v₁ : Val) :
    (writes v₀ v₁ w₀).tag < (writes v₀ v₁ w₁).tag := by
  rw [writes_w₀, writes_w₁]
  dsimp
  rw [toLex_lt_iff]
  refine Or.inr ⟨rfl, ?_⟩
  change (0 : ℕ) < 1
  omega

/-- The two-write counterexample satisfies every `WriteHistory` invariant. -/
def history {Val : Type w} (v₀ v₁ : Val) : WriteHistory (Fin 2) Unit (ℕ ×ₗ Fin 2) Val where
  write := writes v₀ v₁
  start_lt_publish := by
    intro i
    rcases fin2_eq_w₀_or_w₁ i with rfl | rfl <;> (simp only [writes_w₀, writes_w₁]; omega)
  tag_lt_of_publish_le_start := by
    intro i j _ hle
    rcases fin2_eq_w₀_or_w₁ i with rfl | rfl <;>
      rcases fin2_eq_w₀_or_w₁ j with rfl | rfl <;>
      (simp only [writes_w₀, writes_w₁] at hle; omega)
  same_addr_tag_injective := by
    intro i j _ htag
    rcases fin2_eq_w₀_or_w₁ i with rfl | rfl <;>
      rcases fin2_eq_w₀_or_w₁ j with rfl | rfl
    · rfl
    · exact absurd htag (ne_of_lt (tag_w₀_lt_w₁ v₀ v₁))
    · exact absurd htag.symm (ne_of_lt (tag_w₀_lt_w₁ v₀ v₁))
    · rfl

theorem effective_w₀_eq_two {Val : Type w} (v₀ v₁ : Val) :
    (history v₀ v₁).effective w₀ = 2 := by
  apply le_antisymm
  · exact (history v₀ v₁).effective_le_of_le_tag (v := w₁) rfl
      (le_of_lt (tag_w₀_lt_w₁ v₀ v₁))
  · apply (history v₀ v₁).le_effective_of_forall
    intro v _ _
    rcases fin2_eq_w₀_or_w₁ v with rfl | rfl <;>
      (simp only [history, writes_w₀, writes_w₁]; omega)

theorem effective_w₁_eq_two {Val : Type w} (v₀ v₁ : Val) :
    (history v₀ v₁).effective w₁ = 2 := by
  apply le_antisymm
  · exact (history v₀ v₁).effective_le_publish w₁
  · apply (history v₀ v₁).le_effective_of_forall
    intro v _ _
    rcases fin2_eq_w₀_or_w₁ v with rfl | rfl <;>
      (simp only [history, writes_w₀, writes_w₁]; omega)

theorem w₁_isMaxPublishedTag_at_two {Val : Type w} (v₀ v₁ : Val) :
    (history v₀ v₁).IsMaxPublishedTag () 2 w₁ := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · simp only [history, writes_w₁]; omega
  · intro v hv
    rcases fin2_eq_w₀_or_w₁ v with rfl | rfl
    · have hpub := hv.2
      simp only [history, writes_w₀] at hpub
      omega
    · exact le_rfl

theorem w₁_isMaxPublishedTag_at_three {Val : Type w} (v₀ v₁ : Val) :
    (history v₀ v₁).IsMaxPublishedTag () 3 w₁ := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · simp only [history, writes_w₁]; omega
  · intro v _
    rcases fin2_eq_w₀_or_w₁ v with rfl | rfl
    · exact le_of_lt (tag_w₀_lt_w₁ v₀ v₁)
    · exact le_rfl

theorem w₀_not_isMaxPublishedTag_at_three {Val : Type w} (v₀ v₁ : Val) :
    ¬ (history v₀ v₁).IsMaxPublishedTag () 3 w₀ := by
  intro hw₀
  have hle : ((history v₀ v₁).write w₁).tag ≤ ((history v₀ v₁).write w₀).tag :=
    hw₀.2 w₁ (w₁_isMaxPublishedTag_at_three v₀ v₁).1
  exact not_lt_of_ge hle (tag_w₀_lt_w₁ v₀ v₁)

theorem no_published_at_one {Val : Type w} (v₀ v₁ : Val) :
    ∀ v : Fin 2, ¬ (history v₀ v₁).PublishedBy () 1 v := by
  intro v hv
  have hpub := hv.2
  rcases fin2_eq_w₀_or_w₁ v with rfl | rfl <;>
    (simp only [history, writes_w₀, writes_w₁] at hpub; omega)

/-- Concrete distinction between publish-time order and effective-time order:
* `w₀` has a smaller tag and earlier selection than `w₁`, but publishes *after* `w₁`
  (`publish(w₁) = 2 < 3 = publish(w₀)`).
* Therefore ordering by publication time places `w₀` after `w₁`, disagreeing with the
  read at time `3` (which observes the maximum published tag `w₁`, not `w₀`).
* By contrast, `effective(w₀) = effective(w₁) = publish(w₁) = 2`, so both effective times
  coincide at the greater tag's earlier publication, and `(effective, tag)` places the
  greater tag `w₁` strictly last (`SameAddrLinLt w₀ w₁`). -/
theorem publish_order_refuted_and_effective_order_agrees {Val : Type w} (v₀ v₁ : Val) :
    ((history v₀ v₁).write w₀).tag < ((history v₀ v₁).write w₁).tag ∧
    ((history v₀ v₁).write w₀).start < ((history v₀ v₁).write w₁).start ∧
    ((history v₀ v₁).write w₁).publish < ((history v₀ v₁).write w₀).publish ∧
    (history v₀ v₁).effective w₀ = ((history v₀ v₁).write w₁).publish ∧
    (history v₀ v₁).effective w₁ = ((history v₀ v₁).write w₁).publish ∧
    (history v₀ v₁).SameAddrLinLt w₀ w₁ ∧
    (history v₀ v₁).IsMaxPublishedTag () 2 w₁ ∧
    (history v₀ v₁).IsMaxPublishedTag () 3 w₁ ∧
    ¬ (history v₀ v₁).IsMaxPublishedTag () 3 w₀ ∧
    (∀ w : Fin 2, 1 < (history v₀ v₁).effective w) := by
  refine ⟨tag_w₀_lt_w₁ v₀ v₁, ?_, ?_, ?_, ?_, ?_,
    w₁_isMaxPublishedTag_at_two v₀ v₁,
    w₁_isMaxPublishedTag_at_three v₀ v₁,
    w₀_not_isMaxPublishedTag_at_three v₀ v₁, ?_⟩
  · simp only [history, writes_w₀, writes_w₁]; omega
  · simp only [history, writes_w₀, writes_w₁]; omega
  · exact effective_w₀_eq_two v₀ v₁
  · exact effective_w₁_eq_two v₀ v₁
  · exact ⟨rfl, (history v₀ v₁).linKey_lt_of_tag_lt rfl (tag_w₀_lt_w₁ v₀ v₁)⟩
  · intro w
    exact (history v₀ v₁).readTime_lt_effective_of_no_published
      (no_published_at_one v₀ v₁) w rfl

end Counterexample

end DistributedAlgorithms.SharedMemory.RegisterTimestampLinearization

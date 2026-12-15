import DistributedAlgorithms.Ring

namespace DistributedAlgorithms.ComparisonRingLowerBound

open DistributedAlgorithms.Ring

universe u v

/-! ### Elementary Arithmetic and Finite Sum Utilities -/

theorem two_pow_pos (m : Nat) : 0 < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

local instance instNeZeroTwoPow (m : Nat) : NeZero (2 ^ m) :=
  ⟨Nat.ne_of_gt (two_pow_pos m)⟩

theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl 1
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih hab
      rw [Nat.pow_succ]
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

theorem two_pow_add (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, Nat.mul_assoc]

theorem euclid_unique {d q₁ r₁ q₂ r₂ : Nat} (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (h : d * q₁ + r₁ = d * q₂ + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    by_cases hlt : q₁ < q₂
    · have h1 : q₁ + 1 ≤ q₂ := hlt
      have h2 : d * (q₁ + 1) ≤ d * q₂ := Nat.mul_le_mul_left d h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    · by_cases hgt : q₂ < q₁
      · have h1 : q₂ + 1 ≤ q₁ := hgt
        have h2 : d * (q₂ + 1) ≤ d * q₁ := Nat.mul_le_mul_left d h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      · omega
  subst hq
  exact ⟨rfl, by omega⟩

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumNat m f + f m

theorem sumNat_congr {m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i = g i) :
    sumNat m f = sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumNat_add (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    rw [Nat.add_succ, sumNat, sumNat, ih, Nat.add_assoc]

theorem sumNat_const (m c : Nat) : sumNat m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [sumNat, ih, Nat.succ_mul]

theorem sumNat_mono_bound {m₁ m₂ : Nat} (h : m₁ ≤ m₂) (f : Nat → Nat) :
    sumNat m₁ f ≤ sumNat m₂ f := by
  induction m₂ with
  | zero =>
    have hm : m₁ = 0 := by omega
    subst hm
    exact Nat.le_refl 0
  | succ m₂ ih =>
    by_cases hle : m₁ ≤ m₂
    · have := ih hle
      rw [sumNat]
      omega
    · have hm : m₁ = m₂ + 1 := by omega
      subst hm
      exact Nat.le_refl _

theorem sumNat_eq_zero_iff (m : Nat) (f : Nat → Nat) :
    sumNat m f = 0 ↔ ∀ i < m, f i = 0 := by
  induction m with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ m ih =>
    simp only [sumNat]
    constructor
    · intro h i hi
      have h1 : sumNat m f = 0 := by omega
      have h2 : f m = 0 := by omega
      by_cases him : i < m
      · exact (ih.mp h1) i him
      · have : i = m := by omega
        subst this
        exact h2
    · intro h
      have h1 : sumNat m f = 0 := ih.mpr (fun i hi => h i (by omega))
      have h2 : f m = 0 := h m (by omega)
      omega

theorem sumNat_pos_iff (m : Nat) (f : Nat → Nat) :
    0 < sumNat m f ↔ ∃ i, i < m ∧ 0 < f i := by
  induction m with
  | zero =>
    constructor
    · intro h; simp [sumNat] at h
    · rintro ⟨i, hi, _⟩; omega
  | succ m ih =>
    simp only [sumNat]
    constructor
    · intro h
      by_cases hm : 0 < f m
      · exact ⟨m, by omega, hm⟩
      · have h1 : 0 < sumNat m f := by omega
        obtain ⟨i, hi, hfi⟩ := ih.mp h1
        exact ⟨i, by omega, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      by_cases him : i < m
      · have h1 : 0 < sumNat m f := ih.mpr ⟨i, him, hfi⟩
        omega
      · have : i = m := by omega
        subst this
        omega

theorem sumNat_zeroAt (k y : Nat) (f : Nat → Nat) :
    (y < k → sumNat k f = sumNat k (fun i => if i = y then 0 else f i) + f y) ∧
    (k ≤ y → sumNat k f = sumNat k (fun i => if i = y then 0 else f i)) := by
  induction k with
  | zero =>
    constructor
    · intro h; omega
    · intro _; rfl
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro hy
      simp only [sumNat]
      by_cases hky : k = y
      · subst hky
        have h2 := ih2 (Nat.le_refl k)
        rw [ite_eq_left rfl]
        omega
      · have h1 := ih1 (by omega)
        rw [ite_eq_right hky]
        omega
    · intro hy
      simp only [sumNat]
      have h2 := ih2 (by omega)
      have hne : k ≠ y := by omega
      rw [ite_eq_right hne]
      omega

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumNat n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

theorem sumFin_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    sumFin f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  unfold sumFin
  rw [sumNat_eq_zero_iff]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    rw [dite_eq_left i.isLt] at hi
    exact hi
  · intro h i hi
    rw [dite_eq_left hi]
    exact h ⟨i, hi⟩

theorem sumFin_pos_iff {n : Nat} (f : Fin n → Nat) :
    0 < sumFin f ↔ ∃ i : Fin n, 0 < f i := by
  unfold sumFin
  rw [sumNat_pos_iff]
  constructor
  · rintro ⟨i, hi, hfi⟩
    rw [dite_eq_left hi] at hfi
    exact ⟨⟨i, hi⟩, hfi⟩
  · rintro ⟨i, hfi⟩
    refine ⟨i.val, i.isLt, ?_⟩
    rw [dite_eq_left i.isLt]
    exact hfi

theorem sumFin_zeroAt {n : Nat} (f : Fin n → Nat) (y : Fin n) :
    sumFin f = sumFin (fun x : Fin n => if x = y then 0 else f x) + f y := by
  unfold sumFin
  have h := (sumNat_zeroAt n y.val (fun i => if hi : i < n then f ⟨i, hi⟩ else 0)).1 y.isLt
  rw [dite_eq_left y.isLt] at h
  rw [h]
  congr 1
  apply sumNat_congr
  intro i hi
  rw [dite_eq_left hi, dite_eq_left hi]
  by_cases heq : i = y.val
  · have hfeq : (⟨i, hi⟩ : Fin n) = y := Fin.ext heq
    simp only [ite_eq_left heq, ite_eq_left hfeq]
  · have hfeq : (⟨i, hi⟩ : Fin n) ≠ y := fun h => heq (congrArg Fin.val h)
    simp only [ite_eq_right heq, ite_eq_right hfeq]

theorem sumFin_ge_of_inj {m n : Nat} (f : Fin n → Nat) (g : Fin m → Fin n)
    (hinj : Function.Injective g) (hpos : ∀ x : Fin m, 1 ≤ f (g x)) :
    m ≤ sumFin f := by
  induction m generalizing f with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let y : Fin n := g last
    let f' : Fin n → Nat := fun z => if z = y then 0 else f z
    let g' : Fin m → Fin n := fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
    have hinj' : Function.Injective g' := by
      intro x₁ x₂ hx
      have h := hinj hx
      exact Fin.ext (congrArg (fun z : Fin (m+1) => z.val) h)
    have hpos' : ∀ x : Fin m, 1 ≤ f' (g' x) := by
      intro x
      have hne : g' x ≠ y := by
        intro heq
        have h := hinj heq
        have hval : x.val = m := congrArg Fin.val h
        omega
      dsimp only [f']
      rw [ite_eq_right hne]
      exact hpos ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
    have ihm : m ≤ sumFin f' := ih f' g' hinj' hpos'
    have hy : 1 ≤ f y := hpos last
    have hsplit : sumFin f = sumFin f' + f y := sumFin_zeroAt f y
    omega

/-! ### Ring Indexing Helpers -/

section RingHelpers

variable {n : Nat} [NeZero n]

theorem prev_advance_comm (i : Fin n) (k : Nat) :
    prev (advance i k) = advance (prev i) k := by
  rw [prev, prev, advance_add, advance_add, Nat.add_comm]

theorem advance_prev_one (i : Fin n) : advance (prev i) 1 = i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [prev, advance_add, show n - 1 + 1 = n by omega, advance_lap]

theorem advance_prev_succ (i : Fin n) (k : Nat) :
    advance (prev i) (k + 1) = advance i k := by
  rw [show k + 1 = 1 + k by omega, ← advance_add, advance_prev_one]

def retreat (i : Fin n) : Nat → Fin n
  | 0 => i
  | a + 1 => prev (retreat i a)

theorem retreat_prev (i : Fin n) (a : Nat) :
    retreat (prev i) a = prev (retreat i a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [retreat, ih]

theorem retreat_advance_comm (i : Fin n) (k a : Nat) :
    retreat (advance i k) a = advance (retreat i a) k := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [retreat, ih, prev_advance_comm]

/-- Position at index `u` in the cyclic window `[-a, b]` around `i` (offset `u - a`). -/
def windowPos (i : Fin n) (a u : Nat) : Fin n :=
  advance (retreat i a) u

theorem windowPos_self (i : Fin n) (a : Nat) : windowPos i a a = i := by
  induction a with
  | zero => simp [windowPos, retreat]
  | succ a ih =>
    unfold windowPos
    simp only [retreat]
    rw [advance_prev_succ]
    exact ih

theorem windowPos_step_a (i : Fin n) (a u : Nat) :
    windowPos i (a + 1) (u + 1) = windowPos i a u := by
  unfold windowPos
  simp only [retreat]
  exact advance_prev_succ (retreat i a) u

theorem windowPos_add_a (i : Fin n) (a d u : Nat) :
    windowPos i (a + d) (u + d) = windowPos i a u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, windowPos_step_a, ih]

theorem windowPos_prev (i : Fin n) (a u : Nat) :
    windowPos (prev i) a u = windowPos i (a + 1) u := by
  unfold windowPos
  rw [retreat_prev]
  rfl

theorem windowPos_next (i : Fin n) (a u : Nat) :
    windowPos (advance i 1) a u = windowPos i a (u + 1) := by
  unfold windowPos
  rw [retreat_advance_comm, advance_add, Nat.add_comm 1 u]

theorem windowPos_shift (i : Fin n) (k a u : Nat) :
    windowPos (advance i k) a u = advance (windowPos i a u) k := by
  unfold windowPos
  rw [retreat_advance_comm, advance_add, advance_add, Nat.add_comm k u]

end RingHelpers

/-! ### List Utilities and Comparison-Only Protocol Model -/

def rangeMap {α : Type u} : Nat → (Nat → α) → List α
  | 0, _ => []
  | k + 1, f => f k :: rangeMap k f

theorem mem_rangeMap {α : Type u} {len : Nat} {f : Nat → α} {x : α} :
    x ∈ rangeMap len f ↔ ∃ u, u < len ∧ f u = x := by
  induction len with
  | zero =>
    simp only [rangeMap]
    constructor
    · intro h; cases h
    · rintro ⟨u, hu, _⟩; omega
  | succ k ih =>
    simp only [rangeMap]
    constructor
    · intro h
      cases h with
      | head => exact ⟨k, by omega, rfl⟩
      | tail _ h' =>
        obtain ⟨u, hu, rfl⟩ := ih.mp h'
        exact ⟨u, by omega, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases huk : u < k
      · exact List.Mem.tail _ (ih.mpr ⟨u, huk, rfl⟩)
      · have : u = k := by omega
        subst this
        exact List.Mem.head _

theorem list_map_eq_of_id {α : Type u} (f : α → α) (l : List α)
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem eq_of_mem_of_list_map_eq {α : Type u} {f : α → α} {l : List α}
    (h : l.map f = l) : ∀ x ∈ l, f x = x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [List.map] at h
    injection h with hhead htail
    intro x hx
    cases hx with
    | head => exact hhead
    | tail _ hx' => exact ih htail x hx'

/-- Arbitrary structured data split into control skeleton `ctrl` and carried IDs `ids`. -/
structure TaggedData (C : Type u) where
  ctrl : C
  ids : List Nat

abbrev LocalState (S : Type u) := TaggedData S
abbrev Message (M : Type v) := TaggedData M

def TaggedData.mapIds {C : Type u} (ρ : Nat → Nat) (x : TaggedData C) : TaggedData C :=
  { ctrl := x.ctrl, ids := x.ids.map ρ }

def mapOptMsg {M : Type v} (ρ : Nat → Nat) : Option (Message M) → Option (Message M)
  | none => none
  | some m => some (m.mapIds ρ)

def optMsgIds {M : Type v} : Option (Message M) → List Nat
  | none => []
  | some m => m.ids

theorem mapOptMsg_isSome {M : Type v} (ρ : Nat → Nat) (o : Option (Message M)) :
    (mapOptMsg ρ o).isSome = o.isSome := by
  cases o <;> rfl

/-- Total renaming `ρ : Nat → Nat` preserves all order comparisons on a finite support. -/
def OrderPreservingOn (supp : List Nat) (ρ : Nat → Nat) : Prop :=
  ∀ x ∈ supp, ∀ y ∈ supp, (x < y ↔ ρ x < ρ y)

theorem OrderPreservingOn.mono {s₁ s₂ : List Nat} {ρ : Nat → Nat}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) (h : OrderPreservingOn s₂ ρ) :
    OrderPreservingOn s₁ ρ :=
  fun x hx y hy => h x (hsub x hx) y (hsub y hy)

/-- Deterministic comparison-only synchronous bidirectional ring protocol.
Rules are uniform across positions and may depend on ring size `n`, round `t`,
the process's own ID, local state, and both directed inbox slots (including silence). -/
structure Protocol (S : Type u) (M : Type v) where
  init : (n : Nat) → (selfId : Nat) → LocalState S
  sendRight : (n : Nat) → (t : Nat) → (selfId : Nat) → LocalState S → Option (Message M)
  sendLeft : (n : Nat) → (t : Nat) → (selfId : Nat) → LocalState S → Option (Message M)
  step : (n : Nat) → (t : Nat) → (selfId : Nat) → LocalState S →
      (fromLeft : Option (Message M)) → (fromRight : Option (Message M)) → LocalState S
  elected : (n : Nat) → (t : Nat) → (selfId : Nat) → LocalState S → Bool
  init_equiv : ∀ n id ρ,
      OrderPreservingOn [id] ρ →
      init n (ρ id) = (init n id).mapIds ρ
  sendRight_equiv : ∀ n t id st ρ,
      OrderPreservingOn (id :: st.ids) ρ →
      sendRight n t (ρ id) (st.mapIds ρ) = mapOptMsg ρ (sendRight n t id st)
  sendLeft_equiv : ∀ n t id st ρ,
      OrderPreservingOn (id :: st.ids) ρ →
      sendLeft n t (ρ id) (st.mapIds ρ) = mapOptMsg ρ (sendLeft n t id st)
  step_equiv : ∀ n t id st inL inR ρ,
      OrderPreservingOn (id :: (st.ids ++ (optMsgIds inL ++ optMsgIds inR))) ρ →
      step n t (ρ id) (st.mapIds ρ) (mapOptMsg ρ inL) (mapOptMsg ρ inR) =
        (step n t id st inL inR).mapIds ρ
  elected_equiv : ∀ n t id st ρ,
      OrderPreservingOn (id :: st.ids) ρ →
      elected n t (ρ id) (st.mapIds ρ) = elected n t id st

/-- Identity on `supp`, incrementing every ID outside `supp`. -/
def bumpOutside (supp : List Nat) (z : Nat) : Nat :=
  if z ∈ supp then z else z + 1

theorem bumpOutside_eq_self {supp : List Nat} {x : Nat} (hx : x ∈ supp) :
    bumpOutside supp x = x := by
  unfold bumpOutside
  exact ite_eq_left hx

theorem mem_of_bumpOutside_eq_self {supp : List Nat} {x : Nat}
    (h : bumpOutside supp x = x) : x ∈ supp := by
  by_cases hx : x ∈ supp
  · exact hx
  · unfold bumpOutside at h
    rw [ite_eq_right hx] at h
    omega

theorem bumpOutside_orderPreserving (supp : List Nat) :
    OrderPreservingOn supp (bumpOutside supp) := by
  intro x hx y hy
  rw [bumpOutside_eq_self hx, bumpOutside_eq_self hy]

theorem mapIds_bumpOutside {C : Type u} {supp : List Nat} (d : TaggedData C)
    (h : ∀ x ∈ d.ids, x ∈ supp) : d.mapIds (bumpOutside supp) = d := by
  cases d with
  | mk ctrl ids =>
    unfold TaggedData.mapIds
    congr 1
    exact list_map_eq_of_id (bumpOutside supp) ids (fun x hx => bumpOutside_eq_self (h x hx))

theorem mapOptMsg_bumpOutside {M : Type v} {supp : List Nat} (o : Option (Message M))
    (h : ∀ x ∈ optMsgIds o, x ∈ supp) : mapOptMsg (bumpOutside supp) o = o := by
  cases o with
  | none => rfl
  | some m =>
    exact congrArg some (mapIds_bumpOutside m h)

/-- Derived support property: `init` can carry only the process's own ID. -/
theorem init_ids_subset {S : Type u} {M : Type v} (P : Protocol S M) (n id : Nat) :
    ∀ x ∈ (P.init n id).ids, x = id := by
  let supp := [id]
  let ρ := bumpOutside supp
  have hid : ρ id = id := bumpOutside_eq_self (List.Mem.head _)
  have heq : P.init n id = (P.init n id).mapIds ρ := by
    have h := P.init_equiv n id ρ (bumpOutside_orderPreserving supp)
    rw [hid] at h
    exact h
  have hids : (P.init n id).ids.map ρ = (P.init n id).ids :=
    (congrArg TaggedData.ids heq).symm
  intro x hx
  have hρx : ρ x = x := eq_of_mem_of_list_map_eq hids x hx
  have hmem : x ∈ supp := mem_of_bumpOutside_eq_self hρx
  exact List.mem_singleton.mp hmem

/-- Derived support property: `sendRight` can carry only IDs from `selfId` and state. -/
theorem sendRight_ids_subset {S : Type u} {M : Type v} (P : Protocol S M)
    (n t id : Nat) (st : LocalState S) {m : Message M}
    (hm : P.sendRight n t id st = some m) :
    ∀ x ∈ m.ids, x ∈ id :: st.ids := by
  let supp := id :: st.ids
  let ρ := bumpOutside supp
  have hid : ρ id = id := bumpOutside_eq_self (List.Mem.head _)
  have hst : st.mapIds ρ = st :=
    mapIds_bumpOutside st (fun x hx => List.Mem.tail _ hx)
  have heq := P.sendRight_equiv n t id st ρ (bumpOutside_orderPreserving supp)
  rw [hid, hst, hm] at heq
  unfold mapOptMsg at heq
  injection heq with hmeq
  have hids : m.ids.map ρ = m.ids := (congrArg TaggedData.ids hmeq).symm
  intro x hx
  exact mem_of_bumpOutside_eq_self (eq_of_mem_of_list_map_eq hids x hx)

/-- Derived support property: `sendLeft` can carry only IDs from `selfId` and state. -/
theorem sendLeft_ids_subset {S : Type u} {M : Type v} (P : Protocol S M)
    (n t id : Nat) (st : LocalState S) {m : Message M}
    (hm : P.sendLeft n t id st = some m) :
    ∀ x ∈ m.ids, x ∈ id :: st.ids := by
  let supp := id :: st.ids
  let ρ := bumpOutside supp
  have hid : ρ id = id := bumpOutside_eq_self (List.Mem.head _)
  have hst : st.mapIds ρ = st :=
    mapIds_bumpOutside st (fun x hx => List.Mem.tail _ hx)
  have heq := P.sendLeft_equiv n t id st ρ (bumpOutside_orderPreserving supp)
  rw [hid, hst, hm] at heq
  unfold mapOptMsg at heq
  injection heq with hmeq
  have hids : m.ids.map ρ = m.ids := (congrArg TaggedData.ids hmeq).symm
  intro x hx
  exact mem_of_bumpOutside_eq_self (eq_of_mem_of_list_map_eq hids x hx)

/-- Derived support property: `step` can carry only IDs from its inputs. -/
theorem step_ids_subset {S : Type u} {M : Type v} (P : Protocol S M)
    (n t id : Nat) (st : LocalState S) (inL inR : Option (Message M)) :
    ∀ x ∈ (P.step n t id st inL inR).ids,
      x ∈ id :: (st.ids ++ (optMsgIds inL ++ optMsgIds inR)) := by
  let supp := id :: (st.ids ++ (optMsgIds inL ++ optMsgIds inR))
  let ρ := bumpOutside supp
  have hid : ρ id = id := bumpOutside_eq_self (List.Mem.head _)
  have hst : st.mapIds ρ = st :=
    mapIds_bumpOutside st (fun x hx =>
      List.Mem.tail _ (List.mem_append.mpr (Or.inl hx)))
  have hinL : mapOptMsg ρ inL = inL :=
    mapOptMsg_bumpOutside inL (fun x hx =>
      List.Mem.tail _ (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hx)))))
  have hinR : mapOptMsg ρ inR = inR :=
    mapOptMsg_bumpOutside inR (fun x hx =>
      List.Mem.tail _ (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hx)))))
  have heq := P.step_equiv n t id st inL inR ρ (bumpOutside_orderPreserving supp)
  rw [hid, hst, hinL, hinR] at heq
  have hids : (P.step n t id st inL inR).ids.map ρ = (P.step n t id st inL inR).ids :=
    (congrArg TaggedData.ids heq).symm
  intro x hx
  exact mem_of_bumpOutside_eq_self (eq_of_mem_of_list_map_eq hids x hx)

/-! ### Actual Synchronous Execution and Window Symmetry -/

section Execution

variable {S : Type u} {M : Type v} {n : Nat} [NeZero n]

/-- Actual synchronous execution defined recursively from the local operations.
Right-port sends from `prev i` arrive in `i`'s left inbox; left-port sends from
`advance i 1` arrive in `i`'s right inbox (kept distinct even at `n = 2`). -/
def stateAt (P : Protocol S M) (idOf : Fin n → Nat) : Nat → Fin n → LocalState S
  | 0, i => P.init n (idOf i)
  | t + 1, i =>
      let st := stateAt P idOf t i
      let inL := P.sendRight n t (idOf (prev i)) (stateAt P idOf t (prev i))
      let inR := P.sendLeft n t (idOf (advance i 1)) (stateAt P idOf t (advance i 1))
      P.step n t (idOf i) st inL inR

def sentRight (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) (i : Fin n) : Option (Message M) :=
  P.sendRight n t (idOf i) (stateAt P idOf t i)

def sentLeft (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) (i : Fin n) : Option (Message M) :=
  P.sendLeft n t (idOf i) (stateAt P idOf t i)

def electedAt (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) (i : Fin n) : Bool :=
  P.elected n t (idOf i) (stateAt P idOf t i)

theorem stateAt_succ (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) (i : Fin n) :
    stateAt P idOf (t + 1) i =
      P.step n t (idOf i) (stateAt P idOf t i)
        (sentRight P idOf t (prev i)) (sentLeft P idOf t (advance i 1)) :=
  rfl

/-- Number of actual right-port sends in round `t`. -/
def countRight (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) : Nat :=
  sumFin (fun i : Fin n => if (sentRight P idOf t i).isSome then 1 else 0)

/-- Number of actual left-port sends in round `t`. -/
def countLeft (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) : Nat :=
  sumFin (fun i : Fin n => if (sentLeft P idOf t i).isSome then 1 else 0)

/-- Total actual sends in round `t` (both directed port occurrences counted separately). -/
def roundSends (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) : Nat :=
  countRight P idOf t + countLeft P idOf t

/-- Total actual sends in rounds `0, ..., T - 1` before boundary `T`. -/
def totalSends (P : Protocol S M) (idOf : Fin n → Nat) (T : Nat) : Nat :=
  sumNat T (roundSends P idOf)

/-- Exactly one process is elected at boundary `T` (with no restriction on its ID). -/
def UniqueElected (P : Protocol S M) (idOf : Fin n → Nat) (T : Nat) : Prop :=
  ∃ i : Fin n, electedAt P idOf T i = true ∧ ∀ j : Fin n, electedAt P idOf T j = true → j = i

/-- Number of earlier rounds `< t` with any right-port transmission. -/
def activeRightCount (P : Protocol S M) (idOf : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => activeRightCount P idOf t + if 0 < countRight P idOf t then 1 else 0

/-- Number of earlier rounds `< t` with any left-port transmission. -/
def activeLeftCount (P : Protocol S M) (idOf : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => activeLeftCount P idOf t + if 0 < countLeft P idOf t then 1 else 0

/-- Combined directional activity count `a + b` at boundary `t`. -/
def activityCount (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) : Nat :=
  activeRightCount P idOf t + activeLeftCount P idOf t

theorem sentRight_eq_none_of_countRight_eq_zero (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat)
    (h : countRight P idOf t = 0) (i : Fin n) : sentRight P idOf t i = none := by
  have hi := (sumFin_eq_zero_iff _).mp h i
  cases hsr : sentRight P idOf t i with
  | none => rfl
  | some m =>
    rw [hsr] at hi
    simp at hi

theorem sentLeft_eq_none_of_countLeft_eq_zero (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat)
    (h : countLeft P idOf t = 0) (i : Fin n) : sentLeft P idOf t i = none := by
  have hi := (sumFin_eq_zero_iff _).mp h i
  cases hsl : sentLeft P idOf t i with
  | none => rfl
  | some m =>
    rw [hsl] at hi
    simp at hi

theorem countRight_pos_of_some (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) (i : Fin n)
    {m : Message M} (h : sentRight P idOf t i = some m) : 0 < countRight P idOf t := by
  apply (sumFin_pos_iff _).mpr
  refine ⟨i, ?_⟩
  rw [h]
  simp

theorem countLeft_pos_of_some (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat) (i : Fin n)
    {m : Message M} (h : sentLeft P idOf t i = some m) : 0 < countLeft P idOf t := by
  apply (sumFin_pos_iff _).mpr
  refine ⟨i, ?_⟩
  rw [h]
  simp

theorem exists_sentRight_of_countRight_pos (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat)
    (h : 0 < countRight P idOf t) : ∃ i : Fin n, (sentRight P idOf t i).isSome = true := by
  obtain ⟨i, hi⟩ := (sumFin_pos_iff _).mp h
  refine ⟨i, ?_⟩
  cases hsr : sentRight P idOf t i with
  | none =>
    rw [hsr] at hi
    simp at hi
  | some m => rfl

theorem exists_sentLeft_of_countLeft_pos (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat)
    (h : 0 < countLeft P idOf t) : ∃ i : Fin n, (sentLeft P idOf t i).isSome = true := by
  obtain ⟨i, hi⟩ := (sumFin_pos_iff _).mp h
  refine ⟨i, ?_⟩
  cases hsl : sentLeft P idOf t i with
  | none =>
    rw [hsl] at hi
    simp at hi
  | some m => rfl

/-- List of IDs in the cyclic window `[-a, b]` around `i`. -/
def windowIds (idOf : Fin n → Nat) (i : Fin n) (a b : Nat) : List Nat :=
  rangeMap (a + b + 1) (fun u => idOf (windowPos i a u))

theorem mem_windowIds {idOf : Fin n → Nat} {i : Fin n} {a b x : Nat} :
    x ∈ windowIds idOf i a b ↔ ∃ u, u < a + b + 1 ∧ idOf (windowPos i a u) = x :=
  mem_rangeMap

theorem self_mem_windowIds (idOf : Fin n → Nat) (i : Fin n) (a b : Nat) :
    idOf i ∈ windowIds idOf i a b :=
  mem_windowIds.mpr ⟨a, by omega, by rw [windowPos_self]⟩

theorem windowIds_mono {idOf : Fin n → Nat} {i : Fin n} {a b a' b' x : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hx : x ∈ windowIds idOf i a b) :
    x ∈ windowIds idOf i a' b' := by
  obtain ⟨u, hu, rfl⟩ := mem_windowIds.mp hx
  let d := a' - a
  have hda : a' = a + d := by omega
  refine mem_windowIds.mpr ⟨u + d, by omega, ?_⟩
  rw [hda, windowPos_add_a]

theorem windowIds_prev_subset {idOf : Fin n → Nat} {i : Fin n} {a b b' x : Nat}
    (hb : b ≤ b') (hx : x ∈ windowIds idOf (prev i) a b) :
    x ∈ windowIds idOf i (a + 1) b' := by
  obtain ⟨u, hu, rfl⟩ := mem_windowIds.mp hx
  refine mem_windowIds.mpr ⟨u, by omega, ?_⟩
  rw [windowPos_prev]

theorem windowIds_next_subset {idOf : Fin n → Nat} {i : Fin n} {a a' b x : Nat}
    (ha : a ≤ a') (hx : x ∈ windowIds idOf (advance i 1) a b) :
    x ∈ windowIds idOf i a' (b + 1) := by
  obtain ⟨u, hu, rfl⟩ := mem_windowIds.mp hx
  let d := a' - a
  have hda : a' = a + d := by omega
  refine mem_windowIds.mpr ⟨u + 1 + d, by omega, ?_⟩
  rw [hda, windowPos_add_a, windowPos_next]

/-- Every ID stored in process `i`'s state at boundary `t` comes from its relevant window `[-a, b]`. -/
theorem stateAt_ids_in_window (P : Protocol S M) (idOf : Fin n → Nat) :
    ∀ t (i : Fin n) x, x ∈ (stateAt P idOf t i).ids →
      x ∈ windowIds idOf i (activeRightCount P idOf t) (activeLeftCount P idOf t) := by
  intro t
  induction t with
  | zero =>
    intro i x hx
    have hxeq : x = idOf i := init_ids_subset P n (idOf i) x hx
    subst hxeq
    exact self_mem_windowIds idOf i 0 0
  | succ t ih =>
    intro i x hx
    rw [stateAt_succ] at hx
    have hmem := step_ids_subset P n t (idOf i) (stateAt P idOf t i)
      (sentRight P idOf t (prev i)) (sentLeft P idOf t (advance i 1)) x hx
    let a := activeRightCount P idOf t
    let b := activeLeftCount P idOf t
    let a' := activeRightCount P idOf (t + 1)
    let b' := activeLeftCount P idOf (t + 1)
    have ha : a ≤ a' := by
      dsimp only [a, a', activeRightCount]
      split <;> omega
    have hb : b ≤ b' := by
      dsimp only [b, b', activeLeftCount]
      split <;> omega
    change x ∈ windowIds idOf i a' b'
    cases hmem with
    | head =>
      exact self_mem_windowIds idOf i a' b'
    | tail _ hrest =>
      rcases List.mem_append.mp hrest with hst | hmsgs
      · exact windowIds_mono ha hb (ih i x hst)
      · rcases List.mem_append.mp hmsgs with hinL | hinR
        · cases hsr : sentRight P idOf t (prev i) with
          | none =>
            rw [hsr] at hinL
            cases hinL
          | some m =>
            rw [hsr] at hinL
            have hpos : 0 < countRight P idOf t := countRight_pos_of_some P idOf t (prev i) hsr
            have ha' : a' = a + 1 := by
              dsimp only [a, a', activeRightCount]
              rw [ite_eq_left hpos]
            rw [ha']
            have hsub := sendRight_ids_subset P n t (idOf (prev i)) (stateAt P idOf t (prev i)) hsr x hinL
            cases hsub with
            | head =>
              exact windowIds_prev_subset hb (self_mem_windowIds idOf (prev i) a b)
            | tail _ hprev =>
              exact windowIds_prev_subset hb (ih (prev i) x hprev)
        · cases hsl : sentLeft P idOf t (advance i 1) with
          | none =>
            rw [hsl] at hinR
            cases hinR
          | some m =>
            rw [hsl] at hinR
            have hpos : 0 < countLeft P idOf t := countLeft_pos_of_some P idOf t (advance i 1) hsl
            have hb' : b' = b + 1 := by
              dsimp only [b, b', activeLeftCount]
              rw [ite_eq_left hpos]
            rw [hb']
            have hsub := sendLeft_ids_subset P n t (idOf (advance i 1)) (stateAt P idOf t (advance i 1)) hsl x hinR
            cases hsub with
            | head =>
              exact windowIds_next_subset ha (self_mem_windowIds idOf (advance i 1) a b)
            | tail _ hnext =>
              exact windowIds_next_subset ha (ih (advance i 1) x hnext)

/-- Derived run symmetry: any order-preserving renaming mapping the relevant window at `i`
to the relevant window at `j` maps process `i`'s local state to process `j`'s local state. -/
theorem stateAt_window_equiv (P : Protocol S M) (idOf : Fin n → Nat) :
    ∀ t (i j : Fin n) (ρ : Nat → Nat),
      (∀ u < activeRightCount P idOf t + activeLeftCount P idOf t + 1,
        ρ (idOf (windowPos i (activeRightCount P idOf t) u)) =
          idOf (windowPos j (activeRightCount P idOf t) u)) →
      OrderPreservingOn (windowIds idOf i (activeRightCount P idOf t) (activeLeftCount P idOf t)) ρ →
      stateAt P idOf t j = (stateAt P idOf t i).mapIds ρ := by
  intro t
  induction t with
  | zero =>
    intro i j ρ hmap hop
    have hij : ρ (idOf i) = idOf j := by
      have h0 := hmap 0 (by simp [activeRightCount, activeLeftCount])
      change ρ (idOf (windowPos i 0 0)) = idOf (windowPos j 0 0) at h0
      rw [windowPos_self, windowPos_self] at h0
      exact h0
    have hop0 : OrderPreservingOn [idOf i] ρ := by
      apply hop.mono
      intro x hx
      cases hx with
      | head => exact self_mem_windowIds idOf i 0 0
      | tail _ hnil => cases hnil
    simp only [stateAt]
    rw [← hij]
    exact P.init_equiv n (idOf i) ρ hop0
  | succ t ih =>
    intro i j ρ hmap' hop'
    let a := activeRightCount P idOf t
    let b := activeLeftCount P idOf t
    let a' := activeRightCount P idOf (t + 1)
    let b' := activeLeftCount P idOf (t + 1)
    have ha : a ≤ a' := by
      dsimp only [a, a', activeRightCount]; split <;> omega
    have hb : b ≤ b' := by
      dsimp only [b, b', activeLeftCount]; split <;> omega
    let d := a' - a
    have hda : a' = a + d := by omega
    have hij : ρ (idOf i) = idOf j := by
      have h := hmap' a' (by change a' < a' + b' + 1; omega)
      change ρ (idOf (windowPos i a' a')) = idOf (windowPos j a' a') at h
      rw [windowPos_self, windowPos_self] at h
      exact h
    have hmap_self : ∀ u < a + b + 1,
        ρ (idOf (windowPos i a u)) = idOf (windowPos j a u) := by
      intro u hu
      have h := hmap' (u + d) (by change u + d < a' + b' + 1; omega)
      change ρ (idOf (windowPos i a' (u + d))) = idOf (windowPos j a' (u + d)) at h
      rw [hda, windowPos_add_a, windowPos_add_a] at h
      exact h
    have hop_self : OrderPreservingOn (windowIds idOf i a b) ρ :=
      hop'.mono (fun x hx => windowIds_mono ha hb hx)
    have hst : stateAt P idOf t j = (stateAt P idOf t i).mapIds ρ :=
      ih i j ρ hmap_self hop_self
    have hinL : sentRight P idOf t (prev j) = mapOptMsg ρ (sentRight P idOf t (prev i)) := by
      by_cases hpos : 0 < countRight P idOf t
      · have ha' : a' = a + 1 := by
          dsimp only [a, a', activeRightCount]; rw [ite_eq_left hpos]
        have hmap_prev : ∀ u < a + b + 1,
            ρ (idOf (windowPos (prev i) a u)) = idOf (windowPos (prev j) a u) := by
          intro u hu
          have h := hmap' u (by change u < a' + b' + 1; omega)
          change ρ (idOf (windowPos i a' u)) = idOf (windowPos j a' u) at h
          rw [ha', ← windowPos_prev, ← windowPos_prev] at h
          exact h
        have hop_prev : OrderPreservingOn (windowIds idOf (prev i) a b) ρ := by
          apply hop'.mono
          intro x hx
          change x ∈ windowIds idOf i a' b'
          rw [ha']
          exact windowIds_prev_subset hb hx
        have hst_prev : stateAt P idOf t (prev j) = (stateAt P idOf t (prev i)).mapIds ρ :=
          ih (prev i) (prev j) ρ hmap_prev hop_prev
        have hid_prev : ρ (idOf (prev i)) = idOf (prev j) := by
          have h := hmap_prev a (by omega)
          rw [windowPos_self, windowPos_self] at h
          exact h
        have hop_sr : OrderPreservingOn (idOf (prev i) :: (stateAt P idOf t (prev i)).ids) ρ := by
          apply hop_prev.mono
          intro x hx
          cases hx with
          | head => exact self_mem_windowIds idOf (prev i) a b
          | tail _ hx' => exact stateAt_ids_in_window P idOf t (prev i) x hx'
        unfold sentRight
        rw [← hid_prev, hst_prev]
        exact P.sendRight_equiv n t (idOf (prev i)) (stateAt P idOf t (prev i)) ρ hop_sr
      · have hzero : countRight P idOf t = 0 := by omega
        rw [sentRight_eq_none_of_countRight_eq_zero P idOf t hzero (prev j),
            sentRight_eq_none_of_countRight_eq_zero P idOf t hzero (prev i)]
        rfl
    have hinR : sentLeft P idOf t (advance j 1) = mapOptMsg ρ (sentLeft P idOf t (advance i 1)) := by
      by_cases hpos : 0 < countLeft P idOf t
      · have hb' : b' = b + 1 := by
          dsimp only [b, b', activeLeftCount]; rw [ite_eq_left hpos]
        have hmap_next : ∀ u < a + b + 1,
            ρ (idOf (windowPos (advance i 1) a u)) = idOf (windowPos (advance j 1) a u) := by
          intro u hu
          have h := hmap' (u + 1 + d) (by change u + 1 + d < a' + b' + 1; omega)
          change ρ (idOf (windowPos i a' (u + 1 + d))) =
            idOf (windowPos j a' (u + 1 + d)) at h
          rw [hda, windowPos_add_a, windowPos_add_a, ← windowPos_next, ← windowPos_next] at h
          exact h
        have hop_next : OrderPreservingOn (windowIds idOf (advance i 1) a b) ρ := by
          apply hop'.mono
          intro x hx
          change x ∈ windowIds idOf i a' b'
          rw [hb']
          exact windowIds_next_subset ha hx
        have hst_next : stateAt P idOf t (advance j 1) = (stateAt P idOf t (advance i 1)).mapIds ρ :=
          ih (advance i 1) (advance j 1) ρ hmap_next hop_next
        have hid_next : ρ (idOf (advance i 1)) = idOf (advance j 1) := by
          have h := hmap_next a (by omega)
          rw [windowPos_self, windowPos_self] at h
          exact h
        have hop_sl : OrderPreservingOn (idOf (advance i 1) :: (stateAt P idOf t (advance i 1)).ids) ρ := by
          apply hop_next.mono
          intro x hx
          cases hx with
          | head => exact self_mem_windowIds idOf (advance i 1) a b
          | tail _ hx' => exact stateAt_ids_in_window P idOf t (advance i 1) x hx'
        unfold sentLeft
        rw [← hid_next, hst_next]
        exact P.sendLeft_equiv n t (idOf (advance i 1)) (stateAt P idOf t (advance i 1)) ρ hop_sl
      · have hzero : countLeft P idOf t = 0 := by omega
        rw [sentLeft_eq_none_of_countLeft_eq_zero P idOf t hzero (advance j 1),
            sentLeft_eq_none_of_countLeft_eq_zero P idOf t hzero (advance i 1)]
        rfl
    have hop_step : OrderPreservingOn
        (idOf i :: ((stateAt P idOf t i).ids ++
          (optMsgIds (sentRight P idOf t (prev i)) ++
            optMsgIds (sentLeft P idOf t (advance i 1))))) ρ := by
      apply hop'.mono
      intro x hx
      change x ∈ windowIds idOf i a' b'
      cases hx with
      | head => exact self_mem_windowIds idOf i a' b'
      | tail _ hrest =>
        rcases List.mem_append.mp hrest with hst_x | hmsgs
        · exact windowIds_mono ha hb (stateAt_ids_in_window P idOf t i x hst_x)
        · rcases List.mem_append.mp hmsgs with hinL_x | hinR_x
          · cases hsr : sentRight P idOf t (prev i) with
            | none => rw [hsr] at hinL_x; cases hinL_x
            | some m =>
              rw [hsr] at hinL_x
              have hpos : 0 < countRight P idOf t := countRight_pos_of_some P idOf t (prev i) hsr
              have ha' : a' = a + 1 := by dsimp only [a, a', activeRightCount]; rw [ite_eq_left hpos]
              rw [ha']
              have hsub := sendRight_ids_subset P n t (idOf (prev i)) (stateAt P idOf t (prev i)) hsr x hinL_x
              cases hsub with
              | head => exact windowIds_prev_subset hb (self_mem_windowIds idOf (prev i) a b)
              | tail _ hprev => exact windowIds_prev_subset hb (stateAt_ids_in_window P idOf t (prev i) x hprev)
          · cases hsl : sentLeft P idOf t (advance i 1) with
            | none => rw [hsl] at hinR_x; cases hinR_x
            | some m =>
              rw [hsl] at hinR_x
              have hpos : 0 < countLeft P idOf t := countLeft_pos_of_some P idOf t (advance i 1) hsl
              have hb' : b' = b + 1 := by dsimp only [b, b', activeLeftCount]; rw [ite_eq_left hpos]
              rw [hb']
              have hsub := sendLeft_ids_subset P n t (idOf (advance i 1)) (stateAt P idOf t (advance i 1)) hsl x hinR_x
              cases hsub with
              | head => exact windowIds_next_subset ha (self_mem_windowIds idOf (advance i 1) a b)
              | tail _ hnext => exact windowIds_next_subset ha (stateAt_ids_in_window P idOf t (advance i 1) x hnext)
    rw [stateAt_succ, stateAt_succ, ← hij, hst, hinL, hinR]
    exact P.step_equiv n t (idOf i) (stateAt P idOf t i)
      (sentRight P idOf t (prev i)) (sentLeft P idOf t (advance i 1)) ρ hop_step

theorem electedAt_window_equiv (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat)
    (i j : Fin n) (ρ : Nat → Nat)
    (hmap : ∀ u < activeRightCount P idOf t + activeLeftCount P idOf t + 1,
      ρ (idOf (windowPos i (activeRightCount P idOf t) u)) =
        idOf (windowPos j (activeRightCount P idOf t) u))
    (hop : OrderPreservingOn (windowIds idOf i (activeRightCount P idOf t) (activeLeftCount P idOf t)) ρ) :
    electedAt P idOf t j = electedAt P idOf t i := by
  let a := activeRightCount P idOf t
  let b := activeLeftCount P idOf t
  have hst := stateAt_window_equiv P idOf t i j ρ hmap hop
  have hij : ρ (idOf i) = idOf j := by
    have h := hmap a (by change a < a + b + 1; omega)
    change ρ (idOf (windowPos i a a)) = idOf (windowPos j a a) at h
    rw [windowPos_self, windowPos_self] at h
    exact h
  have hop_st : OrderPreservingOn (idOf i :: (stateAt P idOf t i).ids) ρ := by
    apply hop.mono
    intro x hx
    cases hx with
    | head => exact self_mem_windowIds idOf i a b
    | tail _ hx' => exact stateAt_ids_in_window P idOf t i x hx'
  unfold electedAt
  rw [← hij, hst]
  exact P.elected_equiv n t (idOf i) (stateAt P idOf t i) ρ hop_st

theorem sentRight_isSome_window_equiv (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat)
    (i j : Fin n) (ρ : Nat → Nat)
    (hmap : ∀ u < activeRightCount P idOf t + activeLeftCount P idOf t + 1,
      ρ (idOf (windowPos i (activeRightCount P idOf t) u)) =
        idOf (windowPos j (activeRightCount P idOf t) u))
    (hop : OrderPreservingOn (windowIds idOf i (activeRightCount P idOf t) (activeLeftCount P idOf t)) ρ) :
    (sentRight P idOf t j).isSome = (sentRight P idOf t i).isSome := by
  let a := activeRightCount P idOf t
  let b := activeLeftCount P idOf t
  have hst := stateAt_window_equiv P idOf t i j ρ hmap hop
  have hij : ρ (idOf i) = idOf j := by
    have h := hmap a (by change a < a + b + 1; omega)
    change ρ (idOf (windowPos i a a)) = idOf (windowPos j a a) at h
    rw [windowPos_self, windowPos_self] at h
    exact h
  have hop_st : OrderPreservingOn (idOf i :: (stateAt P idOf t i).ids) ρ := by
    apply hop.mono
    intro x hx
    cases hx with
    | head => exact self_mem_windowIds idOf i a b
    | tail _ hx' => exact stateAt_ids_in_window P idOf t i x hx'
  unfold sentRight
  rw [← hij, hst, P.sendRight_equiv n t (idOf i) (stateAt P idOf t i) ρ hop_st]
  exact mapOptMsg_isSome ρ _

theorem sentLeft_isSome_window_equiv (P : Protocol S M) (idOf : Fin n → Nat) (t : Nat)
    (i j : Fin n) (ρ : Nat → Nat)
    (hmap : ∀ u < activeRightCount P idOf t + activeLeftCount P idOf t + 1,
      ρ (idOf (windowPos i (activeRightCount P idOf t) u)) =
        idOf (windowPos j (activeRightCount P idOf t) u))
    (hop : OrderPreservingOn (windowIds idOf i (activeRightCount P idOf t) (activeLeftCount P idOf t)) ρ) :
    (sentLeft P idOf t j).isSome = (sentLeft P idOf t i).isSome := by
  let a := activeRightCount P idOf t
  let b := activeLeftCount P idOf t
  have hst := stateAt_window_equiv P idOf t i j ρ hmap hop
  have hij : ρ (idOf i) = idOf j := by
    have h := hmap a (by change a < a + b + 1; omega)
    change ρ (idOf (windowPos i a a)) = idOf (windowPos j a a) at h
    rw [windowPos_self, windowPos_self] at h
    exact h
  have hop_st : OrderPreservingOn (idOf i :: (stateAt P idOf t i).ids) ρ := by
    apply hop.mono
    intro x hx
    cases hx with
    | head => exact self_mem_windowIds idOf i a b
    | tail _ hx' => exact stateAt_ids_in_window P idOf t i x hx'
  unfold sentLeft
  rw [← hij, hst, P.sendLeft_equiv n t (idOf i) (stateAt P idOf t i) ρ hop_st]
  exact mapOptMsg_isSome ρ _

end Execution

/-- Total `Nat → Nat` extension of a finite window matching `f u ↦ g u` for `u < len`. -/
def matchMap (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | len + 1, x => if x = f len then g len else matchMap f g len x

theorem matchMap_apply {f g : Nat → Nat} {len : Nat}
    (hagree : ∀ u < len, ∀ v < len, f u = f v → g u = g v) :
    ∀ u < len, matchMap f g len (f u) = g u := by
  induction len with
  | zero => intro u hu; omega
  | succ len ih =>
    intro u hu
    unfold matchMap
    by_cases heq : f u = f len
    · rw [ite_eq_left heq]
      exact (hagree u hu len (by omega) heq).symm
    · rw [ite_eq_right heq]
      have hult : u < len := by
        by_cases h : u = len
        · subst h; exact False.elim (heq rfl)
        · omega
      exact ih (fun a ha b hb => hagree a (by omega) b (by omega)) u hult

theorem matchMap_orderPreserving {f g : Nat → Nat} {len : Nat}
    (hord : ∀ u < len, ∀ v < len, f u < f v ↔ g u < g v) :
    (∀ u < len, matchMap f g len (f u) = g u) ∧
    OrderPreservingOn (rangeMap len f) (matchMap f g len) := by
  have hagree : ∀ u < len, ∀ v < len, f u = f v → g u = g v := by
    intro u hu v hv heq
    have h1 : ¬(f u < f v) := by omega
    have h2 : ¬(f v < f u) := by omega
    have h1' : ¬(g u < g v) := fun h => h1 ((hord u hu v hv).mpr h)
    have h2' : ¬(g v < g u) := fun h => h2 ((hord v hv u hu).mpr h)
    omega
  have happ := matchMap_apply hagree
  refine ⟨happ, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := mem_rangeMap.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_rangeMap.mp hy
  rw [happ u hu, happ v hv]
  exact hord u hu v hv

/-! ### Bit-Reversal IDs and Window Comparison Invariance -/

/-- Width-`m` bit reversal defined recursively from the low bit. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => (x % 2) * 2 ^ m + bitRev m (x / 2)

theorem bitRev_lt (m x : Nat) : bitRev m x < 2 ^ m := by
  induction m generalizing x with
  | zero => simp [bitRev]
  | succ m ih =>
    simp only [bitRev]
    have h1 := ih (x / 2)
    have h2 : x % 2 < 2 := Nat.mod_lt x (by decide)
    rw [Nat.pow_succ]
    by_cases h0 : x % 2 = 0
    · rw [h0, Nat.zero_mul]; omega
    · have h1' : x % 2 = 1 := by omega
      rw [h1', Nat.one_mul]; omega

theorem div_mod_two_pow_succ (m x : Nat) :
    x / 2 ^ (m + 1) = (x / 2) / 2 ^ m ∧
    x % 2 ^ (m + 1) = 2 * ((x / 2) % 2 ^ m) + x % 2 := by
  have hp : 0 < 2 ^ m := two_pow_pos m
  have hp1 : 0 < 2 ^ (m + 1) := two_pow_pos (m + 1)
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
  have h2 : 2 ^ m * ((x / 2) / 2 ^ m) + (x / 2) % 2 ^ m = x / 2 := Nat.div_add_mod (x / 2) (2 ^ m)
  have h3 : 2 ^ (m + 1) * (x / 2 ^ (m + 1)) + x % 2 ^ (m + 1) = x := Nat.div_add_mod x (2 ^ (m + 1))
  have hr1 : x % 2 < 2 := Nat.mod_lt x (by decide)
  have hr2 : (x / 2) % 2 ^ m < 2 ^ m := Nat.mod_lt (x / 2) hp
  have hr3 : x % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt x hp1
  have hr4 : 2 * ((x / 2) % 2 ^ m) + x % 2 < 2 ^ (m + 1) := by omega
  have heq : 2 ^ (m + 1) * (x / 2 ^ (m + 1)) + x % 2 ^ (m + 1) =
      2 ^ (m + 1) * ((x / 2) / 2 ^ m) + (2 * ((x / 2) % 2 ^ m) + x % 2) := by
    calc
      2 ^ (m + 1) * (x / 2 ^ (m + 1)) + x % 2 ^ (m + 1) = x := h3
      _ = 2 * (x / 2) + x % 2 := h1.symm
      _ = 2 * (2 ^ m * ((x / 2) / 2 ^ m) + (x / 2) % 2 ^ m) + x % 2 := by rw [h2]
      _ = 2 * (2 ^ m * ((x / 2) / 2 ^ m)) + 2 * ((x / 2) % 2 ^ m) + x % 2 := by rw [Nat.mul_add]
      _ = (2 * 2 ^ m) * ((x / 2) / 2 ^ m) + (2 * ((x / 2) % 2 ^ m) + x % 2) := by
            rw [Nat.mul_assoc, Nat.add_assoc]
      _ = 2 ^ (m + 1) * ((x / 2) / 2 ^ m) + (2 * ((x / 2) % 2 ^ m) + x % 2) := by rw [← hpow]
  exact euclid_unique hr3 hr4 heq

theorem mod_two_pow_succ_div_mod_two (m x : Nat) :
    (x % 2 ^ (m + 1)) / 2 = (x / 2) % 2 ^ m ∧
    (x % 2 ^ (m + 1)) % 2 = x % 2 := by
  have hm := (div_mod_two_pow_succ m x).2
  have h1 : 2 * ((x % 2 ^ (m + 1)) / 2) + (x % 2 ^ (m + 1)) % 2 = x % 2 ^ (m + 1) :=
    Nat.div_add_mod (x % 2 ^ (m + 1)) 2
  have hr1 : (x % 2 ^ (m + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hr2 : x % 2 < 2 := Nat.mod_lt _ (by decide)
  exact euclid_unique hr1 hr2 (h1.trans hm)

theorem bitRev_mod (m x : Nat) : bitRev m (x % 2 ^ m) = bitRev m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [bitRev]
    have ⟨hdiv, hmod⟩ := mod_two_pow_succ_div_mod_two m x
    rw [hmod, hdiv, ih]

theorem bitRev_split (j d x : Nat) :
    bitRev (j + d) x = bitRev j x * 2 ^ d + bitRev d (x / 2 ^ j) := by
  induction j generalizing x with
  | zero =>
    simp [bitRev]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [bitRev]
    rw [ih (x / 2)]
    have hdiv : (x / 2) / 2 ^ j = x / 2 ^ (j + 1) := (div_mod_two_pow_succ j x).1.symm
    rw [hdiv, two_pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- High-prefix quotient lemma: the high `j` bits of `bitRev m x` are `bitRev j (x % 2 ^ j)`. -/
theorem bitRev_div_high {j m : Nat} (hjm : j ≤ m) (x : Nat) :
    bitRev m x / 2 ^ (m - j) = bitRev j (x % 2 ^ j) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
  rw [Nat.add_sub_cancel_left, bitRev_split]
  have hp : 0 < 2 ^ d := two_pow_pos d
  have hr1 : (bitRev j x * 2 ^ d + bitRev d (x / 2 ^ j)) % 2 ^ d < 2 ^ d := Nat.mod_lt _ hp
  have hr2 : bitRev d (x / 2 ^ j) < 2 ^ d := bitRev_lt d (x / 2 ^ j)
  have h1 : 2 ^ d * ((bitRev j x * 2 ^ d + bitRev d (x / 2 ^ j)) / 2 ^ d) +
      (bitRev j x * 2 ^ d + bitRev d (x / 2 ^ j)) % 2 ^ d =
      2 ^ d * bitRev j x + bitRev d (x / 2 ^ j) := by
    rw [Nat.div_add_mod, Nat.mul_comm (2 ^ d) (bitRev j x)]
  have hq := (euclid_unique hr1 hr2 h1).1
  rw [hq, bitRev_mod]

theorem bitRev_inj_mod (m x y : Nat) (h : bitRev m x = bitRev m y) :
    x % 2 ^ m = y % 2 ^ m := by
  induction m generalizing x y with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    simp only [bitRev] at h
    have hrx : bitRev m (x / 2) < 2 ^ m := bitRev_lt m (x / 2)
    have hry : bitRev m (y / 2) < 2 ^ m := bitRev_lt m (y / 2)
    have h' : 2 ^ m * (x % 2) + bitRev m (x / 2) = 2 ^ m * (y % 2) + bitRev m (y / 2) := by
      rw [Nat.mul_comm (2 ^ m) (x % 2), Nat.mul_comm (2 ^ m) (y % 2)]
      exact h
    have ⟨hmod2, hrec⟩ := euclid_unique hrx hry h'
    have hdiv := ih (x / 2) (y / 2) hrec
    rw [(div_mod_two_pow_succ m x).2, (div_mod_two_pow_succ m y).2, hdiv, hmod2]

theorem bitRev_lt_iff_of_ne {j m : Nat} (hjm : j ≤ m) {x y : Nat}
    (hne : bitRev j x ≠ bitRev j y) :
    bitRev m x < bitRev m y ↔ bitRev j x < bitRev j y := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
  rw [bitRev_split j d x, bitRev_split j d y]
  have hrx : bitRev d (x / 2 ^ j) < 2 ^ d := bitRev_lt d (x / 2 ^ j)
  have hry : bitRev d (y / 2 ^ j) < 2 ^ d := bitRev_lt d (y / 2 ^ j)
  constructor
  · intro hlt
    by_cases h : bitRev j x < bitRev j y
    · exact h
    · have hgt : bitRev j y + 1 ≤ bitRev j x := by omega
      have hmul : (bitRev j y + 1) * 2 ^ d ≤ bitRev j x * 2 ^ d :=
        Nat.mul_le_mul_right (2 ^ d) hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  · intro hlt
    have hle : bitRev j x + 1 ≤ bitRev j y := hlt
    have hmul : (bitRev j x + 1) * 2 ^ d ≤ bitRev j y * 2 ^ d :=
      Nat.mul_le_mul_right (2 ^ d) hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem mod_two_pow_mod {j m : Nat} (hjm : j ≤ m) (z : Nat) :
    (z % 2 ^ m) % 2 ^ j = z % 2 ^ j := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
  have hpj : 0 < 2 ^ j := two_pow_pos j
  have h1 : 2 ^ j * (z / 2 ^ j) + z % 2 ^ j = z := Nat.div_add_mod z (2 ^ j)
  have h2 : 2 ^ (j + d) * (z / 2 ^ (j + d)) + z % 2 ^ (j + d) = z := Nat.div_add_mod z (2 ^ (j + d))
  have h3 : 2 ^ j * ((z % 2 ^ (j + d)) / 2 ^ j) + (z % 2 ^ (j + d)) % 2 ^ j = z % 2 ^ (j + d) :=
    Nat.div_add_mod (z % 2 ^ (j + d)) (2 ^ j)
  have hr1 : (z % 2 ^ (j + d)) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpj
  have hr2 : z % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpj
  have heq : 2 ^ j * (2 ^ d * (z / 2 ^ (j + d)) + (z % 2 ^ (j + d)) / 2 ^ j) +
      (z % 2 ^ (j + d)) % 2 ^ j = 2 ^ j * (z / 2 ^ j) + z % 2 ^ j := by
    calc
      2 ^ j * (2 ^ d * (z / 2 ^ (j + d)) + (z % 2 ^ (j + d)) / 2 ^ j) +
          (z % 2 ^ (j + d)) % 2 ^ j
        = 2 ^ j * (2 ^ d * (z / 2 ^ (j + d))) +
            (2 ^ j * ((z % 2 ^ (j + d)) / 2 ^ j) + (z % 2 ^ (j + d)) % 2 ^ j) := by
          rw [Nat.mul_add, Nat.add_assoc]
      _ = (2 ^ j * 2 ^ d) * (z / 2 ^ (j + d)) + z % 2 ^ (j + d) := by
          rw [h3, Nat.mul_assoc]
      _ = 2 ^ (j + d) * (z / 2 ^ (j + d)) + z % 2 ^ (j + d) := by
          rw [two_pow_add]
      _ = z := h2
      _ = 2 ^ j * (z / 2 ^ j) + z % 2 ^ j := h1.symm
  exact (euclid_unique hr1 hr2 heq).2

theorem add_mul_mod (a r d : Nat) (hd : 0 < d) : (a + r * d) % d = a % d := by
  have h1 : d * ((a + r * d) / d) + (a + r * d) % d = a + r * d := Nat.div_add_mod (a + r * d) d
  have h2 : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hr1 : (a + r * d) % d < d := Nat.mod_lt _ hd
  have hr2 : a % d < d := Nat.mod_lt _ hd
  have heq : d * ((a + r * d) / d) + (a + r * d) % d = d * (a / d + r) + a % d := by
    calc
      d * ((a + r * d) / d) + (a + r * d) % d = a + r * d := h1
      _ = (d * (a / d) + a % d) + r * d := by rw [h2]
      _ = (d * (a / d) + d * r) + a % d := by rw [Nat.mul_comm r d]; omega
      _ = d * (a / d + r) + a % d := by rw [Nat.mul_add]
  exact (euclid_unique hr1 hr2 heq).2

theorem add_mod_ne_of_lt {x u v d : Nat} (hu : u < d) (hv : v < d) (hne : u ≠ v) :
    (x + u) % d ≠ (x + v) % d := by
  intro heq
  have hsub : ∀ a b : Nat, a < d → b < d → a < b → (x + a) % d = (x + b) % d → False := by
    intro a b ha hb hab h
    have hd : 0 < d := by omega
    have h1 : d * ((x + a) / d) + (x + a) % d = x + a := Nat.div_add_mod (x + a) d
    have h2 : d * ((x + b) / d) + (x + b) % d = x + b := Nat.div_add_mod (x + b) d
    rw [h] at h1
    have hdiff : d * ((x + b) / d) = d * ((x + a) / d) + (b - a) := by omega
    by_cases hq : (x + b) / d ≤ (x + a) / d
    · have hm : d * ((x + b) / d) ≤ d * ((x + a) / d) := Nat.mul_le_mul_left d hq
      omega
    · have hq1 : (x + a) / d + 1 ≤ (x + b) / d := by omega
      have hm : d * ((x + a) / d + 1) ≤ d * ((x + b) / d) := Nat.mul_le_mul_left d hq1
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  by_cases huv : u < v
  · exact hsub u v hu hv huv heq
  · exact hsub v u hv hu (by omega) heq.symm

/-- Explicit bit-reversed ID assignment on the ring of size `2 ^ m`. -/
def revId (m : Nat) (i : Fin (2 ^ m)) : Nat :=
  bitRev m i.val

/-- All bit-reversed IDs on `Fin (2 ^ m)` are distinct. -/
theorem revId_injective (m : Nat) : Function.Injective (revId m) := by
  intro i₁ i₂ h
  have hmod := bitRev_inj_mod m i₁.val i₂.val h
  rw [Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
  exact Fin.ext hmod

theorem revId_advance_mod_eq {j m : Nat} (hjm : j ≤ m) (x : Fin (2 ^ m)) (u : Nat) :
    (advance x u).val % 2 ^ j = (x.val + u) % 2 ^ j := by
  change ((x.val + u) % 2 ^ m) % 2 ^ j = (x.val + u) % 2 ^ j
  exact mod_two_pow_mod hjm (x.val + u)

theorem revId_advance_shift_mod_eq {j m : Nat} (hjm : j ≤ m) (x : Fin (2 ^ m)) (r u : Nat) :
    (advance (advance x (r * 2 ^ j)) u).val % 2 ^ j = (advance x u).val % 2 ^ j := by
  rw [advance_add, revId_advance_mod_eq hjm, revId_advance_mod_eq hjm]
  rw [show x.val + (r * 2 ^ j + u) = (x.val + u) + r * 2 ^ j by omega]
  exact add_mul_mod (x.val + u) r (2 ^ j) (two_pow_pos j)

/-- Shifts by multiples of `2 ^ j` preserve all ID comparisons in any cyclic window of length `≤ 2 ^ j`,
including wrap-around. -/
theorem revId_window_order_equiv_shift {j m : Nat} (hjm : j ≤ m)
    (i : Fin (2 ^ m)) (a b r : Nat) (hlen : a + b + 1 ≤ 2 ^ j) :
    ∀ u < a + b + 1, ∀ v < a + b + 1,
      revId m (windowPos i a u) < revId m (windowPos i a v) ↔
        revId m (windowPos (advance i (r * 2 ^ j)) a u) <
          revId m (windowPos (advance i (r * 2 ^ j)) a v) := by
  intro u hu v hv
  let x : Fin (2 ^ m) := retreat i a
  have h1 : windowPos i a u = advance x u := rfl
  have h2 : windowPos i a v = advance x v := rfl
  have h3 : windowPos (advance i (r * 2 ^ j)) a u = advance (advance x (r * 2 ^ j)) u := by
    unfold windowPos
    rw [retreat_advance_comm]
  have h4 : windowPos (advance i (r * 2 ^ j)) a v = advance (advance x (r * 2 ^ j)) v := by
    unfold windowPos
    rw [retreat_advance_comm]
  rw [h1, h2, h3, h4]
  by_cases huv : u = v
  · subst huv
    simp
  · have hmod_ne : (advance x u).val % 2 ^ j ≠ (advance x v).val % 2 ^ j := by
      rw [revId_advance_mod_eq hjm, revId_advance_mod_eq hjm]
      exact add_mod_ne_of_lt (by omega) (by omega) huv
    have hrev_ne : bitRev j (advance x u).val ≠ bitRev j (advance x v).val := by
      intro heq
      exact hmod_ne (bitRev_inj_mod j _ _ heq)
    have hshift_u : bitRev j (advance (advance x (r * 2 ^ j)) u).val =
        bitRev j (advance x u).val := by
      rw [← bitRev_mod j (advance (advance x (r * 2 ^ j)) u).val,
          ← bitRev_mod j (advance x u).val,
          revId_advance_shift_mod_eq hjm x r u]
    have hshift_v : bitRev j (advance (advance x (r * 2 ^ j)) v).val =
        bitRev j (advance x v).val := by
      rw [← bitRev_mod j (advance (advance x (r * 2 ^ j)) v).val,
          ← bitRev_mod j (advance x v).val,
          revId_advance_shift_mod_eq hjm x r v]
    have hrev_ne' : bitRev j (advance (advance x (r * 2 ^ j)) u).val ≠
        bitRev j (advance (advance x (r * 2 ^ j)) v).val := by
      rw [hshift_u, hshift_v]
      exact hrev_ne
    unfold revId
    rw [bitRev_lt_iff_of_ne hjm hrev_ne, bitRev_lt_iff_of_ne hjm hrev_ne', hshift_u, hshift_v]

/-- Injection enumerating `2 ^ (m - j)` positions shifted by multiples of `2 ^ j`. -/
def shiftPeer {m : Nat} (i : Fin (2 ^ m)) (j : Nat) (r : Fin (2 ^ (m - j))) : Fin (2 ^ m) :=
  advance i (r.val * 2 ^ j)

theorem shiftPeer_injective {j m : Nat} (hjm : j ≤ m) (i : Fin (2 ^ m)) :
    Function.Injective (shiftPeer i j) := by
  intro r₁ r₂ h
  have hneq : ∀ a b : Fin (2 ^ (m - j)), a.val < b.val →
      shiftPeer i j a = shiftPeer i j b → False := by
    intro a b hab heq
    let δ := (b.val - a.val) * 2 ^ j
    have hpos : 0 < δ := by
      have hp := two_pow_pos j
      have h1 : 1 ≤ b.val - a.val := by omega
      have h2 : 1 * 2 ^ j ≤ (b.val - a.val) * 2 ^ j := Nat.mul_le_mul_right (2 ^ j) h1
      omega
    have hlt : δ < 2 ^ m := by
      have hp := two_pow_pos j
      have h1 : b.val - a.val + 1 ≤ 2 ^ (m - j) := by omega
      have h2 : (b.val - a.val + 1) * 2 ^ j ≤ 2 ^ (m - j) * 2 ^ j :=
        Nat.mul_le_mul_right (2 ^ j) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have hm : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
        rw [← two_pow_add, show m - j + j = m by omega]
      omega
    have hstep : advance (shiftPeer i j a) δ = shiftPeer i j a := by
      dsimp only [shiftPeer]
      rw [advance_add]
      have hadd : a.val * 2 ^ j + δ = b.val * 2 ^ j := by
        dsimp only [δ]
        rw [← Nat.add_mul, show a.val + (b.val - a.val) = b.val by omega]
      rw [hadd]
      exact heq.symm
    exact before_lap_ne (shiftPeer i j a) hpos hlt hstep
  by_cases hlt : r₁.val < r₂.val
  · exact False.elim (hneq r₁ r₂ hlt h)
  · by_cases hgt : r₂.val < r₁.val
    · exact False.elim (hneq r₂ r₁ hgt h.symm)
    · exact Fin.ext (by omega)

/-! ### Active-Direction Lower Bounds and Unique Election Activity Requirement -/

theorem countRight_ge_of_active {S : Type u} {M : Type v}
    (P : Protocol S M) {j m : Nat} (hjm : j ≤ m) (t : Nat)
    (hact : 0 < countRight P (revId m) t)
    (hlen : activityCount P (revId m) t + 1 ≤ 2 ^ j) :
    2 ^ (m - j) ≤ countRight P (revId m) t := by
  obtain ⟨i, hi⟩ := exists_sentRight_of_countRight_pos P (revId m) t hact
  unfold countRight
  apply sumFin_ge_of_inj _ (shiftPeer i j) (shiftPeer_injective hjm i)
  intro r
  have hord := revId_window_order_equiv_shift hjm i
    (activeRightCount P (revId m) t) (activeLeftCount P (revId m) t) r.val hlen
  obtain ⟨hmap, hop⟩ := matchMap_orderPreserving hord
  have hsame := sentRight_isSome_window_equiv P (revId m) t i (shiftPeer i j r) _ hmap hop
  rw [hsame, hi]
  decide

theorem countLeft_ge_of_active {S : Type u} {M : Type v}
    (P : Protocol S M) {j m : Nat} (hjm : j ≤ m) (t : Nat)
    (hact : 0 < countLeft P (revId m) t)
    (hlen : activityCount P (revId m) t + 1 ≤ 2 ^ j) :
    2 ^ (m - j) ≤ countLeft P (revId m) t := by
  obtain ⟨i, hi⟩ := exists_sentLeft_of_countLeft_pos P (revId m) t hact
  unfold countLeft
  apply sumFin_ge_of_inj _ (shiftPeer i j) (shiftPeer_injective hjm i)
  intro r
  have hord := revId_window_order_equiv_shift hjm i
    (activeRightCount P (revId m) t) (activeLeftCount P (revId m) t) r.val hlen
  obtain ⟨hmap, hop⟩ := matchMap_orderPreserving hord
  have hsame := sentLeft_isSome_window_equiv P (revId m) t i (shiftPeer i j r) _ hmap hop
  rw [hsame, hi]
  decide

/-- Unique election on a ring of size `2 ^ (k + 1)` with bit-reversed IDs forces `a + b ≥ 2 ^ k`. -/
theorem activity_ge_half_of_uniqueElected {S : Type u} {M : Type v}
    (P : Protocol S M) (k T : Nat)
    (huniq : UniqueElected P (revId (k + 1)) T) :
    2 ^ k ≤ activityCount P (revId (k + 1)) T := by
  obtain ⟨i, hi_el, hi_uniq⟩ := huniq
  by_cases hge : 2 ^ k ≤ activityCount P (revId (k + 1)) T
  · exact hge
  · exfalso
    have hlen : activityCount P (revId (k + 1)) T + 1 ≤ 2 ^ k := by omega
    have hkm : k ≤ k + 1 := Nat.le_succ k
    let p : Fin (2 ^ (k + 1)) := advance i (1 * 2 ^ k)
    have hord := revId_window_order_equiv_shift hkm i
      (activeRightCount P (revId (k + 1)) T) (activeLeftCount P (revId (k + 1)) T) 1 hlen
    obtain ⟨hmap, hop⟩ := matchMap_orderPreserving hord
    have hel : electedAt P (revId (k + 1)) T p = electedAt P (revId (k + 1)) T i :=
      electedAt_window_equiv P (revId (k + 1)) T i p _ hmap hop
    rw [hi_el] at hel
    have hpi : p = i := hi_uniq p hel
    have hpos : 0 < 1 * 2 ^ k := by
      rw [Nat.one_mul]
      exact two_pow_pos k
    have hlt : 1 * 2 ^ k < 2 ^ (k + 1) := by
      rw [Nat.one_mul, Nat.pow_succ]
      have := two_pow_pos k
      omega
    exact before_lap_ne i hpos hlt hpi

/-! ### Dyadic Charging Argument and Main Lower Bound -/

/-- Least exponent `j` with `q + 1 ≤ 2 ^ j` (i.e. `q < 2 ^ j`). -/
def bandExp : Nat → Nat
  | 0 => 0
  | q + 1 => bandExp ((q + 1) / 2) + 1
termination_by q => q
decreasing_by omega

theorem bandExp_zero : bandExp 0 = 0 := by
  rw [bandExp]

theorem bandExp_pos {q : Nat} (hq : 0 < q) : bandExp q = bandExp (q / 2) + 1 := by
  cases q with
  | zero => omega
  | succ q => rw [bandExp]

theorem bandExp_bounds_aux :
    ∀ n q, q < n → q < 2 ^ bandExp q ∧ (0 < q → 2 ^ (bandExp q - 1) ≤ q) := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    intro q hq
    cases q with
    | zero =>
      constructor
      · rw [bandExp_zero]; decide
      · intro h; omega
    | succ q =>
      have hdiv_lt : (q + 1) / 2 < n := by omega
      have ⟨ih1, ih2⟩ := ih ((q + 1) / 2) hdiv_lt
      have hbe : bandExp (q + 1) = bandExp ((q + 1) / 2) + 1 := bandExp_pos (Nat.succ_pos q)
      constructor
      · rw [hbe, Nat.pow_succ]
        omega
      · intro _
        rw [hbe, Nat.add_sub_cancel]
        by_cases h0 : (q + 1) / 2 = 0
        · rw [h0, bandExp_zero, Nat.pow_zero]
          omega
        · have h2 := ih2 (by omega)
          have hbe' : 0 < bandExp ((q + 1) / 2) := by
            rw [bandExp_pos (by omega)]
            omega
          have hpow : 2 ^ bandExp ((q + 1) / 2) = 2 ^ (bandExp ((q + 1) / 2) - 1) * 2 := by
            rw [← Nat.pow_succ]
            congr 1
            omega
          rw [hpow]
          omega

theorem lt_two_pow_bandExp (q : Nat) : q < 2 ^ bandExp q :=
  (bandExp_bounds_aux (q + 1) q (Nat.lt_succ_self q)).1

theorem two_pow_pred_bandExp_le {q : Nat} (hq : 0 < q) : 2 ^ (bandExp q - 1) ≤ q :=
  (bandExp_bounds_aux (q + 1) q (Nat.lt_succ_self q)).2 hq

theorem bandExp_le_of_lt_two_pow {q j : Nat} (h : q < 2 ^ j) : bandExp q ≤ j := by
  by_cases hle : bandExp q ≤ j
  · exact hle
  · exfalso
    have hqpos : 0 < q := by
      by_cases hq0 : q = 0
      · subst hq0; rw [bandExp_zero] at hle; omega
      · omega
    have hj : j ≤ bandExp q - 1 := by omega
    have h1 : 2 ^ j ≤ 2 ^ (bandExp q - 1) := two_pow_le_two_pow hj
    have h2 : 2 ^ (bandExp q - 1) ≤ q := two_pow_pred_bandExp_le hqpos
    omega

theorem bandExp_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : bandExp q₁ ≤ bandExp q₂ :=
  bandExp_le_of_lt_two_pow (Nat.lt_of_le_of_lt h (lt_two_pow_bandExp q₂))

theorem bandExp_eq_of_bounds {q j : Nat} (h1 : 2 ^ j ≤ q) (h2 : q < 2 ^ (j + 1)) :
    bandExp q = j + 1 := by
  have hle : bandExp q ≤ j + 1 := bandExp_le_of_lt_two_pow h2
  have hge : j + 1 ≤ bandExp q := by
    by_cases hlt : bandExp q ≤ j
    · exfalso
      have h3 : 2 ^ bandExp q ≤ 2 ^ j := two_pow_le_two_pow hlt
      have h4 : q < 2 ^ bandExp q := lt_two_pow_bandExp q
      omega
    · omega
  omega

/-- Weight charged to activity index `q < 2 ^ k`: `2 ^ (k + 1 - j)` where `j` is least with `q + 1 ≤ 2 ^ j`. -/
def bandWeight (k q : Nat) : Nat :=
  if q < 2 ^ k then 2 ^ (k + 1 - bandExp q) else 0

theorem bandWeight_antitone (k : Nat) {q₁ q₂ : Nat} (h : q₁ ≤ q₂) :
    bandWeight k q₂ ≤ bandWeight k q₁ := by
  unfold bandWeight
  by_cases h2 : q₂ < 2 ^ k
  · have h1 : q₁ < 2 ^ k := by omega
    rw [ite_eq_left h2, ite_eq_left h1]
    have hbe : bandExp q₁ ≤ bandExp q₂ := bandExp_mono h
    exact two_pow_le_two_pow (by omega)
  · rw [ite_eq_right h2]
    exact Nat.zero_le _

theorem bandWeight_zero (k : Nat) : bandWeight k 0 = 2 ^ (k + 1) := by
  unfold bandWeight
  rw [ite_eq_left (two_pow_pos k), bandExp_zero, Nat.sub_zero]

theorem bandWeight_on_band {k d i : Nat} (hd : d < k) (hi : i < 2 ^ d) :
    bandWeight k (2 ^ d + i) = 2 ^ (k - d) := by
  have hlt_band : 2 ^ d + i < 2 ^ (d + 1) := by
    rw [Nat.pow_succ]
    omega
  have hlt_k : 2 ^ d + i < 2 ^ k := by
    have := two_pow_le_two_pow (show d + 1 ≤ k by omega)
    omega
  have hbe : bandExp (2 ^ d + i) = d + 1 :=
    bandExp_eq_of_bounds (by omega) hlt_band
  unfold bandWeight
  rw [ite_eq_left hlt_k, hbe, show k + 1 - (d + 1) = k - d by omega]

theorem sumNat_bandWeight_two_pow (k : Nat) :
    ∀ d ≤ k, sumNat (2 ^ d) (bandWeight k) = 2 ^ (k + 1) + d * 2 ^ k := by
  intro d
  induction d with
  | zero =>
    intro _
    change sumNat 1 (bandWeight k) = 2 ^ (k + 1) + 0 * 2 ^ k
    simp only [sumNat, bandWeight_zero]
    rw [Nat.zero_mul]
    omega
  | succ d ih =>
    intro hdk
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]
      omega
    rw [hpow, sumNat_add]
    have hprev := ih (by omega)
    have hband : sumNat (2 ^ d) (fun i => bandWeight k (2 ^ d + i)) = 2 ^ k := by
      have hcongr : sumNat (2 ^ d) (fun i => bandWeight k (2 ^ d + i)) =
          sumNat (2 ^ d) (fun _ => 2 ^ (k - d)) :=
        sumNat_congr (fun i hi => bandWeight_on_band (by omega) hi)
      rw [hcongr, sumNat_const, ← two_pow_add, show d + (k - d) = k by omega]
    rw [hprev, hband, Nat.succ_mul]
    omega

theorem sumNat_bandWeight_full (k : Nat) :
    sumNat (2 ^ k) (bandWeight k) = 2 ^ k * (k + 2) := by
  rw [sumNat_bandWeight_two_pow k k (Nat.le_refl k), Nat.pow_succ, Nat.mul_add, Nat.mul_comm (2 ^ k) k]
  omega

theorem bandWeight_le_countRight {S : Type u} {M : Type v}
    (P : Protocol S M) (k t : Nat)
    (hact : 0 < countRight P (revId (k + 1)) t) :
    bandWeight k (activityCount P (revId (k + 1)) t) ≤ countRight P (revId (k + 1)) t := by
  let q := activityCount P (revId (k + 1)) t
  change bandWeight k q ≤ countRight P (revId (k + 1)) t
  unfold bandWeight
  by_cases hq : q < 2 ^ k
  · rw [ite_eq_left hq]
    have hjm : bandExp q ≤ k + 1 :=
      Nat.le_trans (bandExp_le_of_lt_two_pow hq) (Nat.le_succ k)
    have hlen : q + 1 ≤ 2 ^ bandExp q := lt_two_pow_bandExp q
    exact countRight_ge_of_active P hjm t hact hlen
  · rw [ite_eq_right hq]
    exact Nat.zero_le _

theorem bandWeight_le_countLeft {S : Type u} {M : Type v}
    (P : Protocol S M) (k t : Nat)
    (hact : 0 < countLeft P (revId (k + 1)) t) :
    bandWeight k (activityCount P (revId (k + 1)) t) ≤ countLeft P (revId (k + 1)) t := by
  let q := activityCount P (revId (k + 1)) t
  change bandWeight k q ≤ countLeft P (revId (k + 1)) t
  unfold bandWeight
  by_cases hq : q < 2 ^ k
  · rw [ite_eq_left hq]
    have hjm : bandExp q ≤ k + 1 :=
      Nat.le_trans (bandExp_le_of_lt_two_pow hq) (Nat.le_succ k)
    have hlen : q + 1 ≤ 2 ^ bandExp q := lt_two_pow_bandExp q
    exact countLeft_ge_of_active P hjm t hact hlen
  · rw [ite_eq_right hq]
    exact Nat.zero_le _

theorem round_charge_le_roundSends {S : Type u} {M : Type v}
    (P : Protocol S M) (k t : Nat) :
    sumNat (activityCount P (revId (k + 1)) (t + 1)) (bandWeight k) ≤
      sumNat (activityCount P (revId (k + 1)) t) (bandWeight k) +
        roundSends P (revId (k + 1)) t := by
  let q := activityCount P (revId (k + 1)) t
  have hact_eq : activityCount P (revId (k + 1)) (t + 1) =
      q + (if 0 < countRight P (revId (k + 1)) t then 1 else 0) +
        (if 0 < countLeft P (revId (k + 1)) t then 1 else 0) := by
    dsimp only [q, activityCount, activeRightCount, activeLeftCount]
    omega
  rw [hact_eq]
  change sumNat (q + (if 0 < countRight P (revId (k + 1)) t then 1 else 0) +
      (if 0 < countLeft P (revId (k + 1)) t then 1 else 0)) (bandWeight k) ≤
    sumNat q (bandWeight k) + (countRight P (revId (k + 1)) t + countLeft P (revId (k + 1)) t)
  by_cases hr : 0 < countRight P (revId (k + 1)) t
  · by_cases hl : 0 < countLeft P (revId (k + 1)) t
    · rw [ite_eq_left hr, ite_eq_left hl]
      simp only [sumNat]
      have hcr : bandWeight k q ≤ countRight P (revId (k + 1)) t :=
        bandWeight_le_countRight P k t hr
      have hcl : bandWeight k q ≤ countLeft P (revId (k + 1)) t :=
        bandWeight_le_countLeft P k t hl
      have hmono : bandWeight k (q + 1) ≤ bandWeight k q :=
        bandWeight_antitone k (Nat.le_succ q)
      omega
    · rw [ite_eq_left hr, ite_eq_right hl, Nat.add_zero]
      simp only [sumNat]
      have hcr : bandWeight k q ≤ countRight P (revId (k + 1)) t :=
        bandWeight_le_countRight P k t hr
      omega
  · by_cases hl : 0 < countLeft P (revId (k + 1)) t
    · rw [ite_eq_right hr, ite_eq_left hl, Nat.add_zero]
      simp only [sumNat]
      have hcl : bandWeight k q ≤ countLeft P (revId (k + 1)) t :=
        bandWeight_le_countLeft P k t hl
      omega
    · rw [ite_eq_right hr, ite_eq_right hl, Nat.add_zero, Nat.add_zero]
      omega

theorem potential_le_totalSends {S : Type u} {M : Type v}
    (P : Protocol S M) (k T : Nat) :
    sumNat (activityCount P (revId (k + 1)) T) (bandWeight k) ≤
      totalSends P (revId (k + 1)) T := by
  induction T with
  | zero =>
    simp [activityCount, activeRightCount, activeLeftCount, totalSends, sumNat]
  | succ T ih =>
    have hstep := round_charge_le_roundSends P k T
    change sumNat (activityCount P (revId (k + 1)) (T + 1)) (bandWeight k) ≤
      totalSends P (revId (k + 1)) T + roundSends P (revId (k + 1)) T
    omega

/-- Frederickson–Lynch comparison-only message lower bound on synchronous bidirectional rings
of size `2 ^ (k + 1)` with explicit distinct bit-reversed IDs: every deterministic
comparison-only protocol whose finite run has a unique elected process at boundary `T`
performs at least `2 ^ k * (k + 2)` actual message sends before boundary `T`. -/
theorem powerOfTwo_message_lower_bound {S : Type u} {M : Type v}
    (P : Protocol S M) (k T : Nat)
    (huniq : UniqueElected P (revId (k + 1)) T) :
    2 ^ k * (k + 2) ≤ totalSends P (revId (k + 1)) T := by
  have hact : 2 ^ k ≤ activityCount P (revId (k + 1)) T :=
    activity_ge_half_of_uniqueElected P k T huniq
  have hmono : sumNat (2 ^ k) (bandWeight k) ≤
      sumNat (activityCount P (revId (k + 1)) T) (bandWeight k) :=
    sumNat_mono_bound hact (bandWeight k)
  have hpot : sumNat (activityCount P (revId (k + 1)) T) (bandWeight k) ≤
      totalSends P (revId (k + 1)) T :=
    potential_le_totalSends P k T
  rw [← sumNat_bandWeight_full k]
  exact Nat.le_trans hmono hpot

end DistributedAlgorithms.ComparisonRingLowerBound

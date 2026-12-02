import Std

/-! Finite and infinite words and their order-preserving subsequences. -/
namespace DistributedAlgorithms.IOA

/-- Events occupy an initial segment of the natural numbers. -/
@[ext] structure Word (α : Type) where
  get? : Nat → Option α
  noHoles : ∀ {i j}, i < j → (get? j).isSome → (get? i).isSome

namespace Word

def ofList (xs : List α) : Word α where
  get? n := xs[n]?
  noHoles := by
    intro i j hij hj
    simpa using Nat.lt_trans hij (show j < xs.length by simpa using hj)

def ofStream (f : Nat → α) : Word α where
  get? n := some (f n)
  noHoles := by simp

/-- Number of selected positions strictly before a boundary. -/
def rank (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => rank keep n + if keep n then 1 else 0

theorem rank_mono (p : Nat → Bool) {i j : Nat} (h : i ≤ j) : rank p i ≤ rank p j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)

private theorem rank_injective_on (p : Nat → Bool) {i j} (hi : p i) (hj : p j)
    (eq : rank p i = rank p j) : i = j := by
  have strict {m n} (hm : p m) (h : m < n) : rank p m < rank p n := by
    have bound := rank_mono p h
    change rank p (m+1) ≤ rank p n at bound
    simp [rank, hm] at bound
    omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim ((Nat.ne_of_lt (strict hi h)) eq)
  · exact h
  · exact False.elim ((Nat.ne_of_lt (strict hj h)) eq.symm)

private theorem exists_of_lt_rank (p : Nat → Bool) {k n} (h : k < rank p n) :
    ∃ m, rank p m = k ∧ p m = true := by
  induction n with
  | zero => simp [rank] at h
  | succ n ih =>
    by_cases hk : k < rank p n
    · exact ih hk
    · cases hp : p n <;> simp [rank, hp] at h
      · omega
      · exact ⟨n, by omega, hp⟩

/-- The source index of the kth selected event, when it exists. -/
noncomputable def source (keep : Nat → Bool) (k : Nat) : Option Nat := by
  classical
  exact if h : ∃ i, rank keep i = k ∧ keep i = true then some h.choose else none

theorem source_eq_some {p : Nat → Bool} {k i} :
    source p k = some i ↔ rank p i = k ∧ p i = true := by
  classical
  unfold source
  split
  next h =>
    constructor
    · rintro eq
      cases Option.some.inj eq
      exact h.choose_spec
    · rintro ⟨hi, hp⟩
      exact congrArg some (rank_injective_on p h.choose_spec.2 hp (h.choose_spec.1.trans hi.symm))
  next h => simp_all

/-- Count positions whose event has an image under a partial letter map. -/
def count (w : Word α) (f : α → Option β) : Nat → Nat :=
  rank (fun n => ((w.get? n).bind f).isSome)

@[simp] theorem count_zero (w : Word α) (f : α → Option β) : w.count f 0 = 0 := rfl

theorem count_succ (w : Word α) (f : α → Option β) (n) :
    w.count f (n+1) = w.count f n + if ((w.get? n).bind f).isSome then 1 else 0 := rfl

/-- Apply a partial letter map, packing its defined values in their original order. -/
noncomputable def filterMap (w : Word α) (f : α → Option β) : Word β where
  get? k := (source (fun n => ((w.get? n).bind f).isSome) k).bind
    (fun n => (w.get? n).bind f)
  noHoles := by
    let p := fun n => ((w.get? n).bind f).isSome
    intro i j hij hj
    change ((source p j).bind _).isSome = true at hj
    change ((source p i).bind _).isSome = true
    cases hs : source p j with
    | none => simp [hs] at hj
    | some n =>
      obtain ⟨e, _⟩ := source_eq_some.mp hs
      obtain ⟨m, hm⟩ := exists_of_lt_rank p (e ▸ hij : i < rank p n)
      rw [source_eq_some.mpr hm]
      exact hm.2

theorem filterMap_get?_iff (w : Word α) (f : α → Option β) (k : Nat) (b : β) :
    (w.filterMap f).get? k = some b ↔
      ∃ n, w.count f n = k ∧ (w.get? n).bind f = some b := by
  let p := fun n => ((w.get? n).bind f).isSome
  change (source p k).bind _ = some b ↔ _
  constructor
  · intro h
    cases hs : source p k with
    | none => simp [hs] at h
    | some n => exact ⟨n, (source_eq_some.mp hs).1, by simpa [hs] using h⟩
  · rintro ⟨n, hn, hb⟩
    rw [source_eq_some.mpr (show rank p n = k ∧ p n = true from ⟨hn, by simp [p, hb]⟩)]
    exact hb

theorem filterMap_at_count (w : Word α) (f : α → Option β) {n b}
    (h : (w.get? n).bind f = some b) : (w.filterMap f).get? (w.count f n) = some b :=
  (filterMap_get?_iff ..).2 ⟨n, rfl, h⟩

/-- Ranking twice counts exactly the events surviving both maps. -/
theorem count_filterMap (w : Word α) (f : α → Option β) (g : β → Option γ) (n) :
    (w.filterMap f).count g (w.count f n) = w.count (fun a => (f a).bind g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ w, count_succ w]
    cases h : (w.get? n).bind f with
    | none => simp [← Option.bind_assoc, h, ih]
    | some b => simp [← Option.bind_assoc, h, count_succ, filterMap_at_count w f h, ih]

theorem filterMap_filterMap (w : Word α) (f : α → Option β) (g : β → Option γ) :
    (w.filterMap f).filterMap g = w.filterMap (fun a => (f a).bind g) := by
  apply Word.ext
  funext k
  apply Option.ext (fun c => ?_)
  rw [filterMap_get?_iff, filterMap_get?_iff]
  constructor
  · rintro ⟨j, hj, hc⟩
    obtain ⟨b, hb, hg⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨n, rfl, hn⟩ := (filterMap_get?_iff ..).mp hb
    exact ⟨n, (count_filterMap ..).symm.trans hj, by rw [← Option.bind_assoc, hn]; exact hg⟩
  · rintro ⟨n, hn, hc⟩
    rw [← Option.bind_assoc] at hc
    obtain ⟨b, hb, hg⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨_, (count_filterMap ..).trans hn, by rw [filterMap_at_count w f hb]; exact hg⟩

noncomputable def filter (w : Word α) (p : α → Bool) : Word α :=
  w.filterMap (Option.guard (p ·))

theorem filter_filter (w : Word α) (p q : α → Bool) :
    (w.filter p).filter q = w.filter (fun a => p a && q a) := by
  unfold filter
  rw [filterMap_filterMap]
  congr 1
  funext a
  cases hp : p a <;> cases hq : q a <;> simp [Option.guard, hp, hq]

theorem none_of_le (w : Word α) {i j : Nat} (h : w.get? i = none) (le : i ≤ j) :
    w.get? j = none := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact h
  · cases hj : w.get? j with
    | none => rfl
    | some a => have := w.noHoles lt (by simp [hj]); simp [h] at this

/-- If position n is the first missing position the entire word is a list of length n. -/
theorem eq_ofList_of_end (w : Word α) (n : Nat) (before : ∀ j < n, (w.get? j).isSome)
    (stop : w.get? n = none) : ∃ xs : List α, xs.length = n ∧ w = ofList xs := by
  let xs := List.ofFn (fun i : Fin n => (w.get? i).get (before i i.isLt))
  have len : xs.length = n := List.length_ofFn
  refine ⟨xs, len, Word.ext (funext fun j => ?_)⟩
  change w.get? j = xs[j]?
  by_cases hj : j < n
  · rw [List.getElem?_eq_getElem (len ▸ hj)]
    simp [xs]
  · rw [List.getElem?_eq_none (by omega), w.none_of_le stop (by omega)]

private theorem present_of_lt_count (w : Word α) (f : α → Option β) {j n}
    (h : j < w.count f n) : ((w.filterMap f).get? j).isSome := by
  obtain ⟨m, hm, hp⟩ := exists_of_lt_rank _ h
  cases he : (w.get? m).bind f with
  | none => simp [he] at hp
  | some b =>
    have := (filterMap_get?_iff w f j b).2 ⟨m, hm, he⟩
    simp [this]

/-- If every surviving event precedes n, its rank there is the exact finite length. -/
theorem filterMap_finite_of_tail (w : Word α) (f : α → Option β) (n : Nat)
    (tail : ∀ m, n ≤ m → (w.get? m).bind f = none) :
    ∃ xs : List β, xs.length = w.count f n ∧ w.filterMap f = ofList xs := by
  apply eq_ofList_of_end
  · exact fun _ hj => present_of_lt_count w f hj
  · cases h : (w.filterMap f).get? (w.count f n) with
    | none => rfl
    | some b =>
      obtain ⟨m, hm, he⟩ := (filterMap_get?_iff ..).1 h
      by_cases le : n ≤ m
      · simp [tail m le] at he
      · have bound : w.count f (m+1) ≤ w.count f n := rank_mono _ (by omega)
        rw [count_succ, he, hm] at bound
        simp at bound
        omega

/-- With selected positions arbitrarily far along the source, every output
position exists, even when the gaps between selected positions are unbounded. -/
theorem filterMap_infinite_of_cofinal (w : Word α) (f : α → Option β)
    (often : ∀ n, ∃ m, n ≤ m ∧ ((w.get? m).bind f).isSome = true) :
    ∃ v : Nat → β, w.filterMap f = ofStream v := by
  have unbounded (k : Nat) : ∃ n, k ≤ w.count f n := by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hnm, hm⟩ := often n
      have bound : w.count f n ≤ w.count f m := rank_mono _ hnm
      refine ⟨m+1, ?_⟩
      rw [count_succ, hm]
      exact Nat.succ_le_succ (Nat.le_trans hn bound)
  have present k : ((w.filterMap f).get? k).isSome := by
    obtain ⟨n, hn⟩ := unbounded (k+1)
    exact present_of_lt_count w f hn
  refine ⟨fun k => ((w.filterMap f).get? k).get (present k), Word.ext (funext fun k => ?_)⟩
  simp [ofStream]

/-- Prepend one event to a finite or infinite word. -/
def cons (a : α) (w : Word α) : Word α where
  get?
    | 0 => some a
    | n+1 => w.get? n
  noHoles := by
    intro i j hij hj
    cases i with
    | zero => rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact w.noHoles (by omega : i < j) hj

theorem ofList_cons (x : α) (xs : List α) : ofList (x :: xs) = cons x (ofList xs) := by
  apply Word.ext
  funext n
  cases n <;> rfl

theorem count_cons (a : α) (w : Word α) (f : α → Option β) (n) :
    (cons a w).count f (n+1) = w.count f n + if (f a).isSome then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ (cons a w), ih, count_succ w]
    change _ + (if ((w.get? n).bind f).isSome then 1 else 0) = _
    omega

theorem filterMap_cons (a : α) (w : Word α) (f : α → Option β) :
    (cons a w).filterMap f = match f a with
      | none => w.filterMap f
      | some b => cons b (w.filterMap f) := by
  apply Word.ext
  funext k
  apply Option.ext fun b => ?_
  rw [filterMap_get?_iff, ← Nat.or_exists_add_one]
  simp only [count_cons, count_zero]
  change (0 = k ∧ f a = some b ∨ ∃ n, _ ∧ (w.get? n).bind f = some b) ↔ _
  cases h : f a with
  | none => simp [filterMap_get?_iff]
  | some c =>
    cases k <;> simp [cons, filterMap_get?_iff]

theorem filterMap_eq_nil (w : Word α) (f : α → Option β)
    (h : ∀ n, (w.get? n).bind f = none) : w.filterMap f = ofList [] := by
  apply Word.ext
  funext k
  exact Option.ext (fun b => by simp [filterMap_get?_iff, h, ofList])

@[simp] theorem filterMap_ofList (xs : List α) (f : α → Option β) :
    (ofList xs).filterMap f = ofList (xs.filterMap f) := by
  induction xs with
  | nil => exact filterMap_eq_nil _ _ (by simp [ofList])
  | cons a xs ih =>
    rw [ofList_cons, filterMap_cons, List.filterMap_cons]
    cases h : f a <;> simp [ih, ofList_cons]

@[simp] theorem filter_ofList (xs : List α) (p : α → Bool) :
    (ofList xs).filter p = ofList (xs.filter p) := by
  rw [filter, filterMap_ofList, List.filterMap_eq_filter]

theorem filterMap_ofStream (v : Nat → α) (f : α → Option β) (u : Nat → β)
    (h : ∀ n, f (v n) = some (u n)) :
    (ofStream v).filterMap f = ofStream u := by
  have counts (n) : (ofStream v).count f n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [count_succ, ih]; simp [ofStream, h]
  apply Word.ext
  funext n
  exact (filterMap_get?_iff ..).2 ⟨n, counts n, h n⟩

end Word
end DistributedAlgorithms.IOA

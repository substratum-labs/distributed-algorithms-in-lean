import DistributedAlgorithms.IOA.PastingSchedule

/-! The prefix order on finite and infinite words. The limit of an increasing
chain contains precisely the occurrences appearing at some stage of the chain. -/
namespace DistributedAlgorithms.IOA.Word

/-- A prefix agrees with the longer word at every position it occupies. -/
def IsPrefix (u w : Word α) : Prop := ∀ ⦃i a⦄, u.get? i = some a → w.get? i = some a

instance : PartialOrder (Word α) where
  le := IsPrefix
  le_refl _ := fun _ _ h => h
  le_trans _ _ _ huv hvw := fun _ _ h => hvw (huv h)
  le_antisymm _ _ huv hvu :=
    Word.ext (funext fun _ => Option.ext fun _ => ⟨fun h => huv h, fun h => hvu h⟩)

/-- Restricting a word to a prefix preserves its alphabet. -/
theorem over_of_prefix {u w : Word α} {alphabet : α → Bool} (h : u ≤ w) (hw : w.Over alphabet) :
    u.Over alphabet := fun i a ha => hw i a (h ha)

theorem over_ofList_iff (xs : List α) (alphabet : α → Bool) :
    (ofList xs).Over alphabet ↔ ∀ a ∈ xs, alphabet a = true := by
  constructor
  · intro h a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    exact h i a hi
  · exact fun h _ _ hi => h _ (List.mem_of_getElem? hi)

theorem over_ofStream_iff (f : Nat → α) (alphabet : α → Bool) :
    (ofStream f).Over alphabet ↔ ∀ i, alphabet (f i) = true := by
  constructor
  · exact fun h i => h i (f i) rfl
  · intro h i a ha
    exact Option.some.inj ha ▸ h i

theorem ofList_le_ofList_iff (xs ys : List α) : ofList xs ≤ ofList ys ↔ xs <+: ys := by
  rw [List.prefix_iff_getElem?]
  constructor
  · exact fun h i hi => h (i := i) (List.getElem?_eq_getElem hi)
  · intro h i a ha
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp (show xs[i]? = some a from ha)
    exact h i hi

/-- Positional union is sufficient for the order-theoretic least upper bound. -/
theorem isLUB_of_get?_iff {c : Nat → Word α} {w : Word α}
    (occurs : ∀ i a, w.get? i = some a ↔ ∃ n, (c n).get? i = some a) :
    IsLUB (Set.range c) w := by
  constructor
  · rintro _ ⟨n, rfl⟩ i a ha
    exact (occurs i a).2 ⟨n, ha⟩
  · intro v upper i a ha
    obtain ⟨n, hn⟩ := (occurs i a).1 ha
    exact upper (Set.mem_range_self n) hn

private noncomputable def unionAt (c : Nat → Word α) (i : Nat) : Option α := by
  classical
  exact if h : ∃ a, ∃ n, (c n).get? i = some a then some h.choose else none

private theorem unionAt_eq_some_iff (c : Nat → Word α) (inc : Monotone c) (i : Nat) (a : α) :
    unionAt c i = some a ↔ ∃ n, (c n).get? i = some a := by
  classical
  unfold unionAt
  split
  next h =>
    obtain ⟨m, hm⟩ := h.choose_spec
    constructor
    · intro eq
      exact ⟨m, hm.trans eq⟩
    · rintro ⟨n, hn⟩
      -- Both occurrences persist to a common stage.
      exact (inc (Nat.le_max_left m n) hm).symm.trans (inc (Nat.le_max_right m n) hn)
  next h => exact ⟨by simp, fun ha => (h ⟨a, ha⟩).elim⟩

/-- The union of an increasing chain. Its occupied positions still form an initial segment. -/
noncomputable def chainUnion (c : Nat → Word α) (inc : Monotone c) : Word α where
  get? := unionAt c
  noHoles := by
    intro i j hij hj
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨n, hn⟩ := (unionAt_eq_some_iff c inc j a).1 ha
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((c n).noHoles hij (by simp [hn]))
    exact Option.isSome_iff_exists.mpr ⟨b, (unionAt_eq_some_iff c inc i b).2 ⟨n, hb⟩⟩

theorem chainUnion_get?_iff (c : Nat → Word α) (inc : Monotone c) (i : Nat) (a : α) :
    (chainUnion c inc).get? i = some a ↔ ∃ n, (c n).get? i = some a :=
  unionAt_eq_some_iff c inc i a

theorem isLUB_chainUnion (c : Nat → Word α) (inc : Monotone c) :
    IsLUB (Set.range c) (chainUnion c inc) := isLUB_of_get?_iff (chainUnion_get?_iff c inc)

/-- By uniqueness of the least upper bound, every occurrence in a limit appears at some stage. -/
theorem get?_iff_of_isLUB {c : Nat → Word α} (inc : Monotone c) {w : Word α}
    (limit : IsLUB (Set.range c) w) (i : Nat) (a : α) :
    w.get? i = some a ↔ ∃ n, (c n).get? i = some a := by
  rw [limit.unique (isLUB_chainUnion c inc)]
  exact chainUnion_get?_iff c inc i a

/-- If the chain stabilizes, its union is the word at the stationary stage. -/
theorem chainUnion_eq_of_stable (c : Nat → Word α) (inc : Monotone c) (N : Nat)
    (stable : ∀ n ≥ N, c n = c N) : chainUnion c inc = c N := by
  apply (isLUB_chainUnion c inc).unique
  constructor
  · rintro _ ⟨n, rfl⟩
    rcases le_total n N with le | le
    · exact inc le
    · exact (stable n le).le
  · exact fun _ upper => upper (Set.mem_range_self N)

/-- A bounded chain of lists attains a longest list. Every later list agrees
with it and has the same length, so this finite stage is the union. -/
theorem finiteChain_stabilizes_of_bounded (xs : Nat → List α)
    (inc : Monotone (fun n => ofList (xs n))) (B : Nat) (bound : ∀ n, (xs n).length ≤ B) :
    ∃ N, (∀ n ≥ N, xs n = xs N) ∧ chainUnion (fun n => ofList (xs n)) inc = ofList (xs N) := by
  classical
  let attained k := ∃ n, (xs n).length = k
  obtain ⟨N, longest⟩ := Nat.findGreatest_spec (P := attained) (bound 0) ⟨0, rfl⟩
  have stable n (hn : N ≤ n) : xs n = xs N := by
    have pre := (ofList_le_ofList_iff ..).1 (inc hn)
    have le := Nat.le_findGreatest (P := attained) (bound n) ⟨n, rfl⟩
    exact (pre.eq_of_length (le_antisymm pre.length_le (by simpa only [longest] using le))).symm
  exact ⟨N, stable, chainUnion_eq_of_stable _ inc N (fun n hn => congrArg ofList (stable n hn))⟩

private def tail (w : Word α) : Word α where
  get? i := w.get? (i+1)
  noHoles := fun hij => w.noHoles (Nat.succ_lt_succ hij)

/-- Read at most `n` letters from a word, stopping at its end. -/
def finiteCut (w : Word α) : Nat → List α
  | 0 => []
  | n+1 => match w.get? 0 with
    | none => []
    | some a => a :: finiteCut w.tail n

theorem get?_finiteCut (w : Word α) (n i : Nat) :
    (w.finiteCut n)[i]? = if i < n then w.get? i else none := by
  induction n generalizing w i with
  | zero => simp [finiteCut]
  | succ n ih =>
    cases h : w.get? 0 with
    | none => simp [finiteCut, h, w.none_of_le h (Nat.zero_le i)]
    | some a => cases i <;> simp [finiteCut, h, ih, tail]

theorem finiteCut_mono (w : Word α) : Monotone (fun n => ofList (w.finiteCut n)) := by
  intro n m hnm i a ha
  change (w.finiteCut n)[i]? = some a at ha
  change (w.finiteCut m)[i]? = some a
  rw [get?_finiteCut] at ha ⊢
  split at ha
  next hi => simpa [Nat.lt_of_lt_of_le hi hnm] using ha
  next => contradiction

/-- Every word is the least upper bound of its own finite cuts. -/
theorem isLUB_finiteCuts (w : Word α) : IsLUB (Set.range (fun n => ofList (w.finiteCut n))) w := by
  apply isLUB_of_get?_iff
  intro i a
  constructor
  · intro ha
    exact ⟨i+1, by simpa [ofList, get?_finiteCut] using ha⟩
  · rintro ⟨n, hn⟩
    change (w.finiteCut n)[i]? = some a at hn
    rw [get?_finiteCut] at hn
    split at hn <;> first | exact hn | contradiction

/-- The first missing position ends a list. If none is missing, every position supplies a letter. -/
theorem eq_ofList_or_ofStream (w : Word α) :
    (∃ xs, w = ofList xs) ∨ (∃ f, w = ofStream f) := by
  classical
  by_cases ends : ∃ n, w.get? n = none
  · obtain ⟨xs, _, h⟩ := eq_ofList_of_end w (Nat.find ends)
      (fun i hi => Option.isSome_iff_ne_none.mpr (Nat.find_min ends hi)) (Nat.find_spec ends)
    exact Or.inl ⟨xs, h⟩
  · have present i : (w.get? i).isSome := Option.isSome_iff_ne_none.mpr (fun h => ends ⟨i, h⟩)
    exact Or.inr ⟨fun i => (w.get? i).get (present i), Word.ext (funext fun i => by simp [ofStream])⟩

end DistributedAlgorithms.IOA.Word

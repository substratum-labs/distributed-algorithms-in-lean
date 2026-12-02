import DistributedAlgorithms.IOA.Word

/-! Ranking and packing events on a natural-number clock. -/

namespace DistributedAlgorithms.IOA.Word

/-- Pack the occupied clock slots into a finite or infinite word. -/
noncomputable def pack (slots : Nat → Option α) : Word α :=
  (ofStream id).filterMap slots

theorem pack_get?_iff (slots : Nat → Option α) (k : Nat) (a : α) :
    (pack slots).get? k = some a ↔
      ∃ t, rank (fun t => (slots t).isSome) t = k ∧ slots t = some a :=
  filterMap_get?_iff ..

theorem pack_filterMap (slots : Nat → Option α) (f : α → Option β) :
    (pack slots).filterMap f = pack (fun t => (slots t).bind f) :=
  filterMap_filterMap ..

/-- A packed schedule reproduces a word if each occupied slot agrees at its rank
and the ranks eventually pass every position of the word. -/
theorem pack_eq (slots : Nat → Option α) (w : Word α)
    (sound : ∀ t a, slots t = some a →
      w.get? (rank (fun s => (slots s).isSome) t) = some a)
    (progress : ∀ k a, w.get? k = some a →
      ∃ t, k < rank (fun s => (slots s).isSome) t) : pack slots = w := by
  apply Word.ext
  funext k
  apply Option.ext fun a => ?_
  rw [pack_get?_iff]
  constructor
  · rintro ⟨t, rfl, ha⟩
    exact sound t a ha
  · intro ha
    obtain ⟨t, ht⟩ := progress k a ha
    have hit : ∃ s, rank (fun u => (slots u).isSome) s = k ∧ (slots s).isSome := by
      induction t with
      | zero => simp [rank] at ht
      | succ t ih =>
        by_cases h : k < rank (fun u => (slots u).isSome) t
        · exact ih h
        · unfold rank at ht
          split at ht
          · exact ⟨t, by omega, by assumption⟩
          · omega
    obtain ⟨s, hs, hb⟩ := hit
    obtain ⟨b, hsb⟩ := Option.isSome_iff_exists.mp hb
    have he := sound s b hsb
    rw [hs, ha] at he
    exact ⟨s, hs, he ▸ hsb⟩

theorem filter_congr_on (w : Word α) (p q : α → Bool)
    (agree : ∀ n a, w.get? n = some a → p a = q a) : w.filter p = w.filter q := by
  have eq (n) : (w.get? n).bind (Option.guard p) = (w.get? n).bind (Option.guard q) := by
    cases he : w.get? n with
    | none => rfl
    | some a => simp [Option.guard, agree n a he]
  apply Word.ext
  funext k
  apply Option.ext fun a => ?_
  simp only [filter, filterMap_get?_iff, count, eq]

/-- A total letter map preserves the index of every occurrence. -/
theorem get?_filterMap_some (w : Word α) (f : α → β) (n : Nat) :
    (w.filterMap (fun a => some (f a))).get? n = (w.get? n).map f := by
  have index {j} (hj : (w.get? j).isSome) : w.count (fun a => some (f a)) j = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have prev := w.noHoles (Nat.lt_succ_self _) hj
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp prev
      simp [count_succ, ih prev, ha]
  apply Option.ext fun b => ?_
  rw [filterMap_get?_iff]
  constructor
  · rintro ⟨j, hn, hj⟩
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp hj
    rw [index (by simp [ha])] at hn
    simpa [← hn, ha] using hb
  · intro h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨n, index (by simp [ha]), by simp [ha]⟩

end DistributedAlgorithms.IOA.Word

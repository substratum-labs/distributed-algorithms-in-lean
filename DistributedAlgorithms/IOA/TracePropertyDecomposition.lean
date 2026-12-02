import DistributedAlgorithms.IOA.TraceProperty

/-! Decomposition of a nonempty trace property into safety and liveness
(Lynch, *Distributed Algorithms*, §8.5.3, Theorem 8.9, pp. 220–221). -/
namespace DistributedAlgorithms.IOA

namespace Word

/-- A finite prefix of the limit of an increasing chain occurs in a single stage. -/
theorem exists_stage_of_ofList_le_isLUB {c : Nat → Word α} (inc : Monotone c)
    {w : Word α} (limit : IsLUB (Set.range c) w) {xs : List α} (pre : ofList xs ≤ w) :
    ∃ n, ofList xs ≤ c n := by
  cases xs with
  | nil =>
    refine ⟨0, ?_⟩
    intro i a ha
    simp [ofList] at ha
  | cons x xs =>
    -- A stage containing the last letter has every earlier position as well.
    have last : xs.length < (x :: xs).length := Nat.lt_succ_self _
    obtain ⟨n, hn⟩ := (get?_iff_of_isLUB inc limit xs.length _).1
      (pre (i := xs.length) (List.getElem?_eq_getElem last))
    refine ⟨n, ?_⟩
    intro i a ha
    have hi : i < (x :: xs).length := (List.getElem?_eq_some_iff.mp ha).1
    cases hb : (c n).get? i with
    | none =>
      rw [(c n).none_of_le hb (Nat.le_of_lt_succ hi)] at hn
      contradiction
    | some b => exact (limit.1 (Set.mem_range_self n) hb).symm.trans (pre ha)

end Word

namespace TraceProperty

/-- An accepted word extends the given finite prefix, possibly by zero letters. -/
def HasExtension (P : TraceProperty Act) (xs : List Act) : Prop :=
  ∃ w, P.accepts w ∧ Word.ofList xs ≤ w

/-- A word belongs to the safety closure if each of its finite prefixes extends
to a word of the original property. -/
def safetyClosure (P : TraceProperty Act) : TraceProperty Act where
  sig := P.sig
  accepts w := ∀ xs, Word.ofList xs ≤ w → P.HasExtension xs
  accepts_over := by
    intro w prefixes i a ha
    obtain ⟨v, accepted, pre⟩ := prefixes (w.finiteCut (i+1))
      (w.isLUB_finiteCuts.1 (Set.mem_range_self (i+1)))
    apply P.accepts_over accepted i a
    apply pre
    simpa [Word.ofList, Word.get?_finiteCut] using ha

variable {P : TraceProperty Act}

theorem safetyClosure_contains {w : Word Act} (hw : P.accepts w) : P.safetyClosure.accepts w :=
  fun _ pre => ⟨w, hw, pre⟩

/-- For a finite word, it suffices to test the word itself. -/
theorem safetyClosure_accepts_ofList_iff (xs : List Act) :
    P.safetyClosure.accepts (Word.ofList xs) ↔ P.HasExtension xs := by
  refine ⟨fun h => h xs le_rfl, ?_⟩
  rintro ⟨w, hw, ext⟩ ys pre
  exact ⟨w, hw, pre.trans ext⟩

theorem safetyClosure_isSafety (nonempty : ∃ w, P.accepts w) : P.safetyClosure.IsSafety where
  nonempty := nonempty.imp (fun _ => safetyClosure_contains)
  prefixClosed hw pre := (safetyClosure_accepts_ofList_iff _).2 (hw _ pre)
  limitClosed _ inc accepted _ limit := by
    intro ys pre
    obtain ⟨n, hn⟩ := Word.exists_stage_of_ofList_le_isLUB inc limit pre
    exact accepted n ys hn

/-- Every safety language containing the original property contains its safety
closure. Each actual finite cut lies below an accepted extension, and the cuts
increase to the given word, including when it is finite. -/
theorem safetyClosure_least {Q : TraceProperty Act} (safe : Q.IsSafety)
    (contains : ∀ w, P.accepts w → Q.accepts w) {w : Word Act}
    (hw : P.safetyClosure.accepts w) : Q.accepts w := by
  apply safe.limitClosed w.finiteCut w.finiteCut_mono _ w.isLUB_finiteCuts
  intro n
  obtain ⟨v, accepted, ext⟩ := hw (w.finiteCut n) (w.isLUB_finiteCuts.1 (Set.mem_range_self n))
  exact safe.prefixClosed (contains v accepted) ext

/-- Add precisely the finite words over the signature that have no accepted extension. -/
def livenessComponent (P : TraceProperty Act) : TraceProperty Act where
  sig := P.sig
  accepts w := P.accepts w ∨
    ∃ xs, w = Word.ofList xs ∧ w.Over P.sig.external ∧ ¬ P.HasExtension xs
  accepts_over := by
    rintro w (hw | ⟨_, _, over, _⟩)
    · exact P.accepts_over hw
    · exact over

theorem livenessComponent_isLive (P : TraceProperty Act) : P.livenessComponent.IsLive := by
  intro xs over
  by_cases ext : P.HasExtension xs
  · obtain ⟨w, hw, pre⟩ := ext
    exact ⟨w, Or.inl hw, pre⟩
  · exact ⟨Word.ofList xs, Or.inr ⟨xs, rfl, over, ext⟩, le_rfl⟩

theorem accepts_iff_safetyClosure_and_livenessComponent (P : TraceProperty Act) (w : Word Act) :
    P.accepts w ↔ P.safetyClosure.accepts w ∧ P.livenessComponent.accepts w := by
  refine ⟨fun hw => ⟨safetyClosure_contains hw, Or.inl hw⟩, ?_⟩
  rintro ⟨hs, hw | ⟨xs, rfl, _, dead⟩⟩
  · exact hw
  · exact (dead ((safetyClosure_accepts_ofList_iff xs).1 hs)).elim

/-- Lynch, Theorem 8.9. The two properties have the original input and output
roles, and their intersection agrees with the property on every ambient word. -/
theorem exists_safety_liveness_decomposition (P : TraceProperty Act) (nonempty : ∃ w, P.accepts w) :
    ∃ S L : TraceProperty Act, S.sig = P.sig ∧ L.sig = P.sig ∧ S.IsSafety ∧ L.IsLive ∧
      ∀ w, P.accepts w ↔ S.accepts w ∧ L.accepts w :=
  ⟨P.safetyClosure, P.livenessComponent, rfl, rfl, safetyClosure_isSafety nonempty,
    livenessComponent_isLive P, accepts_iff_safetyClosure_and_livenessComponent P⟩

end TraceProperty
end DistributedAlgorithms.IOA

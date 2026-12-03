import DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

/-!
# Lexicographic Obstruction and Snapshot-Update Invariant Preservation

This file builds directly on `BoundedLabels` (the cyclic five-symbol alphabet and
least-full-coordinate `chooseLabel` algorithm of the Gawlick–Lynch–Shavit
bounded timestamp construction verified by Petrov et al.) and establishes:

1. Symbol and label order lemmas, least-difference totality, and the exact
   lexicographic obstruction to transitivity (a shared prefix followed by a
   `{third, fourth, fifth}` cycle at a single coordinate).
2. The writer-snapshot state model `(t, nt)`, rightmost-maximum selection, and
   equivalent formulations of mixed-order transitivity.
3. The inductive reachable-state invariant (initial satisfaction and complete
   preservation under an actual `chooseLabel` snapshot step, including
   mixed-order transitivity and equality of the rightmost maximum's published
   and buffered labels).
-/

/-! ## 1. Cyclic Five-Symbol Alphabet Order Facts -/

/-- A cyclic triple of the top three symbols `(third, fourth, fifth)` up to
cyclic rotation. -/
def SymbolCycle (a b c : Symbol) : Prop :=
  (a = .third ∧ b = .fourth ∧ c = .fifth) ∨
  (a = .fourth ∧ b = .fifth ∧ c = .third) ∨
  (a = .fifth ∧ b = .third ∧ c = .fourth)

theorem Symbol.earlier_irrefl (a : Symbol) : a.earlier a = false := by
  cases a <;> rfl

theorem Symbol.earlier_trichotomy (a b : Symbol) :
    a = b ∨ a.earlier b = true ∨ b.earlier a = true := by
  cases a <;> cases b <;> simp [Symbol.earlier]

theorem Symbol.next_ne_self (s : Symbol) : s.next ≠ s := by
  cases s <;> decide

theorem Symbol.ne_first_of_earlier {a b : Symbol} (h : a.earlier b = true) : b ≠ .first := by
  cases a <;> cases b <;> simp [Symbol.earlier] at h ⊢

theorem Symbol.ne_first_of_after_second {a : Symbol} (h : Symbol.earlier .second a = true) :
    a ≠ .first := by
  cases a <;> simp [Symbol.earlier] at h ⊢

theorem Symbol.ne_first_of_next_after_second {a : Symbol}
    (h : Symbol.earlier .second a.next = true) : a ≠ .first := by
  cases a <;> simp [Symbol.next, Symbol.earlier] at h ⊢

theorem SymbolCycle.rot {a b c : Symbol} (h : SymbolCycle a b c) : SymbolCycle b c a := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [SymbolCycle]

theorem SymbolCycle.earlier_triple {a b c : Symbol} (h : SymbolCycle a b c) :
    a.earlier b = true ∧ b.earlier c = true ∧ c.earlier a = true := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem SymbolCycle.ne_first {a b c : Symbol} (h : SymbolCycle a b c) :
    a ≠ .first ∧ b ≠ .first ∧ c ≠ .first := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem SymbolCycle.after_second {a b c : Symbol} (h : SymbolCycle a b c) :
    Symbol.earlier .second a = true ∧
    Symbol.earlier .second b = true ∧
    Symbol.earlier .second c = true := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem SymbolCycle.pairwise_ne {a b c : Symbol} (h : SymbolCycle a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem Symbol.earlier_trans_or_cycle {a b c : Symbol}
    (hab : a.earlier b = true) (hbc : b.earlier c = true) :
    a.earlier c = true ∨ SymbolCycle a b c := by
  cases a <;> cases b <;> simp [Symbol.earlier] at hab
  all_goals cases c <;> simp [Symbol.earlier, SymbolCycle] at hbc ⊢

theorem Symbol.earlier_not_trans_iff_cycle {a b c : Symbol}
    (hab : a.earlier b = true) (hbc : b.earlier c = true) :
    a.earlier c = false ↔ SymbolCycle a b c := by
  constructor
  · intro hnac
    rcases Symbol.earlier_trans_or_cycle hab hbc with hac | hcyc
    · rw [hac] at hnac
      cases hnac
    · exact hcyc
  · intro hcyc
    exact Symbol.earlier_asymm (SymbolCycle.earlier_triple hcyc).2.2

/-- Key symbol dichotomy for a cycle involving `s.next`: either `s` is strictly
before `x` (with `x ≠ s.next`, forcing `s = second, x = fourth`), or `x` is
strictly before `s` and strictly after `second`. -/
theorem SymbolCycle.of_next {s x y : Symbol} (h : SymbolCycle s.next x y) :
    (s.earlier x = true ∧ x ≠ s.next) ∨
    (x.earlier s = true ∧ Symbol.earlier .second x = true) := by
  cases s <;>
    rcases h with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;>
    simp [Symbol.next, Symbol.earlier] at h1 ⊢

/-! ## 2. Lexicographic Label Comparison and Transitivity Obstruction -/

/-- Reflexive closure of the cyclic lexicographic label comparison. -/
def earlierOrEq (a b : Label n) : Prop :=
  a = b ∨ earlier a b

theorem earlier_irrefl (a : Label n) : ¬ earlier a a :=
  fun h => earlier_asymm h h

theorem earlierOrEq_refl (a : Label n) : earlierOrEq a a :=
  Or.inl rfl

theorem earlierOrEq_antisymm {a b : Label n}
    (hab : earlierOrEq a b) (hba : earlierOrEq b a) : a = b := by
  rcases hab with rfl | hab
  · rfl
  · rcases hba with rfl | hba
    · rfl
    · exact absurd hba (earlier_asymm hab)

theorem not_earlierOrEq_of_earlier {a b : Label n} (h : earlier a b) : ¬ earlierOrEq b a := by
  rintro (rfl | hba)
  · exact earlier_irrefl _ h
  · exact earlier_asymm h hba

/-- Any two distinct labels have a least coordinate at which they differ. -/
theorem exists_least_diff {a b : Label n} (hne : a ≠ b) :
    ∃ h : Fin (n - 1), (∀ i < h, a i = b i) ∧ a h ≠ b h := by
  classical
  let diffs : Finset (Fin (n - 1)) := Finset.univ.filter (fun i => a i ≠ b i)
  have hne_diffs : diffs.Nonempty := by
    by_contra hempty
    apply hne
    funext i
    by_contra hdi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩⟩
  refine ⟨diffs.min' hne_diffs, ?_, ?_⟩
  · intro i hi
    by_contra hdi
    have hmem : i ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
    exact (not_lt_of_ge (Finset.min'_le diffs i hmem)) hi
  · exact (Finset.mem_filter.mp (Finset.min'_mem diffs hne_diffs)).2

theorem earlier_trichotomy (a b : Label n) : a = b ∨ earlier a b ∨ earlier b a := by
  by_cases h : a = b
  · exact Or.inl h
  · obtain ⟨k, hpre, hdiff⟩ := exists_least_diff h
    rcases Symbol.earlier_trichotomy (a k) (b k) with heq | hab | hba
    · exact absurd heq hdiff
    · exact Or.inr (Or.inl ⟨k, hpre, hab⟩)
    · exact Or.inr (Or.inr ⟨k, fun i hi => (hpre i hi).symm, hba⟩)

theorem earlierOrEq_total (a b : Label n) : earlierOrEq a b ∨ earlierOrEq b a := by
  rcases earlier_trichotomy a b with rfl | hab | hba
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr hab)
  · exact Or.inr (Or.inr hba)

theorem earlier_iff_not_earlierOrEq {a b : Label n} : earlier a b ↔ ¬ earlierOrEq b a := by
  constructor
  · exact not_earlierOrEq_of_earlier
  · intro h
    rcases earlier_trichotomy a b with rfl | hab | hba
    · exact absurd (Or.inl rfl) h
    · exact hab
    · exact absurd (Or.inr hba) h

/-- Lexicographic transitivity obstruction for strict `earlier`: either `earlier a c`
holds or all three labels share a common prefix before a single coordinate where
their symbols form a `{third, fourth, fifth}` cycle. -/
theorem earlier_trans_or_cycle {a b c : Label n}
    (hab : earlier a b) (hbc : earlier b c) :
    earlier a c ∨
      ∃ h : Fin (n - 1), (∀ k < h, a k = b k ∧ b k = c k) ∧ SymbolCycle (a h) (b h) (c h) := by
  obtain ⟨i, hi_eq, hi_lt⟩ := hab
  obtain ⟨j, hj_eq, hj_lt⟩ := hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · left
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      rw [hi_eq k hk, hj_eq k (lt_trans hk hij)]
    · rw [← hj_eq i hij]
      exact hi_lt
  · rcases Symbol.earlier_trans_or_cycle hi_lt hj_lt with hac | hcyc
    · left
      refine ⟨i, ?_, hac⟩
      intro k hk
      rw [hi_eq k hk, hj_eq k hk]
    · right
      exact ⟨i, fun k hk => ⟨hi_eq k hk, hj_eq k hk⟩, hcyc⟩
  · left
    refine ⟨j, ?_, ?_⟩
    · intro k hk
      rw [hi_eq k (lt_trans hk hji), hj_eq k hk]
    · rw [hi_eq j hji]
      exact hj_lt

theorem earlier_not_trans_obstruction {a b c : Label n}
    (hab : earlier a b) (hbc : earlier b c) (hnac : ¬ earlier a c) :
    ∃ h : Fin (n - 1), (∀ k < h, a k = b k ∧ b k = c k) ∧ SymbolCycle (a h) (b h) (c h) := by
  rcases earlier_trans_or_cycle hab hbc with hac | hcyc
  · exact absurd hac hnac
  · exact hcyc

theorem earlierOrEq_not_trans_obstruction {a b c : Label n}
    (hab : earlierOrEq a b) (hbc : earlierOrEq b c) (hnac : ¬ earlierOrEq a c) :
    ∃ h : Fin (n - 1), (∀ k < h, a k = b k ∧ b k = c k) ∧ SymbolCycle (a h) (b h) (c h) := by
  rcases hab with rfl | hab
  · exact absurd hbc hnac
  · rcases hbc with rfl | hbc
    · exact absurd (Or.inr hab) hnac
    · exact earlier_not_trans_obstruction hab hbc (fun hac => hnac (Or.inr hac))

theorem cycle_gives_earlier_triple {a b c : Label n} {h : Fin (n - 1)}
    (hpre1 : ∀ k < h, a k = b k) (hpre2 : ∀ k < h, b k = c k)
    (hcyc : SymbolCycle (a h) (b h) (c h)) :
    earlier a b ∧ earlier b c ∧ earlier c a := by
  obtain ⟨hab, hbc, hca⟩ := SymbolCycle.earlier_triple hcyc
  refine ⟨⟨h, hpre1, hab⟩, ⟨h, hpre2, hbc⟩, ⟨h, ?_, hca⟩⟩
  intro k hk
  exact (hpre2 k hk).symm.trans (hpre1 k hk).symm

/-- Global transitivity fails whenever labels have at least one coordinate (`2 ≤ n`). -/
theorem earlier_not_global_transitive {n : Nat} (hn : 2 ≤ n) :
    ¬ (∀ a b c : Label n, earlier a b → earlier b c → earlier a c) := by
  intro htrans
  let h0 : Fin (n - 1) := ⟨0, by omega⟩
  let a : Label n := fun _ => .third
  let b : Label n := fun _ => .fourth
  let c : Label n := fun _ => .fifth
  have hvac : ∀ i : Fin (n - 1), i < h0 → False := by
    intro i hi
    have : i.val < 0 := hi
    omega
  have hab : earlier a b := ⟨h0, fun i hi => False.elim (hvac i hi), rfl⟩
  have hbc : earlier b c := ⟨h0, fun i hi => False.elim (hvac i hi), rfl⟩
  have hca : earlier c a := ⟨h0, fun i hi => False.elim (hvac i hi), rfl⟩
  exact earlier_asymm (htrans a b c hab hbc) hca

/-! ## 3. Prefixes, `advance`, and Fullness Counting Lemmas -/

/-- Capacity threshold `n - (h + 1)` for zero-indexed coordinate `h`. -/
def cap (n : Nat) (h : Fin (n - 1)) : Nat :=
  n - (h.val + 1)

/-- Agreement strictly before coordinate `h` (vacuously true when `h.val = 0`). -/
def agreeBefore (a b : Label n) (h : Fin (n - 1)) : Prop :=
  ∀ j : Fin (n - 1), j < h → a j = b j

/-- Agreement through coordinate `h` (inclusive). -/
def agreeThrough (a b : Label n) (h : Fin (n - 1)) : Prop :=
  ∀ j : Fin (n - 1), j ≤ h → a j = b j

theorem agreeBefore_refl (a : Label n) (h : Fin (n - 1)) : agreeBefore a a h :=
  fun _ _ => rfl

theorem agreeBefore_symm {a b : Label n} {h : Fin (n - 1)} (hab : agreeBefore a b h) :
    agreeBefore b a h :=
  fun j hj => (hab j hj).symm

theorem agreeBefore_trans {a b c : Label n} {h : Fin (n - 1)}
    (hab : agreeBefore a b h) (hbc : agreeBefore b c h) : agreeBefore a c h :=
  fun j hj => (hab j hj).trans (hbc j hj)

theorem agreeBefore_zero (a b : Label n) {h : Fin (n - 1)} (h0 : h.val = 0) :
    agreeBefore a b h := by
  intro j hj
  have : j.val < h.val := hj
  omega

theorem agreeThrough_refl (a : Label n) (h : Fin (n - 1)) : agreeThrough a a h :=
  fun _ _ => rfl

theorem agreeThrough_imp_agreeBefore {a b : Label n} {h : Fin (n - 1)}
    (hab : agreeThrough a b h) : agreeBefore a b h :=
  fun j hj => hab j (le_of_lt hj)

theorem agreeBefore_iff_agreeThrough_pred {a b : Label n} {h : Fin (n - 1)} (hpos : 0 < h.val) :
    agreeBefore a b h ↔ agreeThrough a b ⟨h.val - 1, by omega⟩ := by
  constructor
  · intro hab j hj
    apply hab j
    change j.val < h.val
    have : j.val ≤ h.val - 1 := hj
    omega
  · intro hab j hj
    apply hab j
    change j.val ≤ h.val - 1
    have : j.val < h.val := hj
    omega

theorem advance_lt (base : Label n) (h i : Fin (n - 1)) (hi : i < h) :
    advance base h i = base i := by
  simp [advance, hi]

theorem advance_eq (base : Label n) (h : Fin (n - 1)) :
    advance base h h = (base h).next := by
  simp [advance]

theorem advance_gt (base : Label n) (h i : Fin (n - 1)) (hi : h < i) :
    advance base h i = .first := by
  have h1 : ¬ i < h := not_lt_of_gt hi
  have h2 : i ≠ h := ne_of_gt hi
  simp [advance, h1, h2]

theorem advance_agreeBefore (base : Label n) (h : Fin (n - 1)) :
    agreeBefore (advance base h) base h :=
  fun i hi => advance_lt base h i hi

theorem advance_injective {base : Label n} {h₁ h₂ : Fin (n - 1)}
    (heq : advance base h₁ = advance base h₂) : h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · have hval := congrFun heq h₁
    rw [advance_eq, advance_lt base h₂ h₁ hlt] at hval
    exact absurd hval (Symbol.next_ne_self (base h₁))
  · rfl
  · have hval := congrFun heq h₂
    rw [advance_lt base h₁ h₂ hgt, advance_eq] at hval
    exact absurd hval.symm (Symbol.next_ne_self (base h₂))

theorem chooseLabel_eq_self {all : Fin n → Label n} {actor winner : Fin n}
    (same : actor = winner) : chooseLabel all actor winner = all actor := by
  unfold chooseLabel
  rw [dite_eq_left same]

theorem chooseLabel_eq_advance {all : Fin n → Label n} {actor winner : Fin n}
    (other : actor ≠ winner) :
    chooseLabel all actor winner = advance (all winner) (fullCoordinate all other) := by
  unfold chooseLabel
  rw [dite_eq_right other]

/-- All writers whose published label agrees with `base` strictly before `h`. -/
noncomputable def agreeBeforeAll (t : Fin n → Label n) (base : Label n)
    (h : Fin (n - 1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p => agreeBefore (t p) base h)

/-- Writers other than `excl` whose published label agrees with `base` strictly before `h`. -/
noncomputable def agreeBeforeOther (t : Fin n → Label n) (excl : Fin n) (base : Label n)
    (h : Fin (n - 1)) : Finset (Fin n) := by
  classical
  exact (Finset.univ.erase excl).filter (fun p => agreeBefore (t p) base h)

theorem mem_agreeBeforeAll {t : Fin n → Label n} {base : Label n} {h : Fin (n - 1)} {p : Fin n} :
    p ∈ agreeBeforeAll t base h ↔ agreeBefore (t p) base h := by
  classical
  simp [agreeBeforeAll]

theorem mem_agreeBeforeOther {t : Fin n → Label n} {excl p : Fin n} {base : Label n}
    {h : Fin (n - 1)} :
    p ∈ agreeBeforeOther t excl base h ↔ p ≠ excl ∧ agreeBefore (t p) base h := by
  classical
  simp [agreeBeforeOther]

theorem mem_agreeing {all : Fin n → Label n} {actor winner p : Fin n} {h : Fin (n - 1)} :
    p ∈ agreeing all actor winner h ↔ p ≠ actor ∧ agreeThrough (all p) (all winner) h := by
  classical
  simp [agreeing, agreeThrough]

/-- Because `fullCoordinate t other` is the least full coordinate, for any
positive `d ≤ fullCoordinate t other`, at most `cap n d` writers other than
`actor` agree with `t winner` strictly before `d`. -/
theorem not_full_pred_card_le (t : Fin n → Label n) {actor winner : Fin n}
    (other : actor ≠ winner) {d : Fin (n - 1)}
    (hd : d ≤ fullCoordinate t other) (hpos : 0 < d.val) :
    (agreeBeforeOther t actor (t winner) d).card ≤ cap n d := by
  let dpred : Fin (n - 1) := ⟨d.val - 1, by omega⟩
  have hdpred_lt : dpred < fullCoordinate t other := by
    have : d.val ≤ (fullCoordinate t other).val := hd
    change d.val - 1 < (fullCoordinate t other).val
    omega
  have hnotfull : ¬ full t actor winner dpred :=
    (fullCoordinate_spec t other).2 dpred hdpred_lt
  have hsub : agreeBeforeOther t actor (t winner) d ⊆ agreeing t actor winner dpred := by
    intro p hp
    rw [mem_agreeBeforeOther] at hp
    rw [mem_agreeing]
    exact ⟨hp.1, (agreeBefore_iff_agreeThrough_pred hpos).mp hp.2⟩
  have hcard : (agreeBeforeOther t actor (t winner) d).card ≤
      (agreeing t actor winner dpred).card := Finset.card_le_card hsub
  have hd_lt : d.val < n - 1 := d.isLt
  have hnotfull' : ¬ (n - (dpred.val + 1) ≤ (agreeing t actor winner dpred).card) := hnotfull
  change ¬ (n - (d.val - 1 + 1) ≤ (agreeing t actor winner dpred).card) at hnotfull'
  unfold cap
  omega

/-- If `t winner d ≠ .first` (with `d ≤ fullCoordinate t other`) and strictly more
than `cap n d` published labels agree with `t winner` before `d`, then `actor`'s
own published label must agree with `t winner` before `d`. -/
theorem actor_agreeBefore_of_base_ne_first (t : Fin n → Label n) {actor winner : Fin n}
    (other : actor ≠ winner)
    (hcnt : ∀ m : Fin (n - 1), t winner m ≠ .first →
      cap n m < (agreeBeforeAll t (t winner) m).card)
    {d : Fin (n - 1)} (hd : d ≤ fullCoordinate t other) (hne : t winner d ≠ .first) :
    agreeBefore (t actor) (t winner) d := by
  by_cases h0 : d.val = 0
  · exact agreeBefore_zero _ _ h0
  · have hpos : 0 < d.val := by omega
    have hle := not_full_pred_card_le t other hd hpos
    have hgt := hcnt d hne
    by_contra hna
    have hsub : agreeBeforeAll t (t winner) d ⊆ agreeBeforeOther t actor (t winner) d := by
      intro p hp
      rw [mem_agreeBeforeAll] at hp
      rw [mem_agreeBeforeOther]
      refine ⟨?_, hp⟩
      rintro rfl
      exact hna hp
    have hcard := Finset.card_le_card hsub
    omega

/-- At `h = fullCoordinate t other`, any other writer `j ≠ actor` whose published
label agrees with `t winner` strictly before `h` must also agree with `t winner`
through `h`. -/
theorem other_agreeThrough_of_agreeBefore_full (t : Fin n → Label n) {actor winner j : Fin n}
    (other : actor ≠ winner) (hj : j ≠ actor)
    (hagree : agreeBefore (t j) (t winner) (fullCoordinate t other)) :
    agreeThrough (t j) (t winner) (fullCoordinate t other) := by
  let h := fullCoordinate t other
  have htjh : t j h = t winner h := by
    by_contra hneq
    have hj_not_mem : j ∉ agreeing t actor winner h := by
      intro hmem
      rw [mem_agreeing] at hmem
      exact hneq (hmem.2 h (le_refl h))
    have hfull : cap n h ≤ (agreeing t actor winner h).card :=
      (fullCoordinate_spec t other).1
    by_cases h0 : h.val = 0
    · have hsub1 : agreeing t actor winner h ⊆ Finset.univ.erase actor := by
        intro p hp
        rw [mem_agreeing] at hp
        exact Finset.mem_erase.mpr ⟨hp.1, Finset.mem_univ p⟩
      have hj_mem : j ∈ Finset.univ.erase actor :=
        Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hlt1 : (agreeing t actor winner h).card < (Finset.univ.erase actor).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun heq =>
          hj_not_mem (heq ▸ hj_mem)⟩)
      have hsub2 : Finset.univ.erase actor ⊆ (Finset.univ : Finset (Fin n)) :=
        fun p _ => Finset.mem_univ p
      have ha_not : actor ∉ Finset.univ.erase actor := by simp
      have hlt2 : (Finset.univ.erase actor).card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, fun heq =>
          ha_not (heq.symm ▸ Finset.mem_univ actor)⟩)
      have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
      have hcap : cap n h = n - 1 := by simp [cap, h0]
      omega
    · have hpos : 0 < h.val := by omega
      have hle := not_full_pred_card_le t other (le_refl h) hpos
      have hsub : agreeing t actor winner h ⊆ agreeBeforeOther t actor (t winner) h := by
        intro p hp
        rw [mem_agreeing] at hp
        rw [mem_agreeBeforeOther]
        exact ⟨hp.1, agreeThrough_imp_agreeBefore hp.2⟩
      have hj_mem : j ∈ agreeBeforeOther t actor (t winner) h :=
        mem_agreeBeforeOther.mpr ⟨hj, hagree⟩
      have hlt : (agreeing t actor winner h).card <
          (agreeBeforeOther t actor (t winner) h).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
          hj_not_mem (heq ▸ hj_mem)⟩)
      omega
  intro r hr
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact hagree r hlt
  · exact htjh

/-! ## 4. Snapshot Register State, Rightmost Maximum, and Mixed Order -/

/-- State of the `n`-writer bounded timestamp snapshot register:
`t` holds the published labels and `nt` holds each writer's single buffer. -/
structure State (n : Nat) where
  t : Fin n → Label n
  nt : Fin n → Label n

/-- Initial state: all published and buffered labels are `zeroLabel`. -/
def initState (n : Nat) : State n where
  t := fun _ => zeroLabel
  nt := fun _ => zeroLabel

/-- Pointwise single-writer update helper. -/
def updateSlot (f : Fin n → Label n) (actor : Fin n) (lbl : Label n) : Fin n → Label n :=
  fun i => if i = actor then lbl else f i

/-- Writer snapshot step: updates only `actor`'s buffer to `chooseLabel s.t actor winner`. -/
noncomputable def snapshotStep (s : State n) (actor winner : Fin n) : State n where
  t := s.t
  nt := updateSlot s.nt actor (chooseLabel s.t actor winner)

/-- Writer publication step: updates only `actor`'s published label to its own buffer. -/
def publishStep (s : State n) (actor : Fin n) : State n where
  t := updateSlot s.t actor (s.nt actor)
  nt := s.nt

theorem snapshotStep_nt_self (s : State n) (actor winner : Fin n) :
    (snapshotStep s actor winner).nt actor = chooseLabel s.t actor winner := by
  simp [snapshotStep, updateSlot]

theorem snapshotStep_nt_ne {s : State n} {actor winner i : Fin n} (hi : i ≠ actor) :
    (snapshotStep s actor winner).nt i = s.nt i := by
  simp [snapshotStep, updateSlot, hi]

theorem snapshotStep_same_eq {s : State n} {winner : Fin n}
    (hwbuf : s.nt winner = s.t winner) :
    snapshotStep s winner winner = s := by
  cases s with
  | mk t nt =>
    simp only [snapshotStep]
    congr 1
    funext i
    by_cases hi : i = winner
    · subst hi
      simpa [updateSlot, chooseLabel_eq_self rfl] using hwbuf.symm
    · simp [updateSlot, hi]

/-- `winner` is the rightmost writer maximizing `t` under `earlierOrEq`. -/
def IsRightmostMax (t : Fin n → Label n) (winner : Fin n) : Prop :=
  (∀ i : Fin n, earlierOrEq (t i) (t winner)) ∧
  (∀ i : Fin n, t i = t winner → i ≤ winner)

theorem IsRightmostMax.unique {t : Fin n → Label n} {w₁ w₂ : Fin n}
    (h₁ : IsRightmostMax t w₁) (h₂ : IsRightmostMax t w₂) : w₁ = w₂ := by
  have heq : t w₁ = t w₂ := earlierOrEq_antisymm (h₂.1 w₁) (h₁.1 w₂)
  exact le_antisymm (h₂.2 w₁ heq) (h₁.2 w₂ heq.symm)

/-- Whenever `0 < n` and `earlierOrEq` is transitive on the published vector `t`,
a rightmost maximum exists. -/
theorem exists_isRightmostMax {t : Fin n → Label n} (hn : 0 < n)
    (htrans : ∀ i j k : Fin n,
      earlierOrEq (t i) (t j) → earlierOrEq (t j) (t k) → earlierOrEq (t i) (t k)) :
    ∃ w : Fin n, IsRightmostMax t w := by
  suffices h : ∀ m : Nat, 0 < m → m ≤ n →
      ∃ w : Fin n, w.val < m ∧
        (∀ i : Fin n, i.val < m → earlierOrEq (t i) (t w)) ∧
        (∀ i : Fin n, i.val < m → t i = t w → i ≤ w) by
    obtain ⟨w, _, hmax, hright⟩ := h n hn (le_refl n)
    exact ⟨w, fun i => hmax i i.isLt, fun i heq => hright i i.isLt heq⟩
  intro m
  induction m with
  | zero =>
    intro h0 _
    omega
  | succ k ih =>
    intro _ hle
    by_cases hk : k = 0
    · refine ⟨⟨0, by omega⟩, by omega, ?_, ?_⟩
      · intro i hi
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by change i.val = 0; omega)
        subst i
        exact Or.inl rfl
      · intro i hi _
        change i.val ≤ 0
        omega
    · obtain ⟨w, hw_lt, hmax_k, hright_k⟩ := ih (by omega) (by omega)
      let a : Fin n := ⟨k, by omega⟩
      rcases earlier_trichotomy (t a) (t w) with heq | hlt | hgt
      · refine ⟨a, by simp [a], ?_, ?_⟩
        · intro i hi
          by_cases hik : i.val = k
          · have hia : i = a := Fin.ext hik
            subst hia
            exact Or.inl rfl
          · have hi_lt : i.val < k := by omega
            have hle_iw := hmax_k i hi_lt
            rw [← heq] at hle_iw
            exact hle_iw
        · intro i hi _
          change i.val ≤ k
          omega
      · refine ⟨w, by omega, ?_, ?_⟩
        · intro i hi
          by_cases hik : i.val = k
          · have hia : i = a := Fin.ext hik
            subst hia
            exact Or.inr hlt
          · exact hmax_k i (by omega)
        · intro i hi heq_iw
          by_cases hik : i.val = k
          · have hia : i = a := Fin.ext hik
            subst hia
            rw [heq_iw] at hlt
            exact absurd hlt (earlier_irrefl _)
          · exact hright_k i (by omega) heq_iw
      · refine ⟨a, by simp [a], ?_, ?_⟩
        · intro i hi
          by_cases hik : i.val = k
          · have hia : i = a := Fin.ext hik
            subst hia
            exact Or.inl rfl
          · exact htrans i w a (hmax_k i (by omega)) (Or.inr hgt)
        · intro i hi _
          change i.val ≤ k
          omega

/-- Select either the published (`false`) or buffered (`true`) label of writer `i`. -/
def State.labelOf (s : State n) (i : Fin n) (isBuf : Bool) : Label n :=
  if isBuf then s.nt i else s.t i

/-- Select one label (published or buffered) per writer according to `choice`. -/
def State.pick (s : State n) (choice : Fin n → Bool) (i : Fin n) : Label n :=
  s.labelOf i (choice i)

theorem State.labelOf_winner {s : State n} {winner : Fin n} (b : Bool)
    (hwbuf : s.nt winner = s.t winner) :
    s.labelOf winner b = s.t winner := by
  cases b
  · rfl
  · exact hwbuf

theorem snapshotStep_labelOf_other {s : State n} {actor winner p : Fin n} {bp : Bool}
    (h : p ≠ actor ∨ bp = false) :
    (snapshotStep s actor winner).labelOf p bp = s.labelOf p bp := by
  cases bp
  · rfl
  · rcases h with hne | hfalse
    · simp [snapshotStep, State.labelOf, updateSlot, hne]
    · cases hfalse

theorem snapshotStep_labelOf_actor_buf (s : State n) (actor winner : Fin n) :
    (snapshotStep s actor winner).labelOf actor true = chooseLabel s.t actor winner := by
  simp [snapshotStep, State.labelOf, updateSlot]

/-- Mixed-order transitivity: choosing at most one label (published or buffered)
from each writer makes `earlierOrEq` transitive. -/
def MixedTransitive (s : State n) : Prop :=
  ∀ (choice : Fin n → Bool) (i j k : Fin n),
    earlierOrEq (s.pick choice i) (s.pick choice j) →
    earlierOrEq (s.pick choice j) (s.pick choice k) →
    earlierOrEq (s.pick choice i) (s.pick choice k)

/-- Equivalent triple formulation: any triple of published/buffered labels not
mixing a writer's own published and buffered labels is transitive. -/
def MixedTripleTransitive (s : State n) : Prop :=
  ∀ (i j k : Fin n) (bi bj bk : Bool),
    (i = j → bi = bj) → (j = k → bj = bk) → (i = k → bi = bk) →
    earlierOrEq (s.labelOf i bi) (s.labelOf j bj) →
    earlierOrEq (s.labelOf j bj) (s.labelOf k bk) →
    earlierOrEq (s.labelOf i bi) (s.labelOf k bk)

/-- Equivalent obstruction formulation: no three pairwise distinct writers (each
choosing either its published or buffered label) share a prefix before `d` and
form a `SymbolCycle` at `d`. -/
def NoMixedCycle (s : State n) : Prop :=
  ∀ (i j k : Fin n) (bi bj bk : Bool) (d : Fin (n - 1)),
    i ≠ j → j ≠ k → i ≠ k →
    agreeBefore (s.labelOf i bi) (s.labelOf j bj) d →
    agreeBefore (s.labelOf j bj) (s.labelOf k bk) d →
    ¬ SymbolCycle (s.labelOf i bi d) (s.labelOf j bj d) (s.labelOf k bk d)

theorem mixedTransitive_imp_triple {s : State n} (h : MixedTransitive s) :
    MixedTripleTransitive s := by
  intro i j k bi bj bk hij hjk hik hab hbc
  let choice : Fin n → Bool :=
    fun x => if x = i then bi else if x = j then bj else if x = k then bk else false
  have hci : choice i = bi := by simp [choice]
  have hcj : choice j = bj := by
    by_cases hji : j = i
    · simp [choice, hji, hij hji.symm]
    · simp [choice, hji]
  have hck : choice k = bk := by
    by_cases hki : k = i
    · simp [choice, hki, hik hki.symm]
    · by_cases hkj : k = j
      · change (if k = i then bi else if k = j then bj else if k = k then bk else false) = bk
        rw [ite_eq_right hki, ite_eq_left hkj]
        exact hjk hkj.symm
      · simp [choice, hki, hkj]
  have hres := h choice i j k
  simp only [State.pick, hci, hcj, hck] at hres
  exact hres hab hbc

theorem mixedTripleTransitive_imp_noMixedCycle {s : State n} (h : MixedTripleTransitive s) :
    NoMixedCycle s := by
  intro i j k bi bj bk d hij hjk hik hpre1 hpre2 hcyc
  obtain ⟨hab, hbc, hca⟩ := cycle_gives_earlier_triple hpre1 hpre2 hcyc
  have hac : earlierOrEq (s.labelOf i bi) (s.labelOf k bk) :=
    h i j k bi bj bk
      (fun eq => absurd eq hij) (fun eq => absurd eq hjk) (fun eq => absurd eq hik)
      (Or.inr hab) (Or.inr hbc)
  exact not_earlierOrEq_of_earlier hca hac

theorem noMixedCycle_imp_mixedTransitive {s : State n} (h : NoMixedCycle s) :
    MixedTransitive s := by
  intro choice i j k hab hbc
  by_contra hnac
  obtain ⟨d, hpre, hcyc⟩ := earlierOrEq_not_trans_obstruction hab hbc hnac
  obtain ⟨hne1, hne2, hne3⟩ := SymbolCycle.pairwise_ne hcyc
  have hij : i ≠ j := fun eq => hne1 (by subst eq; rfl)
  have hjk : j ≠ k := fun eq => hne2 (by subst eq; rfl)
  have hik : i ≠ k := fun eq => hne3 (by subst eq; rfl)
  exact h i j k (choice i) (choice j) (choice k) d hij hjk hik
    (fun r hr => (hpre r hr).1) (fun r hr => (hpre r hr).2) hcyc

theorem mixedTransitive_iff_triple (s : State n) :
    MixedTransitive s ↔ MixedTripleTransitive s :=
  ⟨mixedTransitive_imp_triple,
   fun h => noMixedCycle_imp_mixedTransitive (mixedTripleTransitive_imp_noMixedCycle h)⟩

theorem mixedTransitive_iff_noMixedCycle (s : State n) :
    MixedTransitive s ↔ NoMixedCycle s :=
  ⟨fun h => mixedTripleTransitive_imp_noMixedCycle (mixedTransitive_imp_triple h),
   noMixedCycle_imp_mixedTransitive⟩

theorem MixedTransitive.published_transitive {s : State n} (h : MixedTransitive s) :
    ∀ i j k : Fin n,
      earlierOrEq (s.t i) (s.t j) →
      earlierOrEq (s.t j) (s.t k) →
      earlierOrEq (s.t i) (s.t k) :=
  fun i j k => h (fun _ => false) i j k

/-! ## 5. Reachable-State Invariants for Snapshot Preservation -/

/-- Invariant 1: any buffer strictly greater than `base = t[winner]` is
`advance base m` at some coordinate `m`. -/
def BufferGtBase (s : State n) (winner : Fin n) : Prop :=
  ∀ i : Fin n, earlier (s.t winner) (s.nt i) → ∃ m : Fin (n - 1), s.nt i = advance (s.t winner) m

/-- Invariant 2: any buffer at most `base` agrees with `base` through every
coordinate at which its own published label agrees with `base`. -/
def BufferLeBaseAgree (s : State n) (winner : Fin n) : Prop :=
  ∀ i : Fin n, earlierOrEq (s.nt i) (s.t winner) →
    ∀ k : Fin (n - 1), agreeThrough (s.t i) (s.t winner) k → agreeThrough (s.nt i) (s.t winner) k

/-- Invariant 3: any buffer agreeing with `base` before `h` whose symbol `h` is
strictly after `second` has its own published label agreeing with `base` before `h`. -/
def BufferAfterSecondAgree (s : State n) (winner : Fin n) : Prop :=
  ∀ (i : Fin n) (h : Fin (n - 1)),
    agreeBefore (s.nt i) (s.t winner) h →
    Symbol.earlier .second (s.nt i h) = true →
    agreeBefore (s.t i) (s.t winner) h

/-- Invariant 4: if writer `i`'s buffer is `advance base h`, at least `cap n h`
published labels from other writers agree with `base` before `h`. -/
def BufferAdvanceCount (s : State n) (winner : Fin n) : Prop :=
  ∀ (i : Fin n) (h : Fin (n - 1)),
    s.nt i = advance (s.t winner) h →
    cap n h ≤ (agreeBeforeOther s.t i (s.t winner) h).card

/-- Invariant 5: at any nonfirst symbol of `base` at `h`, strictly more than
`cap n h` published labels agree with `base` before `h`. -/
def BaseNonFirstCount (s : State n) (winner : Fin n) : Prop :=
  ∀ h : Fin (n - 1),
    s.t winner h ≠ .first →
    cap n h < (agreeBeforeAll s.t (s.t winner) h).card

/-- Equivalent form of `BaseNonFirstCount` counting writers other than `winner`. -/
theorem baseNonFirstCount_iff_other (s : State n) (winner : Fin n) :
    BaseNonFirstCount s winner ↔
      ∀ h : Fin (n - 1), s.t winner h ≠ .first →
        cap n h ≤ (agreeBeforeOther s.t winner (s.t winner) h).card := by
  constructor <;> intro H h hne
  · have hlt := H h hne
    have hw : winner ∈ agreeBeforeAll s.t (s.t winner) h :=
      mem_agreeBeforeAll.mpr (agreeBefore_refl _ _)
    have heq : agreeBeforeOther s.t winner (s.t winner) h =
        (agreeBeforeAll s.t (s.t winner) h).erase winner := by
      ext p
      simp [mem_agreeBeforeOther, mem_agreeBeforeAll]
    rw [heq]
    have hcard := Finset.card_erase_add_one hw
    omega
  · have hle := H h hne
    have hw : winner ∈ agreeBeforeAll s.t (s.t winner) h :=
      mem_agreeBeforeAll.mpr (agreeBefore_refl _ _)
    have heq : agreeBeforeOther s.t winner (s.t winner) h =
        (agreeBeforeAll s.t (s.t winner) h).erase winner := by
      ext p
      simp [mem_agreeBeforeOther, mem_agreeBeforeAll]
    rw [heq] at hle
    have hcard := Finset.card_erase_add_one hw
    omega

/-- Full incoming reachable-state invariant relative to the rightmost maximum `winner`. -/
structure ReachableInvAt (s : State n) (winner : Fin n) : Prop where
  rightmostMax : IsRightmostMax s.t winner
  winnerBufEq : s.nt winner = s.t winner
  mixedTrans : MixedTransitive s
  bufferGtBase : BufferGtBase s winner
  bufferLeBaseAgree : BufferLeBaseAgree s winner
  bufferAfterSecondAgree : BufferAfterSecondAgree s winner
  bufferAdvanceCount : BufferAdvanceCount s winner
  baseNonFirstCount : BaseNonFirstCount s winner

/-- Winner-independent reachable-state invariant. -/
def ReachableInv (s : State n) : Prop :=
  ∃ winner : Fin n, ReachableInvAt s winner

/-! ## 6. Initial State Satisfaction -/

theorem initState_isRightmostMax {n : Nat} (hn : 0 < n) :
    IsRightmostMax (initState n).t ⟨n - 1, by omega⟩ := by
  refine ⟨fun _ => Or.inl rfl, fun i _ => ?_⟩
  change i.val ≤ n - 1
  have := i.isLt
  omega

theorem initState_reachableInvAt {n : Nat} (hn : 0 < n) :
    ReachableInvAt (initState n) ⟨n - 1, by omega⟩ where
  rightmostMax := initState_isRightmostMax hn
  winnerBufEq := rfl
  mixedTrans := by
    intro choice i j k _ _
    dsimp only [State.pick, State.labelOf, initState]
    cases choice i <;> cases choice k <;> exact Or.inl rfl
  bufferGtBase := by
    intro i h
    exact absurd h (earlier_irrefl zeroLabel)
  bufferLeBaseAgree := by
    intro _ _ _ _ _ _
    rfl
  bufferAfterSecondAgree := by
    intro _ _ _ _ _ _
    rfl
  bufferAdvanceCount := by
    intro i m h
    have hm := congrFun h m
    rw [advance_eq] at hm
    cases hm
  baseNonFirstCount := by
    intro m h
    exact absurd rfl h

theorem initState_reachableInv {n : Nat} (hn : 0 < n) : ReachableInv (initState n) :=
  ⟨⟨n - 1, by omega⟩, initState_reachableInvAt hn⟩

/-! ## 7. Snapshot Update Preservation Proof -/

theorem snapshotStep_preserves_bufferGtBase
    {s : State n} {actor winner : Fin n}
    (other : actor ≠ winner)
    (hgt : BufferGtBase s winner) :
    BufferGtBase (snapshotStep s actor winner) winner := by
  intro i hgt_i
  by_cases hi : i = actor
  · subst i
    rw [snapshotStep_nt_self, chooseLabel_eq_advance other]
    exact ⟨fullCoordinate s.t other, rfl⟩
  · rw [snapshotStep_nt_ne hi] at hgt_i ⊢
    exact hgt i hgt_i

theorem snapshotStep_preserves_bufferLeBaseAgree
    {s : State n} {actor winner : Fin n}
    (other : actor ≠ winner)
    (hle : BufferLeBaseAgree s winner) :
    BufferLeBaseAgree (snapshotStep s actor winner) winner := by
  intro i hle_i k hthr
  by_cases hi : i = actor
  · subst i
    rw [snapshotStep_nt_self, chooseLabel_eq_advance other] at hle_i
    exact absurd hle_i (not_earlierOrEq_of_earlier (advance_after (s.t winner) _))
  · rw [snapshotStep_nt_ne hi] at hle_i ⊢
    exact hle i hle_i k hthr

theorem snapshotStep_preserves_bufferAfterSecondAgree
    {s : State n} {actor winner : Fin n}
    (other : actor ≠ winner)
    (hafter : BufferAfterSecondAgree s winner)
    (hnonfirst : BaseNonFirstCount s winner) :
    BufferAfterSecondAgree (snapshotStep s actor winner) winner := by
  intro i d hpre hgt2
  by_cases hi : i = actor
  · subst i
    rw [snapshotStep_nt_self, chooseLabel_eq_advance other] at hpre hgt2
    let h := fullCoordinate s.t other
    rcases lt_trichotomy d h with hd_lt | hd_eq | hd_gt
    · rw [advance_lt (s.t winner) h d hd_lt] at hgt2
      exact actor_agreeBefore_of_base_ne_first s.t other hnonfirst (le_of_lt hd_lt)
        (Symbol.ne_first_of_after_second hgt2)
    · subst d
      rw [advance_eq (s.t winner) h] at hgt2
      exact actor_agreeBefore_of_base_ne_first s.t other hnonfirst (le_refl h)
        (Symbol.ne_first_of_next_after_second hgt2)
    · rw [advance_gt (s.t winner) h d hd_gt] at hgt2
      simp [Symbol.earlier] at hgt2
  · rw [snapshotStep_nt_ne hi] at hpre hgt2
    exact hafter i d hpre hgt2

theorem snapshotStep_preserves_bufferAdvanceCount
    {s : State n} {actor winner : Fin n}
    (other : actor ≠ winner)
    (hadv : BufferAdvanceCount s winner) :
    BufferAdvanceCount (snapshotStep s actor winner) winner := by
  intro i m hnt
  by_cases hi : i = actor
  · subst i
    rw [snapshotStep_nt_self, chooseLabel_eq_advance other] at hnt
    have hm : fullCoordinate s.t other = m := advance_injective hnt
    subst hm
    have hfull : cap n (fullCoordinate s.t other) ≤
        (agreeing s.t actor winner (fullCoordinate s.t other)).card :=
      (fullCoordinate_spec s.t other).1
    have hsub : agreeing s.t actor winner (fullCoordinate s.t other) ⊆
        agreeBeforeOther s.t actor (s.t winner) (fullCoordinate s.t other) := by
      intro p hp
      rw [mem_agreeing] at hp
      rw [mem_agreeBeforeOther]
      exact ⟨hp.1, agreeThrough_imp_agreeBefore hp.2⟩
    exact le_trans hfull (Finset.card_le_card hsub)
  · rw [snapshotStep_nt_ne hi] at hnt
    exact hadv i m hnt

/-- Core obstruction elimination: the newly computed `advance (s.t winner) h`
cannot participate as the first element of a mixed `SymbolCycle` with any two
distinct other writers `j, k ≠ actor`. -/
private theorem no_cycle_with_newLabel
    {s : State n} {actor winner j k : Fin n} {bj bk : Bool} {d : Fin (n - 1)}
    (other : actor ≠ winner)
    (hmax : IsRightmostMax s.t winner)
    (hwbuf : s.nt winner = s.t winner)
    (hnmc : NoMixedCycle s)
    (hgt : BufferGtBase s winner)
    (hle : BufferLeBaseAgree s winner)
    (hafter : BufferAfterSecondAgree s winner)
    (hj_ne : j ≠ actor) (hjk : j ≠ k)
    (hpre1 : agreeBefore (advance (s.t winner) (fullCoordinate s.t other)) (s.labelOf j bj) d)
    (hpre2 : agreeBefore (s.labelOf j bj) (s.labelOf k bk) d) :
    ¬ SymbolCycle
        (advance (s.t winner) (fullCoordinate s.t other) d)
        (s.labelOf j bj d)
        (s.labelOf k bk d) := by
  intro hcyc
  let h := fullCoordinate s.t other
  rcases lt_trichotomy d h with hd_lt | hd_eq | hd_gt
  · have hcyc' : SymbolCycle (s.t winner d) (s.labelOf j bj d) (s.labelOf k bk d) := by
      rwa [advance_lt (s.t winner) h d hd_lt] at hcyc
    have hpre_base : agreeBefore (s.t winner) (s.labelOf j bj) d := by
      intro r hr
      have hr_lt : r < h := lt_trans hr hd_lt
      rw [← advance_lt (s.t winner) h r hr_lt]
      exact hpre1 r hr
    have hwj : winner ≠ j := by
      rintro rfl
      rw [State.labelOf_winner bj hwbuf] at hcyc'
      exact (SymbolCycle.pairwise_ne hcyc').1 rfl
    have hwk : winner ≠ k := by
      rintro rfl
      rw [State.labelOf_winner bk hwbuf] at hcyc'
      exact (SymbolCycle.pairwise_ne hcyc').2.2 rfl
    exact hnmc winner j k false bj bk d hwj hjk hwk hpre_base hpre2 hcyc'
  · subst d
    have hcyc' : SymbolCycle (s.t winner h).next (s.labelOf j bj h) (s.labelOf k bk h) := by
      rwa [advance_eq (s.t winner) h] at hcyc
    have hpre_base_b : agreeBefore (s.t winner) (s.labelOf j bj) h := by
      intro r hr
      rw [← advance_lt (s.t winner) h r hr]
      exact hpre1 r hr
    rcases SymbolCycle.of_next hcyc' with ⟨h_base_lt_b, hb_ne_next⟩ | ⟨hb_lt_base, hb_after2⟩
    · have hb_gt : earlier (s.t winner) (s.labelOf j bj) := ⟨h, hpre_base_b, h_base_lt_b⟩
      cases bj
      · exact not_earlierOrEq_of_earlier hb_gt (hmax.1 j)
      · obtain ⟨m, hm⟩ := hgt j hb_gt
        rcases lt_trichotomy m h with hm_lt | hm_eq | hm_gt
        · have hval : s.nt j h = .first := by
            rw [hm, advance_gt (s.t winner) m h hm_lt]
          exact Symbol.ne_first_of_earlier h_base_lt_b hval
        · subst m
          have hval : s.nt j h = (s.t winner h).next := by
            rw [hm, advance_eq (s.t winner) h]
          exact hb_ne_next hval
        · have hval : s.nt j h = s.t winner h := by
            rw [hm, advance_lt (s.t winner) m h hm_gt]
          change (s.t winner h).earlier (s.nt j h) = true at h_base_lt_b
          rw [hval, Symbol.earlier_irrefl] at h_base_lt_b
          cases h_base_lt_b
    · have hb_lt : earlier (s.labelOf j bj) (s.t winner) :=
        ⟨h, agreeBefore_symm hpre_base_b, hb_lt_base⟩
      have htj_pre : agreeBefore (s.t j) (s.t winner) h := by
        cases bj
        · exact agreeBefore_symm hpre_base_b
        · exact hafter j h (agreeBefore_symm hpre_base_b) hb_after2
      have htj_thr : agreeThrough (s.t j) (s.t winner) h :=
        other_agreeThrough_of_agreeBefore_full s.t other hj_ne htj_pre
      have hb_eq : s.labelOf j bj h = s.t winner h := by
        cases bj
        · exact htj_thr h (le_refl h)
        · exact hle j (Or.inr hb_lt) h htj_thr h (le_refl h)
      rw [hb_eq, Symbol.earlier_irrefl] at hb_lt_base
      cases hb_lt_base
  · rw [advance_gt (s.t winner) h d hd_gt] at hcyc
    exact (SymbolCycle.ne_first hcyc).1 rfl

/-- Mixed-order transitivity is preserved by every `chooseLabel` snapshot step
from a reachable-invariant state. -/
theorem snapshotStep_preserves_mixedTransitive
    {s : State n} {actor winner : Fin n}
    (hinv : ReachableInvAt s winner) :
    MixedTransitive (snapshotStep s actor winner) := by
  by_cases hsame : actor = winner
  · subst hsame
    rw [snapshotStep_same_eq hinv.winnerBufEq]
    exact hinv.mixedTrans
  · rw [mixedTransitive_iff_noMixedCycle]
    have hnmc : NoMixedCycle s := (mixedTransitive_iff_noMixedCycle s).mp hinv.mixedTrans
    intro i j k bi bj bk d hij hjk hik hpre1 hpre2 hcyc
    by_cases hi : i = actor ∧ bi = true
    · obtain ⟨hit, hb⟩ := hi
      subst i
      subst bi
      have hj_ne : j ≠ actor := hij.symm
      have hk_ne : k ≠ actor := hik.symm
      rw [snapshotStep_labelOf_actor_buf, chooseLabel_eq_advance hsame,
          snapshotStep_labelOf_other (Or.inl hj_ne)] at hpre1
      rw [snapshotStep_labelOf_other (Or.inl hj_ne),
          snapshotStep_labelOf_other (Or.inl hk_ne)] at hpre2
      rw [snapshotStep_labelOf_actor_buf, chooseLabel_eq_advance hsame,
          snapshotStep_labelOf_other (Or.inl hj_ne),
          snapshotStep_labelOf_other (Or.inl hk_ne)] at hcyc
      exact no_cycle_with_newLabel hsame hinv.rightmostMax hinv.winnerBufEq hnmc
        hinv.bufferGtBase hinv.bufferLeBaseAgree hinv.bufferAfterSecondAgree
        hj_ne hjk hpre1 hpre2 hcyc
    · by_cases hj : j = actor ∧ bj = true
      · obtain ⟨hit, hb⟩ := hj
        subst j
        subst bj
        have hk_ne : k ≠ actor := hjk.symm
        have hi_ne : i ≠ actor := hij
        have hpre3 : agreeBefore ((snapshotStep s actor winner).labelOf k bk)
            ((snapshotStep s actor winner).labelOf i bi) d :=
          agreeBefore_symm (agreeBefore_trans hpre1 hpre2)
        have hcyc_rot := hcyc.rot
        rw [snapshotStep_labelOf_actor_buf, chooseLabel_eq_advance hsame,
            snapshotStep_labelOf_other (Or.inl hk_ne)] at hpre2
        rw [snapshotStep_labelOf_other (Or.inl hk_ne),
            snapshotStep_labelOf_other (Or.inl hi_ne)] at hpre3
        rw [snapshotStep_labelOf_actor_buf, chooseLabel_eq_advance hsame,
            snapshotStep_labelOf_other (Or.inl hk_ne),
            snapshotStep_labelOf_other (Or.inl hi_ne)] at hcyc_rot
        exact no_cycle_with_newLabel hsame hinv.rightmostMax hinv.winnerBufEq hnmc
          hinv.bufferGtBase hinv.bufferLeBaseAgree hinv.bufferAfterSecondAgree
          hk_ne hik.symm hpre2 hpre3 hcyc_rot
      · by_cases hk : k = actor ∧ bk = true
        · obtain ⟨hit, hb⟩ := hk
          subst k
          subst bk
          have hi_ne : i ≠ actor := hik
          have hj_ne : j ≠ actor := hjk
          have hpre3 : agreeBefore ((snapshotStep s actor winner).labelOf actor true)
              ((snapshotStep s actor winner).labelOf i bi) d :=
            agreeBefore_symm (agreeBefore_trans hpre1 hpre2)
          have hcyc_rot := hcyc.rot.rot
          rw [snapshotStep_labelOf_actor_buf, chooseLabel_eq_advance hsame,
              snapshotStep_labelOf_other (Or.inl hi_ne)] at hpre3
          rw [snapshotStep_labelOf_other (Or.inl hi_ne),
              snapshotStep_labelOf_other (Or.inl hj_ne)] at hpre1
          rw [snapshotStep_labelOf_actor_buf, chooseLabel_eq_advance hsame,
              snapshotStep_labelOf_other (Or.inl hi_ne),
              snapshotStep_labelOf_other (Or.inl hj_ne)] at hcyc_rot
          exact no_cycle_with_newLabel hsame hinv.rightmostMax hinv.winnerBufEq hnmc
            hinv.bufferGtBase hinv.bufferLeBaseAgree hinv.bufferAfterSecondAgree
            hi_ne hij hpre3 hpre1 hcyc_rot
        · have hi_other : i ≠ actor ∨ bi = false := by
            cases bi
            · exact Or.inr rfl
            · exact Or.inl (fun eq => hi ⟨eq, rfl⟩)
          have hj_other : j ≠ actor ∨ bj = false := by
            cases bj
            · exact Or.inr rfl
            · exact Or.inl (fun eq => hj ⟨eq, rfl⟩)
          have hk_other : k ≠ actor ∨ bk = false := by
            cases bk
            · exact Or.inr rfl
            · exact Or.inl (fun eq => hk ⟨eq, rfl⟩)
          rw [snapshotStep_labelOf_other hi_other, snapshotStep_labelOf_other hj_other] at hpre1
          rw [snapshotStep_labelOf_other hj_other, snapshotStep_labelOf_other hk_other] at hpre2
          rw [snapshotStep_labelOf_other hi_other, snapshotStep_labelOf_other hj_other,
              snapshotStep_labelOf_other hk_other] at hcyc
          exact hnmc i j k bi bj bk d hij hjk hik hpre1 hpre2 hcyc

/-- Complete inductive preservation of `ReachableInvAt` under a snapshot step. -/
theorem snapshotStep_preserves_reachableInvAt
    {s : State n} {actor winner : Fin n}
    (hinv : ReachableInvAt s winner) :
    ReachableInvAt (snapshotStep s actor winner) winner := by
  by_cases hsame : actor = winner
  · subst hsame
    rw [snapshotStep_same_eq hinv.winnerBufEq]
    exact hinv
  · exact {
      rightmostMax := hinv.rightmostMax
      winnerBufEq := by
        rw [snapshotStep_nt_ne (Ne.symm hsame)]
        exact hinv.winnerBufEq
      mixedTrans := snapshotStep_preserves_mixedTransitive hinv
      bufferGtBase := snapshotStep_preserves_bufferGtBase hsame hinv.bufferGtBase
      bufferLeBaseAgree := snapshotStep_preserves_bufferLeBaseAgree hsame hinv.bufferLeBaseAgree
      bufferAfterSecondAgree :=
        snapshotStep_preserves_bufferAfterSecondAgree hsame hinv.bufferAfterSecondAgree
          hinv.baseNonFirstCount
      bufferAdvanceCount :=
        snapshotStep_preserves_bufferAdvanceCount hsame hinv.bufferAdvanceCount
      baseNonFirstCount := hinv.baseNonFirstCount
    }

/-- Complete inductive preservation of `ReachableInv` given only the algorithm's
actual rightmost-maximum selection `IsRightmostMax s.t winner`. -/
theorem snapshotStep_preserves_reachableInv
    {s : State n} {actor winner : Fin n}
    (hinv : ReachableInv s) (hmax : IsRightmostMax s.t winner) :
    ReachableInv (snapshotStep s actor winner) := by
  obtain ⟨w, hw⟩ := hinv
  have heq : w = winner := IsRightmostMax.unique hw.rightmostMax hmax
  subst heq
  exact ⟨w, snapshotStep_preserves_reachableInvAt hw⟩


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

/-!
# Publication-Step Invariant Preservation for Bounded Timestamps

This file builds directly on `BoundedCandidate` (which imports `BoundedLabels`)
and proves the missing publication-step preservation theorem

  `ReachableInv s → ReachableInv (publishStep s actor)`

for the actual two-label-per-writer `(t, nt)` bounded timestamp snapshot register
model, covering all winner cases:

1. Publication by the current rightmost winner (`actor = winner`, no-op by `winnerBufEq`).
2. Publication with `earlierOrEq (s.nt actor) (s.t winner)` preserving the old
   rightmost winner (`s.nt actor < s.t winner`, or `s.nt actor = s.t winner` with
   `actor ≤ winner`).
3. Publication with `s.nt actor = s.t winner` and `winner < actor`, where `actor`
   becomes the new rightmost winner with the same maximal label.
4. Publication with `earlier (s.t winner) (s.nt actor)`, where the new visible
   label rises strictly above the old maximum to `advance (s.t winner) h`
   (Petrov et al. 1996, Fig. 11).

Together with `initState_reachableInv` and `snapshotStep_preserves_reachableInv`
from `BoundedCandidate`, this yields full inductive reachability preservation and
mixed-choice transitivity for all reachable executions.
-/

/-! ## 1. Basic `publishStep` Accessors and Mixed-Order Preservation -/

theorem publishStep_t_self {n : Nat} (s : State n) (actor : Fin n) :
    (publishStep s actor).t actor = s.nt actor := by
  simp [publishStep, updateSlot]

theorem publishStep_t_ne {n : Nat} {s : State n} {actor i : Fin n} (hi : i ≠ actor) :
    (publishStep s actor).t i = s.t i := by
  simp [publishStep, updateSlot, hi]

theorem publishStep_nt {n : Nat} (s : State n) (actor : Fin n) :
    (publishStep s actor).nt = s.nt :=
  rfl

theorem publishStep_same_eq {n : Nat} {s : State n} {actor : Fin n}
    (hbuf : s.nt actor = s.t actor) :
    publishStep s actor = s := by
  cases s with
  | mk t nt =>
    simp only [publishStep]
    congr 1
    funext i
    by_cases hi : i = actor
    · rw [hi]
      simpa [updateSlot] using hbuf
    · simp [updateSlot, hi]

/-- Mixed-order transitivity is preserved unconditionally by every publication
step: any per-writer mixed choice in `publishStep s actor` equals the per-writer
mixed choice in `s` obtained by forcing `actor` to pick its buffered label. -/
theorem publishStep_preserves_mixedTransitive
    {n : Nat} {s : State n} {actor : Fin n}
    (hmix : MixedTransitive s) :
    MixedTransitive (publishStep s actor) := by
  intro choice i j k hab hbc
  let choice' : Fin n → Bool := fun x => if x = actor then true else choice x
  have hpick : ∀ x : Fin n, (publishStep s actor).pick choice x = s.pick choice' x := by
    intro x
    by_cases hx : x = actor
    · rw [hx]
      cases hc : choice actor <;>
        simp [publishStep, State.pick, State.labelOf, updateSlot, choice', hc]
    · cases hc : choice x <;>
        simp [publishStep, State.pick, State.labelOf, updateSlot, choice', hx, hc]
  rw [hpick i, hpick j] at hab
  rw [hpick j, hpick k] at hbc
  rw [hpick i, hpick k]
  exact hmix choice' i j k hab hbc

/-! ## 2. Prefix Agreement, `advance` Algebra, and Prefix-Count Lemmas -/

theorem agreeBefore_mono {n : Nat} {a b : Label n} {d h : Fin (n - 1)}
    (hab : agreeBefore a b h) (hdh : d ≤ h) : agreeBefore a b d := by
  intro r hr
  exact hab r (lt_of_lt_of_le hr hdh)

theorem advance_advance_of_lt {n : Nat} (base : Label n) {k h : Fin (n - 1)} (hkh : k < h) :
    advance (advance base h) k = advance base k := by
  funext r
  rcases lt_trichotomy r k with hrk | heq | hkr
  · rw [advance_lt _ k r hrk, advance_lt base h r (lt_trans hrk hkh), advance_lt base k r hrk]
  · rw [heq, advance_eq _ k, advance_lt base h k hkh, advance_eq base k]
  · rw [advance_gt _ k r hkr, advance_gt base k r hkr]

theorem earlier_advance_of_lt {n : Nat} (base : Label n) {k h : Fin (n - 1)} (hkh : k < h) :
    earlier (advance base h) (advance base k) := by
  refine ⟨k, ?_, ?_⟩
  · intro r hrk
    rw [advance_lt base h r (lt_trans hrk hkh), advance_lt base k r hrk]
  · rw [advance_lt base h k hkh, advance_eq base k]
    exact Symbol.earlier_next (base k)

theorem lt_of_earlier_advance {n : Nat} {base : Label n} {k h : Fin (n - 1)}
    (he : earlier (advance base h) (advance base k)) : k < h := by
  rcases lt_trichotomy k h with hlt | heq | hgt
  · exact hlt
  · rw [heq] at he
    exact absurd he (earlier_irrefl _)
  · exact absurd he (earlier_asymm (earlier_advance_of_lt base hgt))

theorem le_of_earlierOrEq_advance {n : Nat} {base : Label n} {m h : Fin (n - 1)}
    (hle : earlierOrEq (advance base m) (advance base h)) : h ≤ m := by
  rcases lt_trichotomy m h with hmh | heq | hhm
  · exact absurd hle (not_earlierOrEq_of_earlier (earlier_advance_of_lt base hmh))
  · rw [heq]
  · exact le_of_lt hhm

theorem bufferLeBaseAgree_agreeBefore
    {n : Nat} {s : State n} {winner i : Fin n} {h : Fin (n - 1)}
    (hle_inv : BufferLeBaseAgree s winner)
    (hle : earlierOrEq (s.nt i) (s.t winner))
    (hpre : agreeBefore (s.t i) (s.t winner) h) :
    agreeBefore (s.nt i) (s.t winner) h := by
  by_cases h0 : h.val = 0
  · exact agreeBefore_zero _ _ h0
  · have hpos : 0 < h.val := by omega
    have hthr : agreeThrough (s.t i) (s.t winner) ⟨h.val - 1, by omega⟩ :=
      (agreeBefore_iff_agreeThrough_pred hpos).mp hpre
    have hthr' : agreeThrough (s.nt i) (s.t winner) ⟨h.val - 1, by omega⟩ :=
      hle_inv i hle ⟨h.val - 1, by omega⟩ hthr
    exact (agreeBefore_iff_agreeThrough_pred hpos).mpr hthr'

theorem agreeBeforeAll_publish_subset_of_le
    {n : Nat} {s : State n} {actor winner : Fin n} {h : Fin (n - 1)}
    (hle_inv : BufferLeBaseAgree s winner)
    (hle_actor : earlierOrEq (s.nt actor) (s.t winner)) :
    agreeBeforeAll s.t (s.t winner) h ⊆
      agreeBeforeAll (publishStep s actor).t (s.t winner) h := by
  intro p hp
  rw [mem_agreeBeforeAll] at hp ⊢
  by_cases hpa : p = actor
  · rw [hpa] at hp ⊢
    rw [publishStep_t_self]
    exact bufferLeBaseAgree_agreeBefore hle_inv hle_actor hp
  · rw [publishStep_t_ne hpa]
    exact hp

theorem agreeBeforeOther_publish_subset_of_le
    {n : Nat} {s : State n} {actor winner excl : Fin n} {h : Fin (n - 1)}
    (hle_inv : BufferLeBaseAgree s winner)
    (hle_actor : earlierOrEq (s.nt actor) (s.t winner)) :
    agreeBeforeOther s.t excl (s.t winner) h ⊆
      agreeBeforeOther (publishStep s actor).t excl (s.t winner) h := by
  intro p hp
  rw [mem_agreeBeforeOther] at hp ⊢
  refine ⟨hp.1, ?_⟩
  by_cases hpa : p = actor
  · have hpre := hp.2
    rw [hpa] at hpre ⊢
    rw [publishStep_t_self]
    exact bufferLeBaseAgree_agreeBefore hle_inv hle_actor hpre
  · rw [publishStep_t_ne hpa]
    exact hp.2

theorem agreeBeforeAll_publish_subset_of_advance_lt
    {n : Nat} {s : State n} {actor : Fin n} {base : Label n} {h m : Fin (n - 1)}
    (hadv : s.nt actor = advance base h) (hmh : m < h) :
    agreeBeforeAll s.t base m ⊆
      agreeBeforeAll (publishStep s actor).t (advance base h) m := by
  intro p hp
  rw [mem_agreeBeforeAll] at hp ⊢
  by_cases hpa : p = actor
  · rw [hpa, publishStep_t_self, hadv]
    exact agreeBefore_refl _ _
  · rw [publishStep_t_ne hpa]
    exact agreeBefore_trans hp
      (agreeBefore_symm (agreeBefore_mono (advance_agreeBefore base h) (le_of_lt hmh)))

theorem agreeBeforeOther_publish_subset_of_advance_lt
    {n : Nat} {s : State n} {actor excl : Fin n} {base : Label n} {h m : Fin (n - 1)}
    (hadv : s.nt actor = advance base h) (hmh : m < h) :
    agreeBeforeOther s.t excl base m ⊆
      agreeBeforeOther (publishStep s actor).t excl (advance base h) m := by
  intro p hp
  rw [mem_agreeBeforeOther] at hp ⊢
  refine ⟨hp.1, ?_⟩
  by_cases hpa : p = actor
  · rw [hpa, publishStep_t_self, hadv]
    exact agreeBefore_refl _ _
  · rw [publishStep_t_ne hpa]
    exact agreeBefore_trans hp.2
      (agreeBefore_symm (agreeBefore_mono (advance_agreeBefore base h) (le_of_lt hmh)))

theorem agreeBeforeAll_publish_card_gt_of_advance_eq
    {n : Nat} {s : State n} {actor : Fin n} {base : Label n} {h : Fin (n - 1)}
    (hadv : s.nt actor = advance base h) :
    (agreeBeforeOther s.t actor base h).card <
      (agreeBeforeAll (publishStep s actor).t (advance base h) h).card := by
  have hsub : agreeBeforeOther s.t actor base h ⊆
      agreeBeforeAll (publishStep s actor).t (advance base h) h := by
    intro p hp
    rw [mem_agreeBeforeOther] at hp
    rw [mem_agreeBeforeAll, publishStep_t_ne hp.1]
    exact agreeBefore_trans hp.2 (agreeBefore_symm (advance_agreeBefore base h))
  have ha_mem : actor ∈ agreeBeforeAll (publishStep s actor).t (advance base h) h := by
    rw [mem_agreeBeforeAll, publishStep_t_self, hadv]
    exact agreeBefore_refl _ _
  have ha_not : actor ∉ agreeBeforeOther s.t actor base h := by
    rw [mem_agreeBeforeOther]
    intro hmem
    exact hmem.1 rfl
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
      rw [heq] at ha_not
      exact ha_not ha_mem⟩)

/-! ## 3. Same-Maximum Publication Cases -/

/-- Unified preservation of all eight fields whenever the published label is at
most the old maximum and the post-state rightmost maximum `w'` carries the same
maximal label `s.t winner`. -/
theorem publishStep_preserves_reachableInvAt_sameBase
    {n : Nat} {s : State n} {actor winner w' : Fin n}
    (hinv : ReachableInvAt s winner)
    (hle_actor : earlierOrEq (s.nt actor) (s.t winner))
    (hmax' : IsRightmostMax (publishStep s actor).t w')
    (hwbuf' : (publishStep s actor).nt w' = (publishStep s actor).t w')
    (hbase : (publishStep s actor).t w' = s.t winner) :
    ReachableInvAt (publishStep s actor) w' where
  rightmostMax := hmax'
  winnerBufEq := hwbuf'
  mixedTrans := publishStep_preserves_mixedTransitive hinv.mixedTrans
  bufferGtBase := by
    intro i hgt
    rw [publishStep_nt, hbase] at hgt ⊢
    exact hinv.bufferGtBase i hgt
  bufferLeBaseAgree := by
    intro i hle k hthr
    rw [publishStep_nt, hbase] at hle ⊢
    rw [hbase] at hthr
    by_cases hi : i = actor
    · rw [hi] at hthr ⊢
      rw [publishStep_t_self] at hthr
      exact hthr
    · rw [publishStep_t_ne hi] at hthr
      exact hinv.bufferLeBaseAgree i hle k hthr
  bufferAfterSecondAgree := by
    intro i h hpre hgt2
    rw [publishStep_nt, hbase] at hpre
    rw [publishStep_nt] at hgt2
    rw [hbase]
    by_cases hi : i = actor
    · rw [hi] at hpre ⊢
      rw [publishStep_t_self]
      exact hpre
    · rw [publishStep_t_ne hi]
      exact hinv.bufferAfterSecondAgree i h hpre hgt2
  bufferAdvanceCount := by
    intro i h hnt
    rw [publishStep_nt, hbase] at hnt
    rw [hbase]
    exact le_trans (hinv.bufferAdvanceCount i h hnt)
      (Finset.card_le_card (agreeBeforeOther_publish_subset_of_le hinv.bufferLeBaseAgree hle_actor))
  baseNonFirstCount := by
    intro h hne
    rw [hbase] at hne ⊢
    exact Nat.lt_of_lt_of_le (hinv.baseNonFirstCount h hne)
      (Finset.card_le_card (agreeBeforeAll_publish_subset_of_le hinv.bufferLeBaseAgree hle_actor))

/-- Case 1: Publication by the current rightmost winner leaves the state unchanged
because `s.nt winner = s.t winner`. -/
theorem publishStep_preserves_reachableInvAt_winner
    {n : Nat} {s : State n} {winner : Fin n}
    (hinv : ReachableInvAt s winner) :
    ReachableInvAt (publishStep s winner) winner := by
  rw [publishStep_same_eq hinv.winnerBufEq]
  exact hinv

/-- Case 2: Publication by another writer with `s.nt actor ≤ s.t winner` that
does not overtake the rightmost winner ID keeps `winner` as rightmost maximum. -/
theorem publishStep_preserves_reachableInvAt_keepWinner
    {n : Nat} {s : State n} {actor winner : Fin n}
    (hinv : ReachableInvAt s winner)
    (other : actor ≠ winner)
    (hle : earlierOrEq (s.nt actor) (s.t winner))
    (hkeep : s.nt actor = s.t winner → actor ≤ winner) :
    ReachableInvAt (publishStep s actor) winner := by
  have hbase : (publishStep s actor).t winner = s.t winner :=
    publishStep_t_ne (Ne.symm other)
  have hwbuf' : (publishStep s actor).nt winner = (publishStep s actor).t winner := by
    rw [publishStep_nt, hbase]
    exact hinv.winnerBufEq
  have hmax' : IsRightmostMax (publishStep s actor).t winner := by
    refine ⟨?_, ?_⟩
    · intro i
      rw [hbase]
      by_cases hi : i = actor
      · rw [hi, publishStep_t_self]
        exact hle
      · rw [publishStep_t_ne hi]
        exact hinv.rightmostMax.1 i
    · intro i hi_eq
      rw [hbase] at hi_eq
      by_cases hi : i = actor
      · rw [hi] at hi_eq ⊢
        rw [publishStep_t_self] at hi_eq
        exact hkeep hi_eq
      · rw [publishStep_t_ne hi] at hi_eq
        exact hinv.rightmostMax.2 i hi_eq
  exact publishStep_preserves_reachableInvAt_sameBase hinv hle hmax' hwbuf' hbase

/-- Case 3: Publication matching `s.t winner` by a larger writer ID `winner < actor`
transfers the rightmost maximum to `actor` while preserving the maximal label. -/
theorem publishStep_preserves_reachableInvAt_tieNewWinner
    {n : Nat} {s : State n} {actor winner : Fin n}
    (hinv : ReachableInvAt s winner)
    (heq : s.nt actor = s.t winner)
    (hgt : winner < actor) :
    ReachableInvAt (publishStep s actor) actor := by
  have hbase : (publishStep s actor).t actor = s.t winner := by
    rw [publishStep_t_self, heq]
  have hwbuf' : (publishStep s actor).nt actor = (publishStep s actor).t actor := by
    rw [publishStep_nt, publishStep_t_self]
  have hmax' : IsRightmostMax (publishStep s actor).t actor := by
    refine ⟨?_, ?_⟩
    · intro i
      rw [hbase]
      by_cases hi : i = actor
      · rw [hi, publishStep_t_self, heq]
        exact earlierOrEq_refl _
      · rw [publishStep_t_ne hi]
        exact hinv.rightmostMax.1 i
    · intro i hi_eq
      rw [hbase] at hi_eq
      by_cases hi : i = actor
      · rw [hi]
      · rw [publishStep_t_ne hi] at hi_eq
        exact le_trans (hinv.rightmostMax.2 i hi_eq) (le_of_lt hgt)
  exact publishStep_preserves_reachableInvAt_sameBase hinv (Or.inl heq) hmax' hwbuf' hbase

/-! ## 4. Strictly-Greater New-Maximum Publication Case (Fig. 11) -/

private theorem published_lt_newMax
    {n : Nat} {s : State n} {actor winner i : Fin n}
    (hinv : ReachableInvAt s winner)
    (hgt_actor : earlier (s.t winner) (s.nt actor))
    (other : actor ≠ winner)
    (hi : i ≠ actor) :
    earlier (s.t i) (s.nt actor) := by
  let choice : Fin n → Bool := fun x => if x = actor then true else false
  have hpi : s.pick choice i = s.t i := by
    simp [State.pick, State.labelOf, choice, hi]
  have hpw : s.pick choice winner = s.t winner := by
    simp [State.pick, State.labelOf, choice, Ne.symm other]
  have hpa : s.pick choice actor = s.nt actor := by
    simp [State.pick, State.labelOf, choice]
  have hle : earlierOrEq (s.t i) (s.nt actor) := by
    have hres := hinv.mixedTrans choice i winner actor
    rw [hpi, hpw, hpa] at hres
    exact hres (hinv.rightmostMax.1 i) (Or.inr hgt_actor)
  rcases hle with heq | hlt
  · rw [← heq] at hgt_actor
    exact absurd (hinv.rightmostMax.1 i) (not_earlierOrEq_of_earlier hgt_actor)
  · exact hlt

theorem publishStep_isRightmostMax_of_gt
    {n : Nat} {s : State n} {actor winner : Fin n}
    (hinv : ReachableInvAt s winner)
    (hgt_actor : earlier (s.t winner) (s.nt actor))
    (other : actor ≠ winner) :
    IsRightmostMax (publishStep s actor).t actor := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : i = actor
    · rw [hi]
      exact earlierOrEq_refl _
    · rw [publishStep_t_ne hi, publishStep_t_self]
      exact Or.inr (published_lt_newMax hinv hgt_actor other hi)
  · intro i hi_eq
    by_cases hi : i = actor
    · rw [hi]
    · rw [publishStep_t_ne hi, publishStep_t_self] at hi_eq
      have hlt := published_lt_newMax hinv hgt_actor other hi
      rw [hi_eq] at hlt
      exact absurd hlt (earlier_irrefl _)

private theorem buffer_gt_newMax_advance
    {n : Nat} {s : State n} {actor winner i : Fin n} {h : Fin (n - 1)}
    (hinv : ReachableInvAt s winner)
    (other : actor ≠ winner)
    (hadv : s.nt actor = advance (s.t winner) h)
    (hgt_i : earlier (advance (s.t winner) h) (s.nt i)) :
    ∃ k : Fin (n - 1), k < h ∧ s.nt i = advance (s.t winner) k := by
  have hi_ne_w : i ≠ winner := by
    intro heq
    rw [heq, hinv.winnerBufEq] at hgt_i
    exact earlier_asymm (advance_after (s.t winner) h) hgt_i
  have hgt_base : earlier (s.t winner) (s.nt i) := by
    let choice : Fin n → Bool := fun x => if x = winner then false else true
    have hpw : s.pick choice winner = s.t winner := by
      simp [State.pick, State.labelOf, choice]
    have hpa : s.pick choice actor = s.nt actor := by
      simp [State.pick, State.labelOf, choice, other]
    have hpi : s.pick choice i = s.nt i := by
      simp [State.pick, State.labelOf, choice, hi_ne_w]
    have hle : earlierOrEq (s.t winner) (s.nt i) := by
      have hres := hinv.mixedTrans choice winner actor i
      rw [hpw, hpa, hpi, hadv] at hres
      exact hres (Or.inr (advance_after (s.t winner) h)) (Or.inr hgt_i)
    rcases hle with heq | hlt
    · rw [← heq] at hgt_i
      exact absurd hgt_i (earlier_asymm (advance_after (s.t winner) h))
    · exact hlt
  obtain ⟨k, hk⟩ := hinv.bufferGtBase i hgt_base
  rw [hk] at hgt_i
  exact ⟨k, lt_of_earlier_advance hgt_i, hk⟩

theorem publishStep_preserves_bufferGtBase_of_gt
    {n : Nat} {s : State n} {actor winner : Fin n} {h : Fin (n - 1)}
    (hinv : ReachableInvAt s winner)
    (other : actor ≠ winner)
    (hadv : s.nt actor = advance (s.t winner) h) :
    BufferGtBase (publishStep s actor) actor := by
  intro i hgt_i
  rw [publishStep_t_self, hadv, publishStep_nt] at hgt_i ⊢
  obtain ⟨k, hkh, hk⟩ := buffer_gt_newMax_advance hinv other hadv hgt_i
  refine ⟨k, ?_⟩
  rw [hk, advance_advance_of_lt (s.t winner) hkh]

theorem publishStep_preserves_bufferLeBaseAgree_of_gt
    {n : Nat} {s : State n} {actor winner : Fin n} {h : Fin (n - 1)}
    (hinv : ReachableInvAt s winner)
    (hadv : s.nt actor = advance (s.t winner) h) :
    BufferLeBaseAgree (publishStep s actor) actor := by
  intro i hle_i k hthr
  rw [publishStep_t_self, hadv, publishStep_nt] at hle_i ⊢
  rw [publishStep_t_self, hadv] at hthr
  by_cases hi : i = actor
  · rw [hi, hadv]
    exact agreeThrough_refl _ _
  · rw [publishStep_t_ne hi] at hthr
    by_cases hkh : k < h
    · have hthr_base : agreeThrough (s.t i) (s.t winner) k := by
        intro r hr
        have hrh : r < h := lt_of_le_of_lt hr hkh
        rw [hthr r hr, advance_lt (s.t winner) h r hrh]
      rcases earlier_trichotomy (s.nt i) (s.t winner) with heq | hlt | hgt
      · intro r hr
        have hrh : r < h := lt_of_le_of_lt hr hkh
        rw [heq, advance_lt (s.t winner) h r hrh]
      · have hnt_base := hinv.bufferLeBaseAgree i (Or.inr hlt) k hthr_base
        intro r hr
        have hrh : r < h := lt_of_le_of_lt hr hkh
        rw [hnt_base r hr, advance_lt (s.t winner) h r hrh]
      · obtain ⟨m, hm⟩ := hinv.bufferGtBase i hgt
        rw [hm] at hle_i
        have hhm : h ≤ m := le_of_earlierOrEq_advance hle_i
        intro r hr
        have hrh : r < h := lt_of_le_of_lt hr hkh
        have hrm : r < m := lt_of_lt_of_le hrh hhm
        rw [hm, advance_lt (s.t winner) m r hrm, advance_lt (s.t winner) h r hrh]
    · have hhk : h ≤ k := Nat.le_of_not_lt hkh
      have hgt_ti : earlier (s.t winner) (s.t i) := by
        refine ⟨h, ?_, ?_⟩
        · intro r hr
          have hrk : r ≤ k := le_trans (le_of_lt hr) hhk
          rw [hthr r hrk, advance_lt (s.t winner) h r hr]
        · rw [hthr h hhk, advance_eq (s.t winner) h]
          exact Symbol.earlier_next (s.t winner h)
      exact absurd (hinv.rightmostMax.1 i) (not_earlierOrEq_of_earlier hgt_ti)

theorem publishStep_preserves_bufferAfterSecondAgree_of_gt
    {n : Nat} {s : State n} {actor winner : Fin n} {h : Fin (n - 1)}
    (hinv : ReachableInvAt s winner)
    (hadv : s.nt actor = advance (s.t winner) h) :
    BufferAfterSecondAgree (publishStep s actor) actor := by
  intro i d hpre hgt2
  rw [publishStep_t_self, hadv, publishStep_nt] at hpre
  rw [publishStep_nt] at hgt2
  rw [publishStep_t_self, hadv]
  by_cases hi : i = actor
  · rw [hi, publishStep_t_self, hadv]
    exact agreeBefore_refl _ _
  · rw [publishStep_t_ne hi]
    by_cases hhd : h < d
    · have hgt_nt : earlier (s.t winner) (s.nt i) := by
        refine ⟨h, ?_, ?_⟩
        · intro r hr
          rw [hpre r (lt_trans hr hhd), advance_lt (s.t winner) h r hr]
        · rw [hpre h hhd, advance_eq (s.t winner) h]
          exact Symbol.earlier_next (s.t winner h)
      obtain ⟨m, hm⟩ := hinv.bufferGtBase i hgt_nt
      have hmh : m = h := by
        rcases lt_trichotomy m h with hlt | heq | hgt
        · have h1 : s.nt i m = (s.t winner m).next := by
            rw [hm, advance_eq (s.t winner) m]
          have h2 : s.nt i m = s.t winner m := by
            rw [hpre m (lt_trans hlt hhd), advance_lt (s.t winner) h m hlt]
          rw [h1] at h2
          exact absurd h2 (Symbol.next_ne_self (s.t winner m))
        · exact heq
        · have h1 : s.nt i h = s.t winner h := by
            rw [hm, advance_lt (s.t winner) m h hgt]
          have h2 : s.nt i h = (s.t winner h).next := by
            rw [hpre h hhd, advance_eq (s.t winner) h]
          rw [h1] at h2
          exact absurd h2.symm (Symbol.next_ne_self (s.t winner h))
      rw [hmh] at hm
      have hfirst : s.nt i d = .first := by
        rw [hm, advance_gt (s.t winner) h d hhd]
      exact absurd hfirst (Symbol.ne_first_of_after_second hgt2)
    · have hdh : d ≤ h := Nat.le_of_not_lt hhd
      have hpre_base : agreeBefore (s.nt i) (s.t winner) d :=
        agreeBefore_trans hpre (agreeBefore_mono (advance_agreeBefore (s.t winner) h) hdh)
      have hti_base : agreeBefore (s.t i) (s.t winner) d :=
        hinv.bufferAfterSecondAgree i d hpre_base hgt2
      exact agreeBefore_trans hti_base
        (agreeBefore_symm (agreeBefore_mono (advance_agreeBefore (s.t winner) h) hdh))

theorem publishStep_preserves_bufferAdvanceCount_of_gt
    {n : Nat} {s : State n} {actor winner : Fin n} {h : Fin (n - 1)}
    (hinv : ReachableInvAt s winner)
    (other : actor ≠ winner)
    (hadv : s.nt actor = advance (s.t winner) h) :
    BufferAdvanceCount (publishStep s actor) actor := by
  intro i m hnt
  rw [publishStep_t_self, hadv, publishStep_nt] at hnt
  rw [publishStep_t_self, hadv]
  have hgt_i : earlier (advance (s.t winner) h) (s.nt i) := by
    rw [hnt]
    exact advance_after (advance (s.t winner) h) m
  obtain ⟨k, hkh, hk⟩ := buffer_gt_newMax_advance hinv other hadv hgt_i
  have heq_adv : advance (advance (s.t winner) h) k = advance (advance (s.t winner) h) m := by
    rw [advance_advance_of_lt (s.t winner) hkh, ← hk, hnt]
  have hkm : k = m := advance_injective heq_adv
  rw [hkm] at hkh hk
  exact le_trans (hinv.bufferAdvanceCount i m hk)
    (Finset.card_le_card (agreeBeforeOther_publish_subset_of_advance_lt hadv hkh))

theorem publishStep_preserves_baseNonFirstCount_of_gt
    {n : Nat} {s : State n} {actor winner : Fin n} {h : Fin (n - 1)}
    (hinv : ReachableInvAt s winner)
    (hadv : s.nt actor = advance (s.t winner) h) :
    BaseNonFirstCount (publishStep s actor) actor := by
  intro m hne
  rw [publishStep_t_self, hadv] at hne ⊢
  rcases lt_trichotomy m h with hmh | heq | hhm
  · rw [advance_lt (s.t winner) h m hmh] at hne
    exact Nat.lt_of_lt_of_le (hinv.baseNonFirstCount m hne)
      (Finset.card_le_card (agreeBeforeAll_publish_subset_of_advance_lt hadv hmh))
  · rw [heq]
    exact Nat.lt_of_le_of_lt (hinv.bufferAdvanceCount actor h hadv)
      (agreeBeforeAll_publish_card_gt_of_advance_eq hadv)
  · rw [advance_gt (s.t winner) h m hhm] at hne
    exact absurd rfl hne

/-- Case 4: Publication strictly above `s.t winner` installs `actor` as the new
rightmost maximum with `s'.t actor = advance (s.t winner) h` and preserves all
eight fields of `ReachableInvAt`. -/
theorem publishStep_preserves_reachableInvAt_gtNewWinner
    {n : Nat} {s : State n} {actor winner : Fin n}
    (hinv : ReachableInvAt s winner)
    (hgt_actor : earlier (s.t winner) (s.nt actor)) :
    ReachableInvAt (publishStep s actor) actor := by
  have other : actor ≠ winner := by
    intro heq
    rw [heq, hinv.winnerBufEq] at hgt_actor
    exact earlier_irrefl _ hgt_actor
  obtain ⟨h, hadv⟩ := hinv.bufferGtBase actor hgt_actor
  exact {
    rightmostMax := publishStep_isRightmostMax_of_gt hinv hgt_actor other
    winnerBufEq := by
      rw [publishStep_nt, publishStep_t_self]
    mixedTrans := publishStep_preserves_mixedTransitive hinv.mixedTrans
    bufferGtBase := publishStep_preserves_bufferGtBase_of_gt hinv other hadv
    bufferLeBaseAgree := publishStep_preserves_bufferLeBaseAgree_of_gt hinv hadv
    bufferAfterSecondAgree := publishStep_preserves_bufferAfterSecondAgree_of_gt hinv hadv
    bufferAdvanceCount := publishStep_preserves_bufferAdvanceCount_of_gt hinv other hadv
    baseNonFirstCount := publishStep_preserves_baseNonFirstCount_of_gt hinv hadv
  }

/-! ## 5. Complete Publication-Step Preservation and Reachability Closure -/

/-- Complete preservation of `ReachableInv` under any writer publication step. -/
theorem publishStep_preserves_reachableInv
    {n : Nat} {s : State n} {actor : Fin n}
    (hinv : ReachableInv s) :
    ReachableInv (publishStep s actor) := by
  obtain ⟨winner, hw⟩ := hinv
  by_cases hsame : actor = winner
  · rw [hsame]
    exact ⟨winner, publishStep_preserves_reachableInvAt_winner hw⟩
  · rcases earlier_trichotomy (s.nt actor) (s.t winner) with heq | hlt | hgt
    · rcases lt_trichotomy winner actor with hwa | hwa | haw
      · exact ⟨actor, publishStep_preserves_reachableInvAt_tieNewWinner hw heq hwa⟩
      · exact absurd hwa.symm hsame
      · exact ⟨winner, publishStep_preserves_reachableInvAt_keepWinner hw hsame (Or.inl heq)
          (fun _ => le_of_lt haw)⟩
    · exact ⟨winner, publishStep_preserves_reachableInvAt_keepWinner hw hsame (Or.inr hlt)
        (fun heq => by
          rw [heq] at hlt
          exact absurd hlt (earlier_irrefl _))⟩
    · exact ⟨actor, publishStep_preserves_reachableInvAt_gtNewWinner hw hgt⟩

/-- Reachable states of the two-label-per-writer bounded timestamp snapshot
register from `initState n` under snapshot and publication transitions. -/
inductive Reachable {n : Nat} : State n → Prop
  | init : Reachable (initState n)
  | snapshot {s : State n} {actor winner : Fin n} :
      Reachable s → IsRightmostMax s.t winner → Reachable (snapshotStep s actor winner)
  | publish {s : State n} {actor : Fin n} :
      Reachable s → Reachable (publishStep s actor)

theorem Reachable.reachableInv {n : Nat} {s : State n} (hreach : Reachable s) (hn : 0 < n) :
    ReachableInv s := by
  induction hreach with
  | init => exact initState_reachableInv hn
  | snapshot _ hmax ih => exact snapshotStep_preserves_reachableInv ih hmax
  | publish _ ih => exact publishStep_preserves_reachableInv ih

theorem Reachable.mixedTransitive {n : Nat} {s : State n} (hreach : Reachable s) (hn : 0 < n) :
    MixedTransitive s := by
  obtain ⟨_, hinv⟩ := hreach.reachableInv hn
  exact hinv.mixedTrans

theorem Reachable.published_transitive {n : Nat} {s : State n} (hreach : Reachable s) (hn : 0 < n) :
    ∀ i j k : Fin n,
      earlierOrEq (s.t i) (s.t j) →
      earlierOrEq (s.t j) (s.t k) →
      earlierOrEq (s.t i) (s.t k) :=
  (hreach.mixedTransitive hn).published_transitive


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

/-- The finite alphabet of the Gawlick–Lynch–Shavit snapshot construction.
The top three symbols form the timestamp cycle. -/
inductive Symbol
  | first | second | third | fourth | fifth
  deriving DecidableEq

instance : Fintype Symbol where
  elems := {.first, .second, .third, .fourth, .fifth}
  complete p := by cases p <;> simp

def Symbol.next : Symbol → Symbol
  | .first => .second
  | .second => .third
  | .third => .fourth
  | .fourth => .fifth
  | .fifth => .third

def Symbol.earlier : Symbol → Symbol → Bool
  | .first, .second | .first, .third | .first, .fourth | .first, .fifth => true
  | .second, .third | .second, .fourth | .second, .fifth => true
  | .third, .fourth | .fourth, .fifth | .fifth, .third => true
  | _, _ => false

theorem Symbol.earlier_next (s : Symbol) : s.earlier s.next = true := by cases s <;> rfl

theorem Symbol.earlier_asymm {a b : Symbol} (ordered : a.earlier b = true) : b.earlier a = false := by
  cases a <;> cases b <;> simp_all [Symbol.earlier]

abbrev Label (n : Nat) := Fin (n - 1) → Symbol

def zeroLabel : Label n := fun _ => .first

def earlier (a b : Label n) : Prop :=
  ∃ h, (∀ i < h, a i = b i) ∧ (a h).earlier (b h) = true

theorem earlier_asymm {a b : Label n} (ordered : earlier a b) : ¬ earlier b a := by
  obtain ⟨i, priorI, first⟩ := ordered
  rintro ⟨j, priorJ, second⟩
  rcases lt_trichotomy i j with low | eq | high
  · rw [priorJ i low] at first
    cases h : a i <;> simp [h, Symbol.earlier] at first
  · subst j
    rw [Symbol.earlier_asymm first] at second
    cases second
  · rw [priorI j high] at second
    cases h : b j <;> simp [h, Symbol.earlier] at second

def advance (label : Label n) (h : Fin (n - 1)) : Label n :=
  fun i => if i < h then label i else if i = h then (label i).next else .first

theorem advance_after (label : Label n) (h : Fin (n - 1)) : earlier label (advance label h) := by
  refine ⟨h, ?_, ?_⟩
  · intro i before
    simp [advance, before]
  · simp [advance, Symbol.earlier_next]

theorem alphabet_card : Fintype.card Symbol = 5 := by decide

theorem label_card (n : Nat) : Fintype.card (Label n) = 5 ^ (n - 1) := by
  rw [← Nat.card_eq_fintype_card]
  simp [Label, Nat.card_eq_fintype_card, alphabet_card]

/-- The alphabet is asymmetric but deliberately cyclic. In the
verification, transitivity must be proved on reachable collections. -/
theorem alphabet_cycle :
    Symbol.earlier .third .fourth = true ∧ Symbol.earlier .fourth .fifth = true ∧
      Symbol.earlier .fifth .third = true := by decide

/-- Count slots other than the labelling process whose label agrees
with the maximum through the selected coordinate. -/
noncomputable def agreeing (all : Fin n → Label n) (actor winner : Fin n)
    (h : Fin (n - 1)) : Finset (Fin n) := by
  classical
  exact (Finset.univ.erase actor).filter (fun p => ∀ j ≤ h, all p j = all winner j)

def full (all : Fin n → Label n) (actor winner : Fin n) (h : Fin (n - 1)) : Prop :=
  n - (h.val + 1) ≤ (agreeing all actor winner h).card

theorem full_exists (all : Fin n → Label n) {actor winner : Fin n} (other : actor ≠ winner) :
    ∃ h : Fin (n - 1), full all actor winner h := by
  classical
  have two : 2 ≤ n := by
    have left := actor.isLt
    have right := winner.isLt
    by_contra! small
    exact other (Fin.ext (by omega))
  let last : Fin (n - 1) := ⟨n - 2, by omega⟩
  have counts : winner ∈ agreeing all actor winner last := by
    simp [agreeing, Ne.symm other]
  have en : 1 ≤ (agreeing all actor winner last).card :=
    Finset.one_le_card.mpr ⟨winner, counts⟩
  have depth : n - (last.val + 1) = 1 := by dsimp [last]; omega
  exact ⟨last, by unfold full; rw [depth]; exact en⟩

/-- The first coordinate that satisfies the fullness threshold. No
maximality or transitivity of the live labels is assumed here. -/
noncomputable def fullCoordinate (all : Fin n → Label n) {actor winner : Fin n}
    (other : actor ≠ winner) : Fin (n - 1) := by
  classical
  let candidates := (Finset.univ : Finset (Fin (n - 1))).filter (full all actor winner)
  have some : candidates.Nonempty := by
    obtain ⟨h, ok⟩ := full_exists all other
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok⟩⟩
  exact candidates.min' some

theorem fullCoordinate_spec (all : Fin n → Label n) {actor winner : Fin n}
    (other : actor ≠ winner) :
    let h := fullCoordinate all other
    full all actor winner h ∧ ∀ k < h, ¬ full all actor winner k := by
  classical
  dsimp [fullCoordinate]
  let candidates := (Finset.univ : Finset (Fin (n - 1))).filter (full all actor winner)
  have some : candidates.Nonempty := by
    obtain ⟨h, ok⟩ := full_exists all other
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok⟩⟩
  change full all actor winner (candidates.min' some) ∧
    ∀ k < candidates.min' some, ¬ full all actor winner k
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2, ?_⟩
  intro k earlier qualifies
  have member : k ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, qualifies⟩
  exact (not_lt_of_ge (Finset.min'_le _ _ member)) earlier

/-- For a known maximal live label, retain it if owned by the caller or
advance the first full coordinate and reset all lower priorities. -/
noncomputable def chooseLabel (all : Fin n → Label n) (actor winner : Fin n) : Label n :=
  if same : actor = winner then all actor
  else advance (all winner) (fullCoordinate all same)

theorem new_label_after_winner (all : Fin n → Label n) {actor winner : Fin n}
    (other : actor ≠ winner) : earlier (all winner) (chooseLabel all actor winner) := by
  unfold chooseLabel
  rw [dite_eq_right other]
  exact advance_after _ _


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

namespace DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

theorem Symbol.total {a b : Symbol} (distinct : a ≠ b) :
    a.earlier b = true ∨ b.earlier a = true := by
  cases a <;> cases b <;> simp_all [Symbol.earlier]

theorem earlier_total {a b : Label n} (distinct : a ≠ b) : earlier a b ∨ earlier b a := by
  classical
  let differing := (Finset.univ : Finset (Fin (n - 1))).filter (fun h => a h ≠ b h)
  have nonempty : differing.Nonempty := by
    by_contra empty
    apply distinct
    funext h
    by_contra ne
    exact empty ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩⟩
  let first := differing.min' nonempty
  have same (i : Fin (n - 1)) (before : i < first) : a i = b i := by
    by_contra opposite
    have actual : i ∈ differing := Finset.mem_filter.mpr ⟨Finset.mem_univ _, opposite⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ actual)) before
  have here : a first ≠ b first :=
    (Finset.mem_filter.mp (Finset.min'_mem differing nonempty)).2
  rcases Symbol.total here with earlier | later
  · exact Or.inl ⟨first, same, earlier⟩
  · exact Or.inr ⟨first, fun i before => (same i before).symm, later⟩

def slotLE (labels : Fin n → Label n) (i j : Fin n) : Prop :=
  earlier (labels i) (labels j) ∨ (labels i = labels j ∧ i ≤ j)

def IsWinner (labels : Fin n → Label n) (j : Fin n) : Prop :=
  ∀ i, slotLE labels i j

theorem slotLE_refl (labels : Fin n → Label n) (i : Fin n) : slotLE labels i i :=
  Or.inr ⟨rfl, le_rfl⟩

theorem slotLE_total (labels : Fin n → Label n) (i j : Fin n) :
    slotLE labels i j ∨ slotLE labels j i := by
  by_cases equal : labels i = labels j
  · rcases le_total i j with left | right
    · exact Or.inl (Or.inr ⟨equal, left⟩)
    · exact Or.inr (Or.inr ⟨equal.symm, right⟩)
  · rcases earlier_total equal with left | right
    · exact Or.inl (Or.inl left)
    · exact Or.inr (Or.inl right)

theorem slotLE_antisymm {labels : Fin n → Label n} {i j : Fin n}
    (left : slotLE labels i j) (right : slotLE labels j i) : i = j := by
  rcases left with lt | ⟨eq, le⟩
  · rcases right with gt | ⟨eq, _⟩
    · exact (earlier_asymm lt gt).elim
    · rw [eq] at lt
      exact (earlier_asymm lt lt).elim
  · rcases right with gt | ⟨_, ge⟩
    · rw [eq] at gt
      exact (earlier_asymm gt gt).elim
    · exact le_antisymm le ge

theorem slotLE_trans {labels : Fin n → Label n}
    (live : ∀ i j k, earlier (labels i) (labels j) → earlier (labels j) (labels k) →
      earlier (labels i) (labels k))
    {i j k : Fin n} (left : slotLE labels i j) (right : slotLE labels j k) :
    slotLE labels i k := by
  rcases left with lt | ⟨eq, le⟩ <;> rcases right with gt | ⟨same, ge⟩
  · exact Or.inl (live i j k lt gt)
  · exact Or.inl (same ▸ lt)
  · exact Or.inl (eq.symm ▸ gt)
  · exact Or.inr ⟨eq.trans same, le.trans ge⟩

theorem winner_exists {labels : Fin n → Label n} (positive : 0 < n)
    (live : ∀ i j k, earlier (labels i) (labels j) → earlier (labels j) (labels k) →
      earlier (labels i) (labels k)) :
    ∃ j, IsWinner labels j := by
  classical
  have finiteMax (items : Finset (Fin n)) :
      items.Nonempty → ∃ j ∈ items, ∀ i ∈ items, slotLE labels i j := by
    induction items using Finset.induction_on with
    | empty => simp
    | @insert next rest outside ih =>
      intro _
      by_cases nonempty : rest.Nonempty
      · obtain ⟨current, present, best⟩ := ih nonempty
        rcases slotLE_total labels next current with stays | grows
        · refine ⟨current, Finset.mem_insert_of_mem present, ?_⟩
          intro i member
          rcases Finset.mem_insert.mp member with rfl | inRest
          · exact stays
          · exact best i inRest
        · refine ⟨next, Finset.mem_insert_self _ _, ?_⟩
          intro i member
          rcases Finset.mem_insert.mp member with rfl | inRest
          · exact slotLE_refl labels i
          · exact slotLE_trans live (best i inRest) grows
      · have empty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
        subst rest
        refine ⟨next, Finset.mem_insert_self _ _, ?_⟩
        intro i member
        have eq : i = next := by simpa using member
        exact eq ▸ slotLE_refl labels i
  obtain ⟨winner, _, top⟩ := finiteMax Finset.univ ⟨⟨0, positive⟩, Finset.mem_univ _⟩
  exact ⟨winner, fun i => top i (Finset.mem_univ _)⟩

/-- The left vector represents visible labels, while the right vector
contains one buffered label per writer. A Boolean records the separation
of the sampling and publishing actions. -/
abbrev Metadata (n : Nat) := (Fin n → Label n) × (Fin n → Label n) × (Fin n → Bool)

def Metadata.start (n : Nat) : Metadata n :=
  ⟨fun _ => zeroLabel, fun _ => zeroLabel, fun _ => false⟩

def Metadata.visible (m : Metadata n) : Fin n → Label n := m.1

def Metadata.buffered (m : Metadata n) : Fin n → Label n := m.2.1

def Metadata.armed (m : Metadata n) : Fin n → Bool := m.2.2

inductive Move {n : Nat} (actor : Fin n) : Metadata n → Metadata n → Prop where
  | survey {s} (idle : s.armed actor = false) (winner : Fin n) (best : IsWinner s.visible winner) :
    Move actor s ⟨s.visible, Function.update s.buffered actor (chooseLabel s.visible actor winner),
      Function.update s.armed actor true⟩
  | publish {s} (active : s.armed actor = true) :
    Move actor s ⟨Function.update s.visible actor (s.buffered actor), s.buffered,
      Function.update s.armed actor false⟩

theorem Metadata.card (n : Nat) :
    Fintype.card (Metadata n) = ((5 ^ (n - 1)) ^ n) * (((5 ^ (n - 1)) ^ n) * 2 ^ n) := by
  simp [Metadata, Fintype.card_prod, alphabet_card]

def Metadata.noStaleIdle (s : Metadata n) : Prop :=
  ∀ p, s.armed p = false → s.buffered p = s.visible p

theorem start_noStaleIdle (n : Nat) : (Metadata.start n).noStaleIdle :=
  fun _ _ => rfl

theorem Move.noStaleIdle {n : Nat} {s t : Metadata n} {p : Fin n}
    (step : Move p s t) (before : s.noStaleIdle) : t.noStaleIdle := by
  intro q idle
  cases step with
  | survey pending winner best =>
    by_cases same : q = p
    · subst q
      simp [Metadata.armed] at idle
    · have original : s.armed q = false := by simpa [Metadata.armed, same] using idle
      simpa [Metadata.buffered, Metadata.visible, same] using before q original
  | publish pending =>
    by_cases same : q = p
    · subst q
      simp [Metadata.visible, Metadata.buffered]
    · have original : s.armed q = false := by simpa [Metadata.armed, same] using idle
      simpa [Metadata.buffered, Metadata.visible, same] using before q original


end DistributedAlgorithms.SharedMemory.SnapshotRegister.BoundedLabels

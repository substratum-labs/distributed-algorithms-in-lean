import DistributedAlgorithms.CrashComplexCodes
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The attachment order uses only the identity masks. Equal ranks may be
resolved arbitrarily since each repair has strictly better rank. -/
namespace DistributedAlgorithms.CrashComplexFillings
open SetAgreementRounds
variable {n ℓ : Nat} {P : Finset (Fin n)}

def omissions (P : Finset (Fin n)) (o : Option (Finset (Fin n))) : Nat :=
  o.elim 0 (fun W => P.card - W.card)

def rank (P : Finset (Fin n)) (c : Code n) : Nat ×ₗ Nat :=
  toLex (P.card - (ids c).card, ∑ p, omissions P (c p))

private theorem loss_pos {W : Finset (Fin n)} (sub : W ⊆ P) (ne : W ≠ P) :
    0 < omissions P (some W) := by
  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  exact Nat.sub_pos_of_lt this

private theorem ids_update (b : Code n) (p : Fin n) :
    ids (Function.update b p (some P)) = insert p (ids b) := by
  ext q
  by_cases eq : q = p <;> simp [mem_ids, Function.update, eq]

private theorem legal_update {b : Code n} (hb : Legal P ℓ b) {p : Fin n}
    (old : p ∈ P) (heard : ∀ q W, q ≠ p → b q = some W → p ∈ W) :
    Legal P ℓ (Function.update b p (some P)) := by
  have sub := Finset.insert_subset old hb.sub
  have size := Finset.card_le_card (Finset.subset_insert p (ids b))
  constructor
  · simpa [ids_update] using sub
  · rw [ids_update]
    have := hb.cost
    omega
  · intro q W row
    rw [ids_update]
    by_cases eq : q = p
    · subst q
      simp at row
      subst W
      exact ⟨sub, Finset.Subset.rfl⟩
    · rw [Function.update_of_ne eq] at row
      exact ⟨Finset.insert_subset (heard q W eq row) (hb.view _ _ row).1, (hb.view _ _ row).2⟩

/-- At a single receiver either replace an unmatched, nonfull view,
or reinstate a sender whose messages were already heard by everyone. -/
theorem earlier_update {a b : Code n} (ha : Legal P ℓ a) (hb : Legal P ℓ b)
    (ne : a ≠ b) (order : rank P a ≤ rank P b) :
    ∃ p, a p ≠ b p ∧ Legal P ℓ (Function.update b p (some P)) ∧
      rank P (Function.update b p (some P)) < rank P b := by
  classical
  -- An absent row of a differs from every live row of b at that receiver.
  by_cases repair : ∃ p W, b p = some W ∧ a p ≠ b p ∧ W ≠ P
  · obtain ⟨p,W,row,diff,small⟩ := repair
    have live := mem_ids.mpr ⟨W,row⟩
    refine ⟨p, diff, legal_update hb (hb.sub live)
      (fun _ _ _ h => (hb.view _ _ h).1 live), ?_⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    right
    constructor
    · simp [ids_update, live]
    · dsimp only [Prod.snd]
      apply Finset.sum_lt_sum
      · intro q _
        by_cases eq : q = p <;> simp [Function.update, eq, omissions]
      · exact ⟨p, Finset.mem_univ _, by simpa [row, omissions] using loss_pos (hb.view _ _ row).2 small⟩
  have full (p W) (row : b p = some W) (diff : a p ≠ b p) : W = P := by
    by_contra h
    exact repair ⟨p,W,row,diff,h⟩
  have ord := Prod.Lex.toLex_le_toLex'.mp order
  change P.card - (ids a).card ≤ P.card - (ids b).card ∧ _ at ord
  have ca := Finset.card_le_card ha.sub
  have cb := Finset.card_le_card hb.sub
  -- Once all unmatched rows are full, equal domains would reverse the omissions order.
  by_cases domains : ids a = ids b
  · exfalso
    have le := ord.2 (by simp [domains])
    have strict (p) (diff : a p ≠ b p) : omissions P (b p) < omissions P (a p) := by
      cases ar : a p with
      | none =>
        have dead : p ∉ ids b := domains ▸ (by simp [mem_ids, ar] : p ∉ ids a)
        cases br : b p with
        | none => exact (diff (ar.trans br.symm)).elim
        | some W => exact (dead (mem_ids.mpr ⟨W,br⟩)).elim
      | some W =>
        obtain ⟨T, br⟩ := mem_ids.mp (domains ▸ mem_ids.mpr ⟨W, ar⟩ : p ∈ ids b)
        have eq := full _ _ br diff
        have small : W ≠ P := fun h => diff (by rw [ar, br, h, eq])
        simpa [br, ar, eq, omissions] using loss_pos (ha.view _ _ ar).2 small
    have gt : (∑ p, omissions P (b p)) < ∑ p, omissions P (a p) := by
      apply Finset.sum_lt_sum
      · intro p _
        by_cases h : a p = b p
        · rw [h]
        · exact (strict p h).le
      · obtain ⟨p, hp⟩ := Function.ne_iff.mp ne
        exact ⟨p, Finset.mem_univ _, strict _ hp⟩
    exact gt.not_ge le
  · have notSub : ¬ ids a ⊆ ids b := fun h =>
      domains (Finset.eq_of_subset_of_card_le h (by omega))
    obtain ⟨p, alive, dead⟩ := Finset.not_subset.mp notSub
    have row : b p = none := by
      cases h : b p with
      | none => rfl
      | some W => exact (dead (mem_ids.mpr ⟨W,h⟩)).elim
    obtain ⟨W, ar⟩ := mem_ids.mp alive
    refine ⟨p, by simp [ar, row], legal_update hb (ha.sub alive) ?_, ?_⟩
    · intro q W _ br
      by_cases same : a q = b q
      · exact (ha.view q W (same.trans br)).1 alive
      · exact full q W br same ▸ ha.sub alive
    · apply Prod.Lex.toLex_lt_toLex.mpr
      left
      change P.card - (ids _).card < P.card - (ids b).card
      rw [ids_update, Finset.card_insert_of_notMem dead]
      have lt : (ids b).card < P.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_of_subset hb.sub |>.mpr ⟨p, ha.sub alive, dead⟩
      omega

end DistributedAlgorithms.CrashComplexFillings

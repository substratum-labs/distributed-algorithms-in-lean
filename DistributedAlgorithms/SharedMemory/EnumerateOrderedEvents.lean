import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.Basic

namespace DistributedAlgorithms.SharedMemory

/-- An infinite linear order with finite strict lower intervals can be executed
as an ordinary sequence. An event's index is the number of earlier events.
The enumeration preserves every event and its relative order. -/
noncomputable def enumerateOrderedEvents {E : Type} [LinearOrder E] [Infinite E]
    (finitePast : ∀ e : E, (Set.Iio e).Finite) : ℕ ≃o E := by
  classical
  let past (e : E) := (finitePast e).toFinset
  let rank (e : E) := (past e).card
  have member {e x : E} : x ∈ past e ↔ x < e := (finitePast e).mem_toFinset
  have increasing : StrictMono rank := by
    intro a b h
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro e he
      exact member.mpr ((member.mp he).trans h)
    · intro eq
      have ha : a ∈ past b := member.mpr h
      rw [← eq] at ha
      exact lt_irrefl a (member.mp ha)
  have noGaps (e : E) : (past e).image rank = Finset.range (rank e) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro idx hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (increasing (member.mp hx))
    · rw [Finset.card_range, Finset.card_image_of_injective _ increasing.injective]
  have onto : Function.Surjective rank := by
    intro i
    have existsHigh : ∃ e, i ≤ rank e := by
      by_contra missing
      let bounded (e : E) : Fin i :=
        ⟨rank e, Nat.lt_of_not_ge (fun h => missing ⟨e, h⟩)⟩
      have inj : Function.Injective bounded := fun _ _ eq =>
        increasing.injective (congrArg Fin.val eq)
      let : Finite E := Finite.of_injective bounded inj
      exact not_finite E
    obtain ⟨e, he⟩ := existsHigh
    rcases he.eq_or_lt with eq | lt
    · exact ⟨e, eq.symm⟩
    · have hr : i ∈ (past e).image rank := by
        rw [noGaps]
        exact Finset.mem_range.mpr lt
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hr
      exact ⟨x, hx⟩
  exact (OrderIso.ofSurjective (OrderEmbedding.ofStrictMono rank increasing) onto).symm

end DistributedAlgorithms.SharedMemory

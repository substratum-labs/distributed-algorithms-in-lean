import DistributedAlgorithms.LCR

namespace DistributedAlgorithms.LCR
open Ring

variable {n : Nat} [NeZero n]

/-- Starting at `first`, the IDs strictly decrease at offsets 0 through n-1. -/
def DescendingFrom (uid : Fin n → Nat) (first : Fin n) : Prop :=
  ∀ a b : Nat, a < b → b < n → uid (advance first b) < uid (advance first a)

/-- At offset k < t after a maximum, a packet would already have had to pass it. -/
private theorem silent_after_maximum (uid : Fin n → Nat) {first : Fin n}
    (hmax : IsMaximum uid first) {k t : Nat} (hkt : k < t) :
    outgoing uid t (advance first k) = none := by
  obtain ⟨origin, reaches⟩ := advance_onto first (t - k)
  have endpoint : advance origin t = advance first k := by
    rw [← reaches, advance_add, Nat.sub_add_cancel (by omega)]
  rw [← endpoint]
  cases h : outgoing uid t (advance origin t) with
  | none => rfl
  | some v =>
    obtain ⟨rfl, path⟩ := (packet_path uid origin t v).mp h
    have lt := path (t - k) (by omega) (by omega)
    rw [reaches] at lt
    exact False.elim (Nat.not_lt_of_ge (hmax origin) lt)

private def possibleSenders (first : Fin n) (t : Nat) :=
  (List.range' t (n - t)).map (advance first)

private theorem mem_possibleSenders {first j : Fin n} {t : Nat} :
    j ∈ possibleSenders first t ↔ ∃ k, t ≤ k ∧ k < n ∧ advance first k = j := by
  simp only [possibleSenders, List.mem_map, List.mem_range'_1]
  constructor <;> rintro ⟨k, hk, rest⟩ <;> exact ⟨k, by grind⟩

/-- In round t+1 at most n-t edges carry a message, even if IDs repeat. -/
theorem sends_le_remaining (uid : Fin n → Nat) (t : Nat) : sends uid t ≤ n - t := by
  obtain ⟨first, hmax⟩ := maximum_exists uid
  have sub : ((List.finRange n).filter fun i => (outgoing uid t i).isSome) ⊆
      possibleSenders first t := by
    intro j hj
    obtain ⟨k, hkn, rfl⟩ : ∃ k, k < n ∧ advance first k = j := by
      by_cases h : j = first
      · exact ⟨0, Nat.pos_of_ne_zero (NeZero.ne n), by simp [h]⟩
      · obtain ⟨k, _, hk, eq⟩ := reaches_before_lap first j h
        exact ⟨k, hk, eq⟩
    apply mem_possibleSenders.mpr
    refine ⟨k, ?_, hkn, rfl⟩
    have occupied := (List.mem_filter.mp hj).2
    apply Nat.le_of_not_gt
    intro smaller
    rw [silent_after_maximum uid hmax (by omega)] at occupied
    contradiction
  simpa [sends, possibleSenders] using
    List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _) sub

/-- In descending order, every edge still permitted by the round bound is occupied. -/
theorem sends_eq_remaining_of_descending (uid : Fin n → Nat) {first : Fin n}
    (desc : DescendingFrom uid first) (t : Nat) : sends uid t = n - t := by
  apply Nat.le_antisymm (sends_le_remaining uid t)
  have nodup : (possibleSenders first t).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range' 1).imp_of_mem
    intro a b _ hb hab eq
    have hbn := List.mem_range'_1.mp hb
    have lt := desc a b hab (by omega)
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  have sub : possibleSenders first t ⊆
      ((List.finRange n).filter fun i => (outgoing uid t i).isSome) := by
    intro j hj
    obtain ⟨k, htk, hkn, rfl⟩ := mem_possibleSenders.mp hj
    let origin := advance first (k - t)
    have survives : outgoing uid t (advance origin t) = some (uid origin) := by
      apply (packet_path uid origin t _).mpr
      refine ⟨rfl, ?_⟩
      intro hop positive within
      dsimp [origin]
      rw [advance_add]
      exact desc _ _ (by omega) (by omega)
    rw [show advance origin t = advance first k by
      simp [origin, advance_add, Nat.sub_add_cancel htk]] at survives
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [survives]⟩
  simpa [sends, possibleSenders] using nodup.length_le_of_subset sub

private def roundBudget (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => roundBudget n t + (n-t)

private def triangle (n : Nat) := n * (n+1) / 2

private theorem triangle_succ (k : Nat) : triangle (k+1) = triangle k + (k+1) := by
  unfold triangle
  have eq : (k+1) * (k+1+1) = k * (k+1) + 2*(k+1) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.two_mul]
    <;> omega
  omega

private theorem budget_balance (n t : Nat) :
    roundBudget n t + triangle (n-t) = triangle n := by
  induction t with
  | zero => simp [roundBudget]
  | succ t ih =>
    rw [roundBudget]
    by_cases ht : t < n
    · have step := triangle_succ (n-(t+1))
      rw [show n-(t+1)+1 = n-t by omega] at step
      omega
    · simp_all [Nat.sub_eq_zero_of_le (show n ≤ t by omega),
        Nat.sub_eq_zero_of_le (show n ≤ t+1 by omega)]

/-- Sharp upper bound on the actual single-hop sends in every finite prefix. -/
theorem messages_le_triangular (uid : Fin n → Nat) (t : Nat) :
    messages uid t ≤ n * (n+1) / 2 := by
  have bound : messages uid t ≤ roundBudget n t := by
    induction t with
    | zero => exact Nat.le_refl 0
    | succ t ih => exact Nat.add_le_add ih (sends_le_remaining uid t)
  have balance := budget_balance n t
  change messages uid t ≤ triangle n
  omega

/-- Every descending cyclic placement attains the upper bound by round n. -/
theorem messages_eq_triangular_of_descending (uid : Fin n → Nat) {first : Fin n}
    (desc : DescendingFrom uid first) (t : Nat) (complete : n ≤ t) :
    messages uid t = n * (n+1) / 2 := by
  have count (r : Nat) : messages uid r = roundBudget n r := by
    induction r with
    | zero => rfl
    | succ r ih => simp [messages, roundBudget, ih, sends_eq_remaining_of_descending uid desc]
  simpa [count, Nat.sub_eq_zero_of_le complete, triangle] using budget_balance n t

/-- Exercise 3.2(a): the assignment n, n-1, ..., 1 realizes the worst case for every n > 0. -/
theorem messages_descending_witness (t : Nat) (complete : n ≤ t) :
    messages (fun i : Fin n => n - i.val) t = n * (n+1) / 2 := by
  let first : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  apply messages_eq_triangular_of_descending _ (first := first) _ t complete
  intro a b hab hbn
  have han : a < n := Nat.lt_trans hab hbn
  simp [first, advance, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn]
  <;> omega

end DistributedAlgorithms.LCR

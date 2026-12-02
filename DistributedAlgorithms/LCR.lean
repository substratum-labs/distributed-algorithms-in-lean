import DistributedAlgorithms.Ring

namespace DistributedAlgorithms.LCR
open Ring

variable {n : Nat} [NeZero n]

/-- The message actually sent on i's clockwise edge in round t+1.
A round delivers every nonempty edge slot exactly once. -/
def outgoing (uid : Fin n → Nat) : Nat → Fin n → Option Nat
  | 0 => fun i => some (uid i)
  | t+1 => fun i => (outgoing uid t (prev i)).bind fun v =>
      if uid i < v then some v else none

/-- Announcement is a local event on receiving one's own identifier. -/
def announces (uid : Fin n → Nat) : Nat → Fin n → Prop
  | 0, _ => False
  | t+1, i => outgoing uid t (prev i) = some (uid i)

def IsMaximum (uid : Fin n → Nat) (i : Fin n) := ∀ j, uid j ≤ uid i

/-- A candidate survives precisely those hops on which it encounters smaller identifiers. -/
theorem packet_path (uid : Fin n → Nat) (origin : Fin n) (t v : Nat) :
    outgoing uid t (advance origin t) = some v ↔
      v = uid origin ∧ ∀ k, 0 < k → k ≤ t → uid (advance origin k) < v := by
  induction t generalizing v with
  | zero => simp [outgoing, eq_comm]; omega
  | succ t ih =>
    simp only [outgoing, prev_forward]
    constructor
    · intro h
      obtain ⟨w, hw, hforward⟩ := Option.bind_eq_some_iff.mp h
      split at hforward
      next hlt =>
        cases hforward
        obtain ⟨horig, hpath⟩ := (ih _).mp hw
        refine ⟨horig, fun k hk hbound => ?_⟩
        rcases Nat.lt_or_eq_of_le hbound with h | rfl
        · exact hpath k hk (by omega)
        · exact hlt
      next => contradiction
    · rintro ⟨horig, hpath⟩
      have hw := (ih v).mpr ⟨horig, fun k hk hbound => hpath k hk (by omega)⟩
      simp [hw, hpath (t+1) (by omega) (by omega)]

theorem quiet (uid : Fin n → Nat) {t : Nat} (ht : n ≤ t) (j : Fin n) :
    outgoing uid t j = none := by
  obtain ⟨i, rfl⟩ := advance_onto j t
  cases h : outgoing uid t (advance i t) with
  | none => rfl
  | some v =>
    obtain ⟨rfl, path⟩ := (packet_path uid i t v).mp h
    have impossible := path n (Nat.pos_of_ne_zero (NeZero.ne n)) ht
    simp at impossible

/-- First and only announcement time, characterized for every process and every round. -/
theorem announces_iff (uid : Fin n → Nat) (distinct : ∀ ⦃i j⦄, uid i = uid j → i = j)
    (t : Nat) (j : Fin n) : announces uid t j ↔ t = n ∧ IsMaximum uid j := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases t with
  | zero => simp [announces, Nat.ne_of_lt hn]
  | succ t =>
    constructor
    · intro h
      change outgoing uid t (prev j) = some (uid j) at h
      have ht : t < n := by
        apply Nat.lt_of_not_ge
        intro hlate
        rw [quiet uid hlate] at h
        contradiction
      obtain ⟨i, hi⟩ := advance_onto j (t+1)
      have hsend : outgoing uid t (advance i t) = some (uid j) := by
        simpa only [← hi, prev_forward] using h
      obtain ⟨heq, path⟩ := (packet_path uid i t (uid j)).mp hsend
      have hij := distinct heq
      subst i
      have lap : t+1 = n := by
        apply Nat.le_antisymm (by omega)
        apply Nat.le_of_not_gt
        intro hshort
        exact before_lap_ne j (by omega) hshort hi
      refine ⟨lap, fun p => ?_⟩
      by_cases hp : p = j
      · simp [hp]
      · obtain ⟨k, hk, hkn, reaches⟩ := reaches_before_lap j p hp
        exact Nat.le_of_lt (reaches ▸ path k hk (by omega))
    · rintro ⟨lap, hmax⟩
      have returns : advance j (t+1) = j := lap ▸ advance_lap j
      have last : advance j t = prev j := by
        exact (prev_forward j t).symm.trans (congrArg prev returns)
      change outgoing uid t (prev j) = some (uid j)
      rw [← last, packet_path]
      refine ⟨rfl, fun k hk hkt => ?_⟩
      exact Nat.lt_of_le_of_ne (hmax _) (fun eq => before_lap_ne j hk (by omega) (distinct eq))

theorem maximum_exists (uid : Fin n → Nat) : ∃ i, IsMaximum uid i := by
  let values := (List.finRange n).map uid
  have mem (j : Fin n) : uid j ∈ values := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  let first : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have nonempty := List.ne_nil_of_mem (mem first)
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.max_mem (l := values) nonempty)
  exact ⟨i, fun j => hi ▸ List.le_max_of_mem (mem j)⟩

theorem elects_maximum (uid : Fin n → Nat) (distinct : ∀ ⦃i j⦄, uid i = uid j → i = j) :
    ∃ i, IsMaximum uid i ∧ announces uid n i ∧
      ∀ t j, announces uid t j → t = n ∧ j = i := by
  obtain ⟨i, maximal⟩ := maximum_exists uid
  refine ⟨i, maximal, (announces_iff uid distinct n i).mpr ⟨rfl, maximal⟩, ?_⟩
  intro t j h
  obtain ⟨ht, hj⟩ := (announces_iff uid distinct t j).mp h
  exact ⟨ht, distinct (Nat.le_antisymm (maximal j) (hj i))⟩

/-- Count one single-hop transmission for each occupied outgoing edge. -/
def sends (uid : Fin n → Nat) (t : Nat) : Nat :=
  ((List.finRange n).filter fun i => (outgoing uid t i).isSome).length

def messages (uid : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => messages uid t + sends uid t

theorem sends_le (uid : Fin n → Nat) (t : Nat) : sends uid t ≤ n := by
  simpa [sends] using
    (List.length_filter_le (fun i => (outgoing uid t i).isSome) (List.finRange n))

theorem messages_le_rounds (uid : Fin n → Nat) (t : Nat) : messages uid t ≤ t * n := by
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    simpa [messages, Nat.succ_mul] using Nat.add_le_add ih (sends_le uid t)

/-- Bound for every prefix, including unboundedly many rounds after election. -/
theorem messages_le_square (uid : Fin n → Nat) (t : Nat) : messages uid t ≤ n ^ 2 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    by_cases ht : n ≤ t
    · have empty : ((List.finRange n).filter fun i => (outgoing uid t i).isSome) = [] := by
        apply List.filter_eq_nil_iff.mpr
        simp [quiet uid ht]
      simpa [messages, sends, empty] using ih
    · simpa [Nat.pow_two] using
        Nat.le_trans (messages_le_rounds uid (t+1)) (Nat.mul_le_mul_right n (by omega : t+1 ≤ n))

end DistributedAlgorithms.LCR

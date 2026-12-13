import Std
import DistributedAlgorithms.SharedMemory.AtomicSubstitution

/-!
# Stop Retiming over `BlockingStep` Replays

Given a finite or infinite trace `w` with port-local `BlockingStep` replays and a retiming
tick `retime p` not before port `p`'s physical stop, `retimeWord` removes all physical stops
and reinserts each stopped port's unique stop at its supplied later tick using a fixed
`(n + 1)`-slot clock block per original tick:

- slot `0` (`origTick n t = t * (n + 1)`): the original event at `t`, with stops replaced by
  `.house pad` (and finite tails padded with `.house pad` only through the last active block);
- slot `i.val + 1` (`stopTick n t i = t * (n + 1) + (i.val + 1)`): the reinserted stop of
  `portOf i` when `retime (portOf i) = t`, otherwise `.house pad`.

This module establishes:
- tick-index and order lemmas for lifting cut positions across `origTick` / `stopTick`,
- preservation of every non-stop, non-house `filterMap` subsequence (in particular the exact
  combined user subsequence `ImplEvent.toUser` and relative order of all invocations, replies,
  and user events),
- preservation of the exact stopped port set and stopped `(port, label)` set,
- explicit retimed `WordReplay (BlockingStep ...)` constructions (`retimeReplay`) and their
  state-tracking / cut-lifting corollaries.
-/

namespace DistributedAlgorithms.SharedMemory.AtomicSubstitution

open DistributedAlgorithms.IOA

/-! ## Clock-Block Tick Coding and Order Lemmas -/

/-- Slot `0` of block `t`: carries the original event at tick `t` (with stops stripped). -/
def origTick (n t : Nat) : Nat :=
  t * (n + 1)

/-- Slot `i.val + 1` of block `t`: reserved for a retimed stop of port `portOf i`. -/
def stopTick (n t : Nat) (i : Fin n) : Nat :=
  t * (n + 1) + (i.val + 1)

private theorem block_bound {n t₁ t₂ r : Nat} (hlt : t₁ < t₂) (hr : r < n + 1) :
    t₁ * (n + 1) + r < t₂ * (n + 1) := by
  have h1 : (t₁ + 1) * (n + 1) ≤ t₂ * (n + 1) := Nat.mul_le_mul_right (n + 1) hlt
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem block_decomp_unique {n t₁ t₂ r₁ r₂ : Nat}
    (hr₁ : r₁ < n + 1) (hr₂ : r₂ < n + 1)
    (h : t₁ * (n + 1) + r₁ = t₂ * (n + 1) + r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have := block_bound hlt hr₁
    omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · have := block_bound hgt hr₂
    omega

private theorem block_div_mod {n t r : Nat} (hr : r < n + 1) :
    (t * (n + 1) + r) / (n + 1) = t ∧ (t * (n + 1) + r) % (n + 1) = r := by
  have hdm := Nat.div_add_mod (t * (n + 1) + r) (n + 1)
  rw [Nat.mul_comm (n + 1)] at hdm
  exact block_decomp_unique (Nat.mod_lt _ (Nat.succ_pos n)) hr hdm

private theorem div_mono {n k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    k₁ / (n + 1) ≤ k₂ / (n + 1) := by
  by_contra hlt
  have hgt : k₂ / (n + 1) < k₁ / (n + 1) := by omega
  have hdm₁ := Nat.div_add_mod k₁ (n + 1)
  have hdm₂ := Nat.div_add_mod k₂ (n + 1)
  rw [Nat.mul_comm (n + 1)] at hdm₁ hdm₂
  have hb := block_bound hgt (Nat.mod_lt k₂ (Nat.succ_pos n))
  omega

theorem origTick_zero (n : Nat) : origTick n 0 = 0 := by
  simp [origTick]

theorem origTick_div (n t : Nat) : origTick n t / (n + 1) = t := by
  simp [origTick]

theorem origTick_mod (n t : Nat) : origTick n t % (n + 1) = 0 := by
  simp [origTick]

theorem stopTick_div (n t : Nat) (i : Fin n) : stopTick n t i / (n + 1) = t :=
  (block_div_mod (n := n) (t := t) (r := i.val + 1) (Nat.succ_lt_succ i.isLt)).1

theorem stopTick_mod (n t : Nat) (i : Fin n) : stopTick n t i % (n + 1) = i.val + 1 :=
  (block_div_mod (n := n) (t := t) (r := i.val + 1) (Nat.succ_lt_succ i.isLt)).2

theorem origTick_lt_origTick {n t₁ t₂ : Nat} :
    origTick n t₁ < origTick n t₂ ↔ t₁ < t₂ := by
  constructor
  · intro h
    by_contra hge
    have hm : t₂ * (n + 1) ≤ t₁ * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
    unfold origTick at h
    omega
  · intro hlt
    have hb := block_bound hlt (Nat.succ_pos n)
    unfold origTick
    omega

theorem origTick_le_origTick {n t₁ t₂ : Nat} :
    origTick n t₁ ≤ origTick n t₂ ↔ t₁ ≤ t₂ := by
  constructor
  · intro h
    by_contra hgt
    have hlt := origTick_lt_origTick (n := n).mpr (show t₂ < t₁ by omega)
    omega
  · intro hle
    exact Nat.mul_le_mul_right (n + 1) hle

theorem origTick_eq_origTick {n t₁ t₂ : Nat} :
    origTick n t₁ = origTick n t₂ ↔ t₁ = t₂ := by
  constructor
  · intro h
    have h1 := origTick_le_origTick (n := n).mp (Nat.le_of_eq h)
    have h2 := origTick_le_origTick (n := n).mp (Nat.le_of_eq h.symm)
    omega
  · rintro rfl
    rfl

theorem origTick_lt_stopTick {n t₁ t₂ : Nat} {i : Fin n} :
    origTick n t₁ < stopTick n t₂ i ↔ t₁ ≤ t₂ := by
  constructor
  · intro h
    by_contra hgt
    have hb := block_bound (show t₂ < t₁ by omega) (Nat.succ_lt_succ i.isLt)
    unfold origTick stopTick at h
    omega
  · intro hle
    have hm := Nat.mul_le_mul_right (n + 1) hle
    unfold origTick stopTick
    omega

theorem stopTick_lt_origTick {n t₁ t₂ : Nat} {i : Fin n} :
    stopTick n t₁ i < origTick n t₂ ↔ t₁ < t₂ := by
  constructor
  · intro h
    by_contra hge
    have hlt := (origTick_lt_stopTick (n := n) (i := i)).mpr (show t₂ ≤ t₁ by omega)
    omega
  · intro hlt
    exact block_bound hlt (Nat.succ_lt_succ i.isLt)

theorem tick_cases (n k : Nat) :
    (∃ t, k = origTick n t) ∨ (∃ (t : Nat) (i : Fin n), k = stopTick n t i) := by
  have hdm := Nat.div_add_mod k (n + 1)
  rw [Nat.mul_comm (n + 1)] at hdm
  by_cases h0 : k % (n + 1) = 0
  · refine Or.inl ⟨k / (n + 1), ?_⟩
    unfold origTick
    omega
  · have hlt := Nat.mod_lt k (Nat.succ_pos n)
    have hp : 0 < k % (n + 1) := Nat.pos_of_ne_zero h0
    have bound : k % (n + 1) - 1 < n :=
      Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel hp).symm ▸ hlt)
    refine Or.inr ⟨k / (n + 1), ⟨k % (n + 1) - 1, bound⟩, ?_⟩
    change k = k / (n + 1) * (n + 1) + (k % (n + 1) - 1 + 1)
    rw [Nat.sub_add_cancel hp]
    exact hdm.symm

/-! ## Retimed Word Construction -/

/-- Block `t` is active in `retimeWord` iff the original word is defined at `t` or some
stopped port has retiming tick at or after `t`. Downward-closed in `t`. -/
def ActiveBlock {P U S Inv Resp H : Type} {n : Nat}
    (portOf : Fin n → P) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H)) (t : Nat) : Prop :=
  (w.get? t).isSome ∨
    ∃ i : Fin n, (∃ t₀ s, w.get? t₀ = some (.stop (portOf i) s)) ∧ t ≤ retime (portOf i)

theorem activeBlock_mono {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : ActiveBlock portOf retime w t₂) :
    ActiveBlock portOf retime w t₁ := by
  rcases h with hSome | ⟨i, hStop, hle'⟩
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl hSome
    · exact Or.inl (w.noHoles hlt hSome)
  · exact Or.inr ⟨i, hStop, Nat.le_trans hle hle'⟩

private noncomputable def retimeSlot {P U S Inv Resp H : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H)) (t r : Nat) :
    Option (ImplEvent P U S Inv Resp H) := by
  classical
  exact
    if ActiveBlock portOf retime w t then
      if r = 0 then
        match w.get? t with
        | some (.stop _ _) => some (.house pad)
        | some e => some e
        | none => some (.house pad)
      else if hlt : r - 1 < n then
        if hStop : retime (portOf ⟨r - 1, hlt⟩) = t ∧
            ∃ t₀ s, w.get? t₀ = some (.stop (portOf ⟨r - 1, hlt⟩) s) then
          some (.stop (portOf ⟨r - 1, hlt⟩) hStop.2.choose_spec.choose)
        else
          some (.house pad)
      else
        none
    else
      none

private theorem retimeSlot_isSome {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t r : Nat} (hr : r < n + 1) :
    (retimeSlot portOf pad retime w t r).isSome = true ↔ ActiveBlock portOf retime w t := by
  unfold retimeSlot
  by_cases hA : ActiveBlock portOf retime w t
  · rw [ite_eq_left hA]
    constructor
    · intro _
      exact hA
    · intro _
      by_cases h0 : r = 0
      · rw [ite_eq_left h0]
        cases w.get? t with
        | none => rfl
        | some e => cases e <;> rfl
      · have hlt : r - 1 < n := by omega
        rw [ite_eq_right h0, dite_eq_left hlt]
        split <;> rfl
  · rw [ite_eq_right hA]
    simp [hA]

/-- Strip every original stop from `w` (replacing it with `house pad`), pad finite tails up to
the last retimed stop with `house pad`, and reinsert each stopped port `portOf i`'s stop at
`stopTick n (retime (portOf i)) i`. -/
noncomputable def retimeWord {P U S Inv Resp H : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H)) : Word (ImplEvent P U S Inv Resp H) where
  get? k := retimeSlot portOf pad retime w (k / (n + 1)) (k % (n + 1))
  noHoles := by
    intro k₁ k₂ hlt h₂
    have hA₂ : ActiveBlock portOf retime w (k₂ / (n + 1)) :=
      (retimeSlot_isSome (Nat.mod_lt k₂ (Nat.succ_pos n))).mp h₂
    have hA₁ : ActiveBlock portOf retime w (k₁ / (n + 1)) :=
      activeBlock_mono (div_mono (Nat.le_of_lt hlt)) hA₂
    exact (retimeSlot_isSome (Nat.mod_lt k₁ (Nat.succ_pos n))).mpr hA₁

theorem retimeWord_full {P U S Inv Resp H : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H)) (full : ∀ i, (w.get? i).isSome) :
    ∀ i, ((retimeWord portOf pad retime w).get? i).isSome := by
  intro i
  exact (retimeSlot_isSome (Nat.mod_lt i (Nat.succ_pos n))).mpr (Or.inl (full _))

/-! ## Event Lookup and Finiteness Lemmas -/

theorem retimeWord_get?_origTick_nonStop {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t : Nat} {e : ImplEvent P U S Inv Resp H}
    (ht : w.get? t = some e) (hns : e.toStop = none) :
    (retimeWord portOf pad retime w).get? (origTick n t) = some e := by
  have hA : ActiveBlock portOf retime w t := Or.inl (by simp [ht])
  change retimeSlot portOf pad retime w
    (origTick n t / (n + 1)) (origTick n t % (n + 1)) = some e
  rw [origTick_div, origTick_mod]
  unfold retimeSlot
  rw [ite_eq_left hA, ite_eq_left rfl, ht]
  cases e with
  | stop _ _ => simp [ImplEvent.toStop] at hns
  | user _ _ => rfl
  | inv _ _ => rfl
  | resp _ _ => rfl
  | house _ => rfl

theorem retimeWord_get?_origTick_stop {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t : Nat} {p : P} {s : S}
    (ht : w.get? t = some (.stop p s)) :
    (retimeWord portOf pad retime w).get? (origTick n t) = some (.house pad) := by
  have hA : ActiveBlock portOf retime w t := Or.inl (by simp [ht])
  change retimeSlot portOf pad retime w
    (origTick n t / (n + 1)) (origTick n t % (n + 1)) = some (.house pad)
  rw [origTick_div, origTick_mod]
  unfold retimeSlot
  rw [ite_eq_left hA, ite_eq_left rfl, ht]

theorem retimeWord_get?_origTick_none_of_active {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t : Nat}
    (ht : w.get? t = none) (hA : ActiveBlock portOf retime w t) :
    (retimeWord portOf pad retime w).get? (origTick n t) = some (.house pad) := by
  change retimeSlot portOf pad retime w
    (origTick n t / (n + 1)) (origTick n t % (n + 1)) = some (.house pad)
  rw [origTick_div, origTick_mod]
  unfold retimeSlot
  rw [ite_eq_left hA, ite_eq_left rfl, ht]

theorem retimeWord_get?_of_not_active {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {k : Nat}
    (hNA : ¬ ActiveBlock portOf retime w (k / (n + 1))) :
    (retimeWord portOf pad retime w).get? k = none := by
  change retimeSlot portOf pad retime w (k / (n + 1)) (k % (n + 1)) = none
  unfold retimeSlot
  rw [ite_eq_right hNA]

theorem retimeWord_get?_origTick_eq_some {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t : Nat} {e : ImplEvent P U S Inv Resp H}
    (h : (retimeWord portOf pad retime w).get? (origTick n t) = some e) :
    (w.get? t = some e ∧ e.toStop = none) ∨
      (e = .house pad ∧ (w.get? t = none ∨ ∃ p s, w.get? t = some (.stop p s))) := by
  change retimeSlot portOf pad retime w
    (origTick n t / (n + 1)) (origTick n t % (n + 1)) = some e at h
  rw [origTick_div, origTick_mod] at h
  unfold retimeSlot at h
  by_cases hA : ActiveBlock portOf retime w t
  · rw [ite_eq_left hA, ite_eq_left rfl] at h
    cases ht : w.get? t with
    | none =>
      rw [ht] at h
      cases h
      exact Or.inr ⟨rfl, Or.inl rfl⟩
    | some a =>
      rw [ht] at h
      cases a with
      | stop p s =>
        cases h
        exact Or.inr ⟨rfl, Or.inr ⟨p, s, rfl⟩⟩
      | user _ _ => cases h; exact Or.inl ⟨rfl, rfl⟩
      | inv _ _ => cases h; exact Or.inl ⟨rfl, rfl⟩
      | resp _ _ => cases h; exact Or.inl ⟨rfl, rfl⟩
      | house _ => cases h; exact Or.inl ⟨rfl, rfl⟩
  · rw [ite_eq_right hA] at h
    cases h

theorem retimeWord_get?_stopTick_eq_some {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t : Nat} {i : Fin n}
    {e : ImplEvent P U S Inv Resp H}
    (h : (retimeWord portOf pad retime w).get? (stopTick n t i) = some e) :
    e = .house pad ∨
      (retime (portOf i) = t ∧
        ∃ s t₀, e = .stop (portOf i) s ∧ w.get? t₀ = some (.stop (portOf i) s)) := by
  change retimeSlot portOf pad retime w
    (stopTick n t i / (n + 1)) (stopTick n t i % (n + 1)) = some e at h
  rw [stopTick_div, stopTick_mod] at h
  unfold retimeSlot at h
  by_cases hA : ActiveBlock portOf retime w t
  · have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
    have hlt : i.val + 1 - 1 < n := i.isLt
    rw [ite_eq_left hA, ite_eq_right hne, dite_eq_left hlt] at h
    by_cases hCond : retime (portOf ⟨i.val + 1 - 1, hlt⟩) = t ∧
        ∃ t₀ s, w.get? t₀ = some (.stop (portOf ⟨i.val + 1 - 1, hlt⟩) s)
    · rw [dite_eq_left hCond] at h
      cases h
      exact Or.inr ⟨hCond.1, hCond.2.choose_spec.choose, hCond.2.choose, rfl,
        hCond.2.choose_spec.choose_spec⟩
    · rw [dite_eq_right hCond] at h
      cases h
      exact Or.inl rfl
  · rw [ite_eq_right hA] at h
    cases h

private theorem orig_none_of_retime_origTick_none {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {t : Nat}
    (hNone : (retimeWord portOf pad retime w).get? (origTick n t) = none) :
    w.get? t = none := by
  cases ht : w.get? t with
  | none => rfl
  | some a =>
    have hA : ActiveBlock portOf retime w t := Or.inl (by simp [ht])
    have hSome := (retimeSlot_isSome (portOf := portOf) (pad := pad) (retime := retime)
      (w := w) (t := t) (r := 0) (Nat.succ_pos n)).mpr hA
    have hEq : (retimeWord portOf pad retime w).get? (origTick n t) =
        retimeSlot portOf pad retime w t 0 := by
      change retimeSlot portOf pad retime w
        (origTick n t / (n + 1)) (origTick n t % (n + 1)) = _
      rw [origTick_div, origTick_mod]
    rw [hEq] at hNone
    simp [hNone] at hSome

theorem retimeWord_get?_eq_nonStop_nonHouse {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {k : Nat} {e : ImplEvent P U S Inv Resp H}
    (hns : e.toStop = none) (hnh : ∀ h, e ≠ .house h) :
    (retimeWord portOf pad retime w).get? k = some e ↔
      ∃ t, k = origTick n t ∧ w.get? t = some e := by
  constructor
  · intro hAt
    rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · rcases retimeWord_get?_origTick_eq_some hAt with ⟨ht, _⟩ | ⟨rfl, _⟩
      · exact ⟨t, rfl, ht⟩
      · exact (hnh pad rfl).elim
    · rcases retimeWord_get?_stopTick_eq_some hAt with rfl | ⟨_, _, _, rfl, _⟩
      · exact (hnh pad rfl).elim
      · simp [ImplEvent.toStop] at hns
  · rintro ⟨t, rfl, ht⟩
    exact retimeWord_get?_origTick_nonStop ht hns

theorem retimeWord_get?_eq_user {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {k : Nat} {p : P} {u : U} :
    (retimeWord portOf pad retime w).get? k = some (.user p u) ↔
      ∃ t, k = origTick n t ∧ w.get? t = some (.user p u) :=
  retimeWord_get?_eq_nonStop_nonHouse rfl (fun _ h => by cases h)

theorem retimeWord_get?_eq_inv {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {k : Nat} {p : P} {req : Inv} :
    (retimeWord portOf pad retime w).get? k = some (.inv p req) ↔
      ∃ t, k = origTick n t ∧ w.get? t = some (.inv p req) :=
  retimeWord_get?_eq_nonStop_nonHouse rfl (fun _ h => by cases h)

theorem retimeWord_get?_eq_resp {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {k : Nat} {p : P} {reply : Resp} :
    (retimeWord portOf pad retime w).get? k = some (.resp p reply) ↔
      ∃ t, k = origTick n t ∧ w.get? t = some (.resp p reply) :=
  retimeWord_get?_eq_nonStop_nonHouse rfl (fun _ h => by cases h)

private theorem fin_bounded : ∀ (n : Nat) (f : Fin n → Nat), ∃ B, ∀ i : Fin n, f i ≤ B
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | n + 1, f => by
    obtain ⟨B, hB⟩ := fin_bounded n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    refine ⟨max B (f ⟨n, Nat.lt_succ_self n⟩), fun i => ?_⟩
    by_cases h : i.val < n
    · exact Nat.le_trans (hB ⟨i.val, h⟩) (Nat.le_max_left _ _)
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
      subst hi
      exact Nat.le_max_right _ _

/-- Finite original words stay finite after retiming (padded only with `house pad`). -/
theorem retimeWord_finite {P U S Inv Resp H : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H))
    (hFin : ∃ L, ∀ t ≥ L, w.get? t = none) :
    ∃ K, ∀ k ≥ K, (retimeWord portOf pad retime w).get? k = none := by
  obtain ⟨L, hL⟩ := hFin
  obtain ⟨B, hB⟩ := fin_bounded n (fun i => retime (portOf i))
  let M := max L (B + 1)
  refine ⟨origTick n M, fun k hk => ?_⟩
  have hdiv : M ≤ k / (n + 1) := by
    have h := div_mono (n := n) hk
    rwa [origTick_div] at h
  apply retimeWord_get?_of_not_active
  rintro (hSome | ⟨i, _, hle⟩)
  · have hgeL : L ≤ k / (n + 1) := Nat.le_trans (Nat.le_max_left L (B + 1)) hdiv
    rw [hL (k / (n + 1)) hgeL] at hSome
    cases hSome
  · have hgeB : B + 1 ≤ k / (n + 1) := Nat.le_trans (Nat.le_max_right L (B + 1)) hdiv
    have hi := hB i
    omega

/-! ## Preservation of User / Non-Stop Subsequences and Stopped Port Set -/

private theorem retimeWord_bind_origTick {P U S Inv Resp H β : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H))
    (f : ImplEvent P U S Inv Resp H → Option β)
    (hStop : ∀ p s, f (.stop p s) = none)
    (hHouse : ∀ h, f (.house h) = none) (t : Nat) :
    ((retimeWord portOf pad retime w).get? (origTick n t)).bind f = (w.get? t).bind f := by
  cases ht : w.get? t with
  | none =>
    by_cases hA : ActiveBlock portOf retime w t
    · rw [retimeWord_get?_origTick_none_of_active ht hA]
      exact hHouse pad
    · have hNA : ¬ ActiveBlock portOf retime w (origTick n t / (n + 1)) := by
        rwa [origTick_div]
      rw [retimeWord_get?_of_not_active hNA]
  | some e =>
    cases e with
    | stop p s =>
      rw [retimeWord_get?_origTick_stop ht]
      exact (hHouse pad).trans (hStop p s).symm
    | user p u => rw [retimeWord_get?_origTick_nonStop ht rfl]
    | inv p req => rw [retimeWord_get?_origTick_nonStop ht rfl]
    | resp p rep => rw [retimeWord_get?_origTick_nonStop ht rfl]
    | house h => rw [retimeWord_get?_origTick_nonStop ht rfl]

private theorem retimeWord_bind_stopTick {P U S Inv Resp H β : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H))
    (f : ImplEvent P U S Inv Resp H → Option β)
    (hStop : ∀ p s, f (.stop p s) = none)
    (hHouse : ∀ h, f (.house h) = none) (t : Nat) (i : Fin n) :
    ((retimeWord portOf pad retime w).get? (stopTick n t i)).bind f = none := by
  cases hAt : (retimeWord portOf pad retime w).get? (stopTick n t i) with
  | none => rfl
  | some e =>
    rcases retimeWord_get?_stopTick_eq_some hAt with rfl | ⟨_, s, _, rfl, _⟩
    · exact hHouse pad
    · exact hStop (portOf i) s

private theorem retimeWord_count_stop_tail {P U S Inv Resp H β : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H))
    (f : ImplEvent P U S Inv Resp H → Option β)
    (hStop : ∀ p s, f (.stop p s) = none)
    (hHouse : ∀ h, f (.house h) = none) (t : Nat) :
    ∀ r ≤ n,
      (retimeWord portOf pad retime w).count f (origTick n t + 1 + r) =
        (retimeWord portOf pad retime w).count f (origTick n t + 1)
  | 0, _ => rfl
  | r + 1, hr => by
    have hlt : r < n := by omega
    have heq : origTick n t + 1 + r = stopTick n t ⟨r, hlt⟩ := by
      change origTick n t + 1 + r = origTick n t + (r + 1)
      omega
    have hbind : ((retimeWord portOf pad retime w).get? (origTick n t + 1 + r)).bind f = none := by
      rw [heq]
      exact retimeWord_bind_stopTick portOf pad retime w f hStop hHouse t ⟨r, hlt⟩
    rw [show origTick n t + 1 + (r + 1) = (origTick n t + 1 + r) + 1 by omega,
      Word.count_succ, hbind, Option.isSome_none, ite_eq_right (by decide), Nat.add_zero]
    exact retimeWord_count_stop_tail portOf pad retime w f hStop hHouse t r (by omega)

private theorem retimeWord_count_origTick {P U S Inv Resp H β : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H))
    (f : ImplEvent P U S Inv Resp H → Option β)
    (hStop : ∀ p s, f (.stop p s) = none)
    (hHouse : ∀ h, f (.house h) = none) :
    ∀ t, (retimeWord portOf pad retime w).count f (origTick n t) = w.count f t
  | 0 => by
    rw [origTick_zero, Word.count_zero, Word.count_zero]
  | t + 1 => by
    have hstep : origTick n (t + 1) = origTick n t + 1 + n := by
      unfold origTick
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hstep,
      retimeWord_count_stop_tail portOf pad retime w f hStop hHouse t n (Nat.le_refl n),
      Word.count_succ, Word.count_succ,
      retimeWord_count_origTick portOf pad retime w f hStop hHouse t,
      retimeWord_bind_origTick portOf pad retime w f hStop hHouse t]

/-- Any partial projection that ignores `stop` and `house` events is preserved verbatim
by `retimeWord`. In particular, no ordinary user, invocation, or reply event moves
relative to any other. -/
theorem retimeWord_filterMap_of_ignoreStopHouse {P U S Inv Resp H β : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H))
    (f : ImplEvent P U S Inv Resp H → Option β)
    (hStop : ∀ p s, f (.stop p s) = none)
    (hHouse : ∀ h, f (.house h) = none) :
    (retimeWord portOf pad retime w).filterMap f = w.filterMap f := by
  apply Word.ext
  funext k
  suffices ∀ b, ((retimeWord portOf pad retime w).filterMap f).get? k = some b ↔
      (w.filterMap f).get? k = some b by
    cases h₁ : ((retimeWord portOf pad retime w).filterMap f).get? k <;>
    cases h₂ : (w.filterMap f).get? k
    · rfl
    · exact absurd ((this _).mpr h₂) (by rw [h₁]; intro h; cases h)
    · exact absurd ((this _).mp h₁) (by rw [h₂]; intro h; cases h)
    · have := (this _).mp h₁
      rw [h₂] at this
      exact this.symm
  intro b
  rw [Word.filterMap_get?_iff, Word.filterMap_get?_iff]
  constructor
  · rintro ⟨m, hcnt, hbind⟩
    rcases tick_cases n m with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · refine ⟨t, ?_, ?_⟩
      · rwa [← retimeWord_count_origTick portOf pad retime w f hStop hHouse t]
      · rwa [← retimeWord_bind_origTick portOf pad retime w f hStop hHouse t]
    · rw [retimeWord_bind_stopTick portOf pad retime w f hStop hHouse] at hbind
      cases hbind
  · rintro ⟨t, hcnt, hbind⟩
    refine ⟨origTick n t, ?_, ?_⟩
    · rw [retimeWord_count_origTick portOf pad retime w f hStop hHouse t]
      exact hcnt
    · rw [retimeWord_bind_origTick portOf pad retime w f hStop hHouse t]
      exact hbind

/-- The exact combined user subsequence is unchanged by `retimeWord`. -/
theorem retimeWord_filterMap_toUser {P U S Inv Resp H : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    (w : Word (ImplEvent P U S Inv Resp H)) :
    (retimeWord portOf pad retime w).filterMap ImplEvent.toUser =
      w.filterMap ImplEvent.toUser :=
  retimeWord_filterMap_of_ignoreStopHouse portOf pad retime w ImplEvent.toUser
    (fun _ _ => rfl) (fun _ => rfl)

/-- The set of stopped ports is unchanged by `retimeWord`. -/
theorem retimeWord_stoppedPort_iff {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} (p : P) :
    (∃ k s, (retimeWord portOf pad retime w).get? k = some (.stop p s)) ↔
      (∃ t s, w.get? t = some (.stop p s)) := by
  constructor
  · rintro ⟨k, s, hAt⟩
    rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · rcases retimeWord_get?_origTick_eq_some hAt with ⟨_, hns⟩ | ⟨heq, _⟩
      · simp [ImplEvent.toStop] at hns
      · cases heq
    · rcases retimeWord_get?_stopTick_eq_some hAt with heq | ⟨_, s', t₀, heq, hst⟩
      · cases heq
      · cases heq
        exact ⟨t₀, _, hst⟩
  · rintro ⟨t₀, s₀, hst⟩
    have hEx : ∃ t s, w.get? t = some (.stop (portOf (slotOf p)) s) := by
      simpa [hPortSlot p] using (⟨t₀, s₀, hst⟩ : ∃ t s, w.get? t = some (.stop p s))
    have hA : ActiveBlock portOf retime w (retime (portOf (slotOf p))) :=
      Or.inr ⟨slotOf p, hEx, Nat.le_refl _⟩
    have hne : (slotOf p).val + 1 ≠ 0 := Nat.succ_ne_zero _
    have hlt : (slotOf p).val + 1 - 1 < n := (slotOf p).isLt
    have hCond : retime (portOf ⟨(slotOf p).val + 1 - 1, hlt⟩) = retime (portOf (slotOf p)) ∧
        ∃ t s, w.get? t = some (.stop (portOf ⟨(slotOf p).val + 1 - 1, hlt⟩) s) :=
      ⟨rfl, hEx⟩
    refine ⟨stopTick n (retime p) (slotOf p), hCond.2.choose_spec.choose, ?_⟩
    have hVal : (retimeWord portOf pad retime w).get?
        (stopTick n (retime (portOf (slotOf p))) (slotOf p)) =
        some (.stop (portOf (slotOf p)) hCond.2.choose_spec.choose) := by
      change retimeSlot portOf pad retime w
        (stopTick n (retime (portOf (slotOf p))) (slotOf p) / (n + 1))
        (stopTick n (retime (portOf (slotOf p))) (slotOf p) % (n + 1)) = _
      rw [stopTick_div, stopTick_mod]
      unfold retimeSlot
      rw [ite_eq_left hA, ite_eq_right hne, dite_eq_left hlt, dite_eq_left hCond]
      rfl
    simpa [hPortSlot p] using hVal

/-! ## `BlockingStep` Stop Uniqueness and Retimed Replays -/

private theorem blockingStep_remote_eq
    {P U S Inv Resp H Local : Type} {p : P}
    {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop}
    {pre post : ClientPhase Local Inv} {e : ImplEvent P U S Inv Resp H}
    (step : BlockingStep p visibleStep invokes returns pre e post)
    (other : e.portOf ≠ some p) : post = pre := by
  cases step with
  | remote _ => rfl
  | visible _ => exact (other rfl).elim
  | invoke _ => exact (other rfl).elim
  | respond _ => exact (other rfl).elim
  | stopRunning => exact (other rfl).elim
  | stopBlocked => exact (other rfl).elim

private theorem blockingStep_stop_post
    {P U S Inv Resp H Local : Type} {p : P}
    {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop}
    {pre post : ClientPhase Local Inv} {s : S}
    (step : BlockingStep (H := H) p visibleStep invokes returns pre (.stop p s) post) :
    post = .stopped := by
  cases step with
  | remote other => exact (other rfl).elim
  | stopRunning => rfl
  | stopBlocked => rfl

/-- `BlockingStep` forbids repeated stops at the same port: both tick and label are unique. -/
theorem blocking_stop_unique
    {P U S Inv Resp H Local : Type} {p : P}
    {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop}
    {returns : Local → Inv → Resp → Local → Prop}
    {w : Word (ImplEvent P U S Inv Resp H)} {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {t₁ t₂ : Nat} {s₁ s₂ : S}
    (h₁ : w.get? t₁ = some (.stop p s₁)) (h₂ : w.get? t₂ = some (.stop p s₂)) :
    t₁ = t₂ ∧ s₁ = s₂ := by
  rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact (quiet_after_stop run h₁ t₂ hlt (.stop p s₂) h₂ rfl).elim
  · subst heq
    rw [h₁] at h₂
    cases h₂
    exact ⟨rfl, rfl⟩
  · exact (quiet_after_stop run h₂ t₁ hgt (.stop p s₁) h₁ rfl).elim

theorem retimeWord_get?_stopTick_stop
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)}
    {i : Fin n} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep (portOf i) visibleStep invokes returns) (.running initial) w)
    {t₀ : Nat} {s : S} (hStop : w.get? t₀ = some (.stop (portOf i) s)) :
    (retimeWord portOf pad retime w).get? (stopTick n (retime (portOf i)) i) =
      some (.stop (portOf i) s) := by
  have hEx : ∃ t₀' s', w.get? t₀' = some (.stop (portOf i) s') := ⟨t₀, s, hStop⟩
  have hA : ActiveBlock portOf retime w (retime (portOf i)) :=
    Or.inr ⟨i, hEx, Nat.le_refl _⟩
  change retimeSlot portOf pad retime w
    (stopTick n (retime (portOf i)) i / (n + 1))
    (stopTick n (retime (portOf i)) i % (n + 1)) = some (.stop (portOf i) s)
  rw [stopTick_div, stopTick_mod]
  unfold retimeSlot
  have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hlt : i.val + 1 - 1 < n := i.isLt
  rw [ite_eq_left hA, ite_eq_right hne, dite_eq_left hlt]
  have hCond : retime (portOf ⟨i.val + 1 - 1, hlt⟩) = retime (portOf i) ∧
      ∃ t₀' s', w.get? t₀' = some (.stop (portOf ⟨i.val + 1 - 1, hlt⟩) s') :=
    ⟨rfl, hEx⟩
  rw [dite_eq_left hCond]
  have hEq := (blocking_stop_unique run hCond.2.choose_spec.choose_spec hStop).2
  exact congrArg (fun lbl => some (ImplEvent.stop (U := U) (Inv := Inv) (Resp := Resp)
    (H := H) (portOf i) lbl)) hEq

theorem retimeWord_get?_stopTick_of_slot
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {t₀ : Nat} {s : S} (hStop : w.get? t₀ = some (.stop p s)) :
    (retimeWord portOf pad retime w).get? (stopTick n (retime p) (slotOf p)) =
      some (.stop p s) := by
  have hrun : WordReplay (BlockingStep (portOf (slotOf p)) visibleStep invokes returns)
      (.running initial) w := by
    simpa [hPortSlot p] using run
  have hst : w.get? t₀ = some (.stop (portOf (slotOf p)) s) := by
    simpa [hPortSlot p] using hStop
  simpa [hPortSlot p] using
    retimeWord_get?_stopTick_stop (portOf := portOf) (pad := pad) (retime := retime) hrun hst

/-- Exact characterization of every stop event in `retimeWord`: port `p` stops in `retimeWord`
with label `s` at tick `k` iff `k` is its unique retimed slot and `p` stopped with `s` in `w`. -/
theorem retimeWord_get?_eq_stop_iff
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    (hSlotPort : ∀ i, slotOf (portOf i) = i)
    {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {k : Nat} {s : S} :
    (retimeWord portOf pad retime w).get? k = some (.stop p s) ↔
      k = stopTick n (retime p) (slotOf p) ∧ ∃ t₀, w.get? t₀ = some (.stop p s) := by
  constructor
  · intro hAt
    rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · rcases retimeWord_get?_origTick_eq_some hAt with ⟨_, hns⟩ | ⟨heq, _⟩
      · simp [ImplEvent.toStop] at hns
      · cases heq
    · rcases retimeWord_get?_stopTick_eq_some hAt with heq | ⟨hret, s', t₀, heq, hst⟩
      · cases heq
      · cases heq
        exact ⟨by rw [hret, hSlotPort i], t₀, hst⟩
  · rintro ⟨rfl, t₀, hst⟩
    exact retimeWord_get?_stopTick_of_slot hPortSlot run hst

/-- Exact stopped `(port, label)` set preservation on raw events. -/
theorem retimeWord_exists_stop_iff
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    (hSlotPort : ∀ i, slotOf (portOf i) = i)
    {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    (s : S) :
    (∃ k, (retimeWord portOf pad retime w).get? k = some (.stop p s)) ↔
      (∃ t, w.get? t = some (.stop p s)) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ((retimeWord_get?_eq_stop_iff hPortSlot hSlotPort run).mp hk).2
  · rintro ⟨t, ht⟩
    exact ⟨stopTick n (retime p) (slotOf p),
      (retimeWord_get?_eq_stop_iff hPortSlot hSlotPort run).mpr ⟨rfl, t, ht⟩⟩

private theorem retimeWord_portOf_ne_after_origStop
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hSlotPort : ∀ i, slotOf (portOf i) = i)
    {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {t₀ : Nat} {s₀ : S} (hStop : w.get? t₀ = some (.stop p s₀))
    {k : Nat} (hgt : origTick n t₀ < k) (hne : k ≠ stopTick n (retime p) (slotOf p))
    {e : ImplEvent P U S Inv Resp H}
    (hAt : (retimeWord portOf pad retime w).get? k = some e) :
    e.portOf ≠ some p := by
  rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
  · have htt₀ : t₀ < t := origTick_lt_origTick.mp hgt
    rcases retimeWord_get?_origTick_eq_some hAt with ⟨ht, _⟩ | ⟨rfl, _⟩
    · exact quiet_after_stop run hStop t htt₀ e ht
    · simp [ImplEvent.portOf]
  · rcases retimeWord_get?_stopTick_eq_some hAt with rfl | ⟨hret, _, _, rfl, _⟩
    · simp [ImplEvent.portOf]
    · intro hEq
      have hp : portOf i = p := Option.some.inj hEq
      have hi : i = slotOf p := by rw [← hp, hSlotPort i]
      have ht : t = retime p := by rw [← hret, hp]
      exact hne (by rw [ht, hi])

private def liftedState {α : Type} (s : Nat → α) (n k : Nat) : α :=
  if k % (n + 1) = 0 then s (k / (n + 1)) else s (k / (n + 1) + 1)

private theorem liftedState_origTick {α : Type} (s : Nat → α) (n t : Nat) :
    liftedState s n (origTick n t) = s t := by
  unfold liftedState
  rw [origTick_mod, origTick_div, ite_eq_left rfl]

private theorem liftedState_origTick_succ {α : Type} (s : Nat → α) (n t : Nat) :
    liftedState s n (origTick n t + 1) = s (t + 1) := by
  cases n with
  | zero =>
    have h : origTick 0 t + 1 = origTick 0 (t + 1) := by simp [origTick]
    rw [h, liftedState_origTick]
  | succ m =>
    have hdm := block_div_mod (n := m + 1) (t := t) (r := 1) (by omega)
    unfold liftedState origTick
    rw [hdm.2, hdm.1, ite_eq_right (by omega)]

private theorem liftedState_stopTick {α : Type} (s : Nat → α) (n t : Nat) (i : Fin n) :
    liftedState s n (stopTick n t i) = s (t + 1) := by
  unfold liftedState
  rw [stopTick_mod, stopTick_div, ite_eq_right (Nat.succ_ne_zero _)]

private theorem liftedState_stopTick_succ {α : Type} (s : Nat → α) (n t : Nat) (i : Fin n) :
    liftedState s n (stopTick n t i + 1) = s (t + 1) := by
  by_cases h : i.val + 1 < n
  · have heq : stopTick n t i + 1 = t * (n + 1) + (i.val + 2) := by
      unfold stopTick
      omega
    have hdm := block_div_mod (n := n) (t := t) (r := i.val + 2) (by omega)
    unfold liftedState
    rw [heq, hdm.2, hdm.1, ite_eq_right (by omega)]
  · have heq : stopTick n t i + 1 = origTick n (t + 1) := by
      have hi : i.val + 1 = n := by have := i.isLt; omega
      unfold stopTick origTick
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [heq, liftedState_origTick]

private def stopRetimedState {Local Inv : Type}
    (s : Nat → ClientPhase Local Inv) (n t₀ kStop k : Nat) : ClientPhase Local Inv :=
  if k ≤ origTick n t₀ then
    liftedState s n k
  else if k ≤ kStop then
    s t₀
  else
    .stopped

private theorem stopRetimedState_of_le {Local Inv : Type}
    {s : Nat → ClientPhase Local Inv} {n t₀ kStop k : Nat}
    (h : k ≤ origTick n t₀) :
    stopRetimedState s n t₀ kStop k = liftedState s n k := by
  unfold stopRetimedState
  rw [ite_eq_left h]

private theorem stopRetimedState_between {Local Inv : Type}
    {s : Nat → ClientPhase Local Inv} {n t₀ kStop k : Nat}
    (hlo : origTick n t₀ ≤ k) (hhi : k ≤ kStop) :
    stopRetimedState s n t₀ kStop k = s t₀ := by
  rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
  · rw [stopRetimedState_of_le (Nat.le_refl _), liftedState_origTick]
  · unfold stopRetimedState
    rw [ite_eq_right (by omega), ite_eq_left hhi]

private theorem stopRetimedState_of_gt {Local Inv : Type}
    {s : Nat → ClientPhase Local Inv} {n t₀ kStop k : Nat}
    (hOrd : origTick n t₀ < kStop) (h : kStop < k) :
    stopRetimedState s n t₀ kStop k = .stopped := by
  unfold stopRetimedState
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private noncomputable def retimeReplayNoStop
    {P U S Inv Resp H Local : Type} {n : Nat}
    (portOf : Fin n → P) (pad : H) (retime : P → Nat)
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    (hNoStop : ∀ t s, w.get? t ≠ some (.stop p s)) :
    WordReplay (BlockingStep p visibleStep invokes returns) (.running initial)
      (retimeWord portOf pad retime w) where
  state := liftedState run.state n
  start := by
    rw [← origTick_zero n, liftedState_origTick, run.start]
  occurs k e hAt := by
    rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · rw [liftedState_origTick, liftedState_origTick_succ]
      rcases retimeWord_get?_origTick_eq_some hAt with ⟨ht, _⟩ | ⟨rfl, ht | ⟨q, s, ht⟩⟩
      · exact run.occurs t e ht
      · rw [run.idle t ht]
        exact .remote (by simp [ImplEvent.portOf])
      · have hne : q ≠ p := fun hq => hNoStop t s (hq ▸ ht)
        have hEq := blockingStep_remote_eq (run.occurs t (.stop q s) ht)
          (by simp [ImplEvent.portOf, hne])
        rw [hEq]
        exact .remote (by simp [ImplEvent.portOf])
    · rw [liftedState_stopTick, liftedState_stopTick_succ]
      rcases retimeWord_get?_stopTick_eq_some hAt with rfl | ⟨_, s, t₀, rfl, hst⟩
      · exact .remote (by simp [ImplEvent.portOf])
      · have hne : portOf i ≠ p := fun hq => hNoStop t₀ s (hq ▸ hst)
        exact .remote (by simp [ImplEvent.portOf, hne])
  idle k hNone := by
    rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
    · rw [liftedState_origTick, liftedState_origTick_succ]
      exact run.idle t (orig_none_of_retime_origTick_none hNone)
    · rw [liftedState_stopTick, liftedState_stopTick_succ]

private noncomputable def retimeReplayStop
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    (hSlotPort : ∀ i, slotOf (portOf i) = i)
    (pad : H) (retime : P → Nat)
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    {t₀ : Nat} {s₀ : S} (hStop : w.get? t₀ = some (.stop p s₀))
    (hLater : t₀ ≤ retime p) :
    WordReplay (BlockingStep p visibleStep invokes returns) (.running initial)
      (retimeWord portOf pad retime w) where
  state := stopRetimedState run.state n t₀ (stopTick n (retime p) (slotOf p))
  start := by
    rw [stopRetimedState_of_le (Nat.zero_le _), ← origTick_zero n, liftedState_origTick, run.start]
  occurs k e hAt := by
    have hOrigLt : origTick n t₀ < stopTick n (retime p) (slotOf p) :=
      origTick_lt_stopTick.mpr hLater
    by_cases h1 : k < origTick n t₀
    · rw [stopRetimedState_of_le (Nat.le_of_lt h1), stopRetimedState_of_le h1]
      rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
      · have htt₀ : t < t₀ := origTick_lt_origTick.mp h1
        rw [liftedState_origTick, liftedState_origTick_succ]
        rcases retimeWord_get?_origTick_eq_some hAt with ⟨ht, _⟩ | ⟨rfl, ht | ⟨q, s, ht⟩⟩
        · exact run.occurs t e ht
        · rw [run.idle t ht]
          exact .remote (by simp [ImplEvent.portOf])
        · have hne : q ≠ p := fun hq => by
            have := (blocking_stop_unique run (hq ▸ ht) hStop).1
            omega
          have hEq := blockingStep_remote_eq (run.occurs t (.stop q s) ht)
            (by simp [ImplEvent.portOf, hne])
          rw [hEq]
          exact .remote (by simp [ImplEvent.portOf])
      · have htt₀ : t < t₀ := stopTick_lt_origTick.mp h1
        rw [liftedState_stopTick, liftedState_stopTick_succ]
        rcases retimeWord_get?_stopTick_eq_some hAt with rfl | ⟨hret, _, _, rfl, _⟩
        · exact .remote (by simp [ImplEvent.portOf])
        · have hne : portOf i ≠ p := fun hq => by
            rw [hq] at hret
            omega
          exact .remote (by simp [ImplEvent.portOf, hne])
    · by_cases h2 : k = origTick n t₀
      · subst h2
        rw [stopRetimedState_between (Nat.le_refl _) (Nat.le_of_lt hOrigLt),
          stopRetimedState_between (Nat.le_succ _) hOrigLt]
        have hPad :=
          retimeWord_get?_origTick_stop (portOf := portOf) (pad := pad) (retime := retime) hStop
        rw [hPad] at hAt
        cases hAt
        exact .remote (by simp [ImplEvent.portOf])
      · by_cases h3 : k = stopTick n (retime p) (slotOf p)
        · subst h3
          rw [stopRetimedState_between (Nat.le_of_lt hOrigLt) (Nat.le_refl _),
            stopRetimedState_of_gt hOrigLt (Nat.lt_succ_self _)]
          have hMoved :=
            retimeWord_get?_stopTick_of_slot (pad := pad) (retime := retime) hPortSlot run hStop
          rw [hMoved] at hAt
          cases hAt
          have hStep := run.occurs t₀ (.stop p s₀) hStop
          have hPost := blockingStep_stop_post hStep
          rw [hPost] at hStep
          exact hStep
        · have hgt : origTick n t₀ < k := by omega
          have hPortNe := retimeWord_portOf_ne_after_origStop hSlotPort run hStop hgt h3 hAt
          by_cases h4 : k < stopTick n (retime p) (slotOf p)
          · rw [stopRetimedState_between (Nat.le_of_lt hgt) (Nat.le_of_lt h4),
              stopRetimedState_between (by omega) h4]
            exact .remote hPortNe
          · have hgtStop : stopTick n (retime p) (slotOf p) < k := by omega
            rw [stopRetimedState_of_gt hOrigLt hgtStop,
              stopRetimedState_of_gt hOrigLt (Nat.lt_succ_of_lt hgtStop)]
            exact .remote hPortNe
  idle k hNone := by
    have hOrigLt : origTick n t₀ < stopTick n (retime p) (slotOf p) :=
      origTick_lt_stopTick.mpr hLater
    by_cases h1 : k < origTick n t₀
    · rw [stopRetimedState_of_le (Nat.le_of_lt h1), stopRetimedState_of_le h1]
      rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, i, rfl⟩
      · rw [liftedState_origTick, liftedState_origTick_succ]
        exact run.idle t (orig_none_of_retime_origTick_none hNone)
      · rw [liftedState_stopTick, liftedState_stopTick_succ]
    · by_cases h2 : k = origTick n t₀
      · subst h2
        rw [stopRetimedState_between (Nat.le_refl _) (Nat.le_of_lt hOrigLt),
          stopRetimedState_between (Nat.le_succ _) hOrigLt]
      · by_cases h3 : k = stopTick n (retime p) (slotOf p)
        · subst h3
          have hMoved :=
            retimeWord_get?_stopTick_of_slot (pad := pad) (retime := retime) hPortSlot run hStop
          rw [hMoved] at hNone
          cases hNone
        · have hgt : origTick n t₀ < k := by omega
          by_cases h4 : k < stopTick n (retime p) (slotOf p)
          · rw [stopRetimedState_between (Nat.le_of_lt hgt) (Nat.le_of_lt h4),
              stopRetimedState_between (by omega) h4]
          · have hgtStop : stopTick n (retime p) (slotOf p) < k := by omega
            rw [stopRetimedState_of_gt hOrigLt hgtStop,
              stopRetimedState_of_gt hOrigLt (Nat.lt_succ_of_lt hgtStop)]

/-- Explicit retimed `BlockingStep` replay for port `p` over `retimeWord`:
if `p` stopped at `t₀`, it stutters in its saved pre-stop phase `run.state t₀` until
`stopTick n (retime p) (slotOf p)`, then transitions to `.stopped`. -/
noncomputable def retimeReplay
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    (hSlotPort : ∀ i, slotOf (portOf i) = i)
    (pad : H) (retime : P → Nat)
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    (hretime : ∀ t s, w.get? t = some (.stop p s) → t ≤ retime p) :
    WordReplay (BlockingStep p visibleStep invokes returns) (.running initial)
      (retimeWord portOf pad retime w) := by
  classical
  exact
    if h : ∃ t₀ s, w.get? t₀ = some (.stop p s) then
      retimeReplayStop hPortSlot hSlotPort pad retime run
        h.choose_spec.choose_spec
        (hretime h.choose h.choose_spec.choose h.choose_spec.choose_spec)
    else
      retimeReplayNoStop portOf pad retime run (fun t s ht => h ⟨t, s, ht⟩)

/-! ## State-Tracking and Cut-Lifting Lemmas -/

theorem retimeReplay_state_origTick_noStop
    {P U S Inv Resp H Local : Type} {n : Nat}
    {portOf : Fin n → P} {slotOf : P → Fin n}
    (hPortSlot : ∀ q, portOf (slotOf q) = q)
    (hSlotPort : ∀ i, slotOf (portOf i) = i)
    (pad : H) (retime : P → Nat)
    {w : Word (ImplEvent P U S Inv Resp H)}
    {p : P} {visibleStep : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    {initial : Local}
    (run : WordReplay (BlockingStep p visibleStep invokes returns) (.running initial) w)
    (hretime : ∀ t s, w.get? t = some (.stop p s) → t ≤ retime p)
    (hNoStop : ∀ t s, w.get? t ≠ some (.stop p s)) (t : Nat) :
    (retimeReplay hPortSlot hSlotPort pad retime run hretime).state (origTick n t) =
      run.state t := by
  unfold retimeReplay
  have hNot : ¬ ∃ t' s', w.get? t' = some (.stop p s') := fun ⟨t', s', ht⟩ => hNoStop t' s' ht
  rw [dite_eq_right hNot]
  exact liftedState_origTick run.state n t

/-- Cut-lifting helper for `waiting_until_exit` / `no_retained_while_waiting`:
if port `p` has no response in `(i, c)` in `w` and `c ≤ retime p` whenever `p` stops in `w`,
then `retimeWord` has no `LeavesBlocked p` event in `(origTick n i, origTick n c)`. -/
theorem retimeWord_no_leavesBlocked_before_origTick
    {P U S Inv Resp H : Type} {n : Nat}
    {portOf : Fin n → P} {pad : H} {retime : P → Nat}
    {w : Word (ImplEvent P U S Inv Resp H)} {p : P} {i c : Nat}
    (hNoResp : ∀ t reply, i < t → t < c → w.get? t ≠ some (.resp p reply))
    (hCutLeRetime : (∃ t₀ s, w.get? t₀ = some (.stop p s)) → c ≤ retime p) :
    ∀ k e, origTick n i < k → k < origTick n c →
      (retimeWord portOf pad retime w).get? k = some e → ¬ LeavesBlocked p e := by
  intro k e hlo hhi hAt hLeave
  cases e with
  | user _ _ => exact hLeave
  | inv _ _ => exact hLeave
  | house _ => exact hLeave
  | resp q reply =>
    have hq : q = p := hLeave
    subst hq
    obtain ⟨t, rfl, ht⟩ := retimeWord_get?_eq_resp.mp hAt
    exact hNoResp t reply (origTick_lt_origTick.mp hlo) (origTick_lt_origTick.mp hhi) ht
  | stop q label =>
    have hq : q = p := hLeave
    subst hq
    rcases tick_cases n k with ⟨t, rfl⟩ | ⟨t, j, rfl⟩
    · rcases retimeWord_get?_origTick_eq_some hAt with ⟨_, hns⟩ | ⟨heq, _⟩
      · simp [ImplEvent.toStop] at hns
      · cases heq
    · rcases retimeWord_get?_stopTick_eq_some hAt with heq | ⟨hret, s', t₀, heq, hst⟩
      · cases heq
      · cases heq
        have hle : c ≤ t := hret ▸ hCutLeRetime ⟨t₀, _, hst⟩
        have hlt := (origTick_lt_stopTick (n := n) (i := j)).mpr hle
        omega

end DistributedAlgorithms.SharedMemory.AtomicSubstitution

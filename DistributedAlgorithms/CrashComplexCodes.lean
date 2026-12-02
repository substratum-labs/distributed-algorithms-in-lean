import DistributedAlgorithms.SetAgreementRounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-! Finite named view assignments for one fixed predecessor of a crash round. -/
namespace DistributedAlgorithms.CrashComplexFillings
open SetAgreementRounds
variable {n ℓ : Nat} {V : Type*}

/-- A dead receiver has no row. A live receiver has a set of sender identities. -/
abbrev Code (n : Nat) := Simplex n (Finset (Fin n))

/-- Enumerate just the receiver-wise products for the allowed crash sets. -/
def codes (P : Finset (Fin n)) (ℓ : Nat) : Finset (Code n) :=
  (P.powerset.filter (fun F => P.card - F.card ≤ ℓ)).biUnion fun F =>
    Fintype.piFinset fun p => if p ∈ F then
      (P.powerset.filter (F ⊆ ·)).image some else {none}

structure Legal (P : Finset (Fin n)) (ℓ : Nat) (c : Code n) : Prop where
  sub : ids c ⊆ P
  cost : P.card - (ids c).card ≤ ℓ
  view : ∀ p W, c p = some W → ids c ⊆ W ∧ W ⊆ P

theorem mem_ids {T : Simplex n V} {p} :
    p ∈ ids T ↔ ∃ a, T p = some a := by
  simp [ids, Option.isSome_iff_exists]

theorem mem_codes {P : Finset (Fin n)} {c : Code n} : c ∈ codes P ℓ ↔ Legal P ℓ c := by
  simp only [codes, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨F, ⟨sub, cost⟩, rows⟩
    have eq : ids c = F := by
      ext p
      specialize rows p
      by_cases h : p ∈ F
      · rw [ite_eq_left h] at rows
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp rows
        exact iff_of_true (mem_ids.mpr ⟨a, ha.symm⟩) h
      · simp [h] at rows
        simp [mem_ids, rows, h]
    refine ⟨eq ▸ sub, eq ▸ cost, ?_⟩
    intro p W hp
    have live : p ∈ F := eq ▸ mem_ids.mpr ⟨W, hp⟩
    simpa [live, hp, eq, and_comm] using rows p
  · intro h
    refine ⟨ids c, ⟨h.sub, h.cost⟩, fun p => ?_⟩
    cases hp : c p with
    | none => simp [ids, hp]
    | some W =>
      have live := mem_ids.mpr ⟨W, hp⟩
      simp [live, (h.view _ _ hp).1, (h.view _ _ hp).2]

def restrictView (S : Simplex n V) (W : Finset (Fin n)) : Simplex n V :=
  fun p => if p ∈ W then S p else none

def interpret (S : Simplex n V) (c : Code n) : Output n V :=
  fun p => (c p).bind fun W => (S p).map fun a => (a, restrictView S W)

def encode (Q : Output n V) : Code n := fun p => (Q p).map fun row => ids row.2

private theorem ids_restrict {S : Simplex n V} {W} (h : W ⊆ ids S) :
    ids (restrictView S W) = W := by
  ext p
  by_cases hp : p ∈ W
  · obtain ⟨a, ha⟩ := mem_ids.mp (h hp)
    simp [mem_ids, restrictView, hp, ha]
  · simp [mem_ids, restrictView, hp]

private theorem restrict_eq {S W : Simplex n V} (sub : Face W S) :
    restrictView S (ids W) = W := by
  funext p
  cases h : W p with
  | none => simp [restrictView, ids, h]
  | some a => simp [restrictView, ids, h, sub p a h]

private theorem survivors_interpret {S : Simplex n V} {c : Code n}
    (h : Legal (ids S) ℓ c) : survivors (interpret S c) = restrictView S (ids c) := by
  funext p
  cases hp : c p with
  | none => simp [survivors, interpret, restrictView, ids, hp]
  | some W =>
    obtain ⟨a, ha⟩ := mem_ids.mp (h.sub (mem_ids.mpr ⟨W, hp⟩))
    simp [survivors, interpret, restrictView, ids, hp, ha]

theorem reachable_interpret {S : Simplex n V} {c : Code n} (h : Legal (ids S) ℓ c) :
    Reachable ℓ S (interpret S c) := by
  apply reachable_of_image
  constructor
  · rw [survivors_interpret h]
    intro p a hp
    by_cases hu : p ∈ ids c <;> simp_all [restrictView]
  · simpa [survivors_interpret h, ids_restrict h.sub] using h.cost
  · intro p a W hp
    obtain ⟨M, hm, ha⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp ha
    cases e
    rw [survivors_interpret h]
    obtain ⟨lo, _⟩ := h.view _ _ hm
    constructor
    · intro u b hu
      by_cases hu' : u ∈ ids c
      · simpa [restrictView, lo hu', hu'] using hu
      · simp [restrictView, hu'] at hu
    · intro u b hu
      by_cases hu' : u ∈ M <;> simp_all [restrictView]

private theorem ids_encode (Q : Output n V) : ids (encode Q) = ids (survivors Q) := by
  ext p
  cases h : Q p <;> simp [ids, encode, survivors, h]

theorem encode_reachable {S : Simplex n V} {Q} (r : Reachable ℓ S Q) :
    Legal (ids S) ℓ (encode Q) ∧ interpret S (encode Q) = Q := by
  have h := image_of_reachable r
  constructor
  · refine ⟨ids_encode Q ▸ h.face.ids_subset, ids_encode Q ▸ h.budget, ?_⟩
    intro p M hp
    obtain ⟨⟨a,W⟩, row, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨ids_encode Q ▸ (h.views _ _ _ row).1.ids_subset, (h.views _ _ _ row).2.ids_subset⟩
  · funext p
    cases hp : Q p with
    | none => simp [interpret, encode, hp]
    | some row =>
      obtain ⟨a,W⟩ := row
      have own := h.face p a (by simp [survivors, hp])
      simp [interpret, encode, hp, own, restrict_eq (h.views _ _ _ hp).2]

theorem encode_interpret {S : Simplex n V} {c : Code n} (h : Legal (ids S) ℓ c) :
    encode (interpret S c) = c := by
  funext p
  cases hp : c p with
  | none => simp [encode, interpret, hp]
  | some W =>
    obtain ⟨a, ha⟩ := mem_ids.mp (h.sub (mem_ids.mpr ⟨W, hp⟩))
    simp [encode, interpret, hp, ha, ids_restrict (h.view _ _ hp).2]

theorem reachable_iff_code {S : Simplex n V} {Q} :
    Reachable ℓ S Q ↔ ∃ c ∈ codes (ids S) ℓ, interpret S c = Q := by
  exact ⟨fun r => ⟨_, mem_codes.mpr (encode_reachable r).1, (encode_reachable r).2⟩,
    fun ⟨_, hc, eq⟩ => eq ▸ reachable_interpret (mem_codes.mp hc)⟩

end DistributedAlgorithms.CrashComplexFillings

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import DistributedAlgorithms.FiniteRamsey
import DistributedAlgorithms.GeneralComparisonRingLowerBound

namespace DistributedAlgorithms.TimeBoundedRingLowerBound

open DistributedAlgorithms.Ring DistributedAlgorithms.ComparisonRingLowerBound

/-!
Frederickson and Lynch (1987), Theorem 19.
For bounded runs, color an identifier subset by its send and election bits over
all rank assignments and direction masks. In the real run, discarding a globally
silent direction changes no state. This lets an active direction enlarge the
causal window by one, even when the same positions occur more than once in a
window. Order-equivalent windows in a homogeneous pool give equal observations.
-/

/-- Uniform deterministic synchronous bidirectional ring protocol with arbitrary state type `S`,
arbitrary payload type `M`, and unrestricted computations on process IDs, ring size `n`, and
round `t`. Both directed inbox slots (including silence and coincident destinations) are kept
distinct. -/
structure Protocol (S M : Type*) where
  init : Nat → Nat → S
  sendRight : Nat → Nat → Nat → S → Option M
  sendLeft : Nat → Nat → Nat → S → Option M
  step : Nat → Nat → Nat → S → Option M → Option M → S
  elected : Nat → Nat → Nat → S → Bool

abbrev Mask := Nat → Bool × Bool

/-- All directed slots are enabled in the actual ring. -/
def allPorts : Mask := fun _ => (true, true)

def active (enabled : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => active enabled t + (if enabled t then 1 else 0)

variable {S M : Type*} {n : Nat} [NeZero n]

/-- The actual run uses allPorts. Selective masking serves only for the locality proof. -/
def stateAt (P : Protocol S M) (ids : Fin n → Nat) (mask : Mask) : Nat → Fin n → S
  | 0, i => P.init n (ids i)
  | t + 1, i =>
      P.step n t (ids i) (stateAt P ids mask t i)
        (if (mask t).1 then P.sendRight n t (ids (prev i)) (stateAt P ids mask t (prev i))
          else none)
        (if (mask t).2 then
          P.sendLeft n t (ids (advance i 1)) (stateAt P ids mask t (advance i 1))
          else none)

def observe (P : Protocol S M) (ids : Fin n → Nat) (mask : Mask) (t : Nat)
    (i : Fin n) : Bool × Bool × Bool :=
  let st := stateAt P ids mask t i
  ((P.sendRight n t (ids i) st).isSome,
   (P.sendLeft n t (ids i) st).isSome, P.elected n t (ids i) st)

def rightWidth (mask : Mask) := active (fun t => (mask t).1)
def leftWidth (mask : Mask) := active (fun t => (mask t).2)

/-- Two aligned cyclic windows carry the same numeric identifiers. -/
def Agree (ids ids' : Fin n → Nat) (a b : Nat) (i j : Fin n) : Prop :=
  ∀ u < a + b + 1, ids (windowPos i a u) = ids' (windowPos j a u)

private theorem Agree.center {ids ids' : Fin n → Nat} {a b : Nat} {i j : Fin n}
    (h : Agree ids ids' a b i j) : ids i = ids' j := by
  simpa only [windowPos_self] using h a (by omega)

theorem stateAt_window (P : Protocol S M) (ids ids' : Fin n → Nat) (mask : Mask)
    (t : Nat) (i j : Fin n)
    (h : Agree ids ids' (rightWidth mask t) (leftWidth mask t) i j) :
    stateAt P ids mask t i = stateAt P ids' mask t j := by
  induction t generalizing i j with
  | zero => simp only [stateAt, h.center]
  | succ t ih =>
    let a := rightWidth mask t
    let b := leftWidth mask t
    let right := if (mask t).1 then 1 else 0
    let left := if (mask t).2 then 1 else 0
    change Agree ids ids' (a + right) (b + left) i j at h
    have own : Agree ids ids' a b i j := by
      intro u hu
      simpa only [windowPos_add_a] using h (u + right) (by omega)
    simp only [stateAt, h.center, ih _ _ own]
    congr 1
    · split
      · rename_i on
        have heq : right = 1 := by simp [right, on]
        have fromPrev : Agree ids ids' a b (prev i) (prev j) := by
          intro u hu
          simpa only [heq, windowPos_prev] using h u (by omega)
        rw [fromPrev.center, ih _ _ fromPrev]
      · rfl
    · split
      · rename_i on
        have heq : left = 1 := by simp [left, on]
        have fromNext : Agree ids ids' a b (advance i 1) (advance j 1) := by
          intro u hu
          rw [windowPos_next, windowPos_next]
          simpa only [windowPos_add_a] using h (u + 1 + right) (by omega)
        rw [fromNext.center, ih _ _ fromNext]
      · rfl

theorem observe_window (P : Protocol S M) (ids ids' : Fin n → Nat) (mask : Mask)
    (t : Nat) (i j : Fin n)
    (h : Agree ids ids' (rightWidth mask t) (leftWidth mask t) i j) :
    observe P ids mask t i = observe P ids' mask t j := by
  simp only [observe, h.center, stateAt_window P ids ids' mask t i j h]

def rightCount (P : Protocol S M) (ids : Fin n → Nat) (t : Nat) : Nat :=
  sumFin fun i => if (observe P ids allPorts t i).1 then 1 else 0

def leftCount (P : Protocol S M) (ids : Fin n → Nat) (t : Nat) : Nat :=
  sumFin fun i => if (observe P ids allPorts t i).2.1 then 1 else 0

def transmissionMask (P : Protocol S M) (ids : Fin n → Nat) : Mask :=
  fun t => (decide (0 < rightCount P ids t), decide (0 < leftCount P ids t))

theorem stateAt_transmissionMask (P : Protocol S M) (ids : Fin n → Nat) (t : Nat) (i : Fin n) :
    stateAt P ids (transmissionMask P ids) t i = stateAt P ids allPorts t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [stateAt, ih, allPorts, ↓reduceIte, transmissionMask, decide_eq_true_eq]
    congr 1
    · split
      · rfl
      · rename_i silent
        have zeroCount : rightCount P ids t = 0 := by omega
        have term := (sumFin_eq_zero_iff _).mp zeroCount (prev i)
        change (if (P.sendRight n t (ids (prev i)) (stateAt P ids allPorts t (prev i))).isSome
          then 1 else 0) = 0 at term
        cases sendEq : P.sendRight n t (ids (prev i)) (stateAt P ids allPorts t (prev i)) with
        | none => rfl
        | some _ => simp [sendEq] at term
    · split
      · rfl
      · rename_i silent
        have zeroCount : leftCount P ids t = 0 := by omega
        have term := (sumFin_eq_zero_iff _).mp zeroCount (advance i 1)
        change (if (P.sendLeft n t (ids (advance i 1)) (stateAt P ids allPorts t (advance i 1))).isSome
          then 1 else 0) = 0 at term
        cases sendEq : P.sendLeft n t (ids (advance i 1)) (stateAt P ids allPorts t (advance i 1)) with
        | none => rfl
        | some _ => simp [sendEq] at term

theorem observe_transmissionMask (P : Protocol S M) (ids : Fin n → Nat) (t : Nat) (i : Fin n) :
    observe P ids (transmissionMask P ids) t i = observe P ids allPorts t i := by
  simp only [observe, stateAt_transmissionMask]




/-- An element's rank counts the elements below it. -/
private theorem rank_val (s : Finset Nat) {n : Nat} (h : s.card = n) (x : s) :
    ((s.orderIsoOfFin h).symm x).val = (s.filter (· < x.val)).card := by
  let e := s.orderIsoOfFin h
  let j := e.symm x
  let f := s.orderEmbOfFin h
  have hfj : f j = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have eq : s.filter (· < x.val) = (Finset.Iio j).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hy, hyx⟩
      let k := e.symm ⟨y, hy⟩
      have hfk : f k = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      exact ⟨k, f.strictMono.lt_iff_lt.mp (by rwa [hfk, hfj]), hfk⟩
    · rintro ⟨k, hkj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, hfj ▸ f.strictMono hkj⟩
  rw [eq, Finset.card_image_of_injective _ f.injective, Fin.card_Iio]

private theorem rank_in_padded_image {n : Nat} (d : Finset (Fin n))
    (f : Fin n → Nat) (hf : Function.Injective f) (pad : Finset Nat)
    (hpad : ∀ x ∈ d, ∀ y ∈ pad, f x < y)
    (hcard : (d.image f ∪ pad).card = n) (x : Fin n) (hx : x ∈ d) :
    (((d.image f ∪ pad).orderIsoOfFin hcard).symm
      ⟨f x, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩).val =
      (d.filter (fun j => f j < f x)).card := by
  rw [rank_val]
  have eq : (d.image f ∪ pad).filter (· < f x) = (d.image f).filter (· < f x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy | hy, hlt⟩
      · exact ⟨hy, hlt⟩
      · exact (Nat.not_lt_of_ge (Nat.le_of_lt (hpad x hx y hy)) hlt).elim
    · exact fun ⟨hy, hlt⟩ => ⟨Or.inl hy, hlt⟩
  rw [eq, Finset.filter_image, Finset.card_image_of_injective _ hf]

private theorem padded_image_card {n : Nat} (d : Finset (Fin n))
    (f : Fin n → Nat) (hf : Function.Injective f) (pad : Finset Nat)
    (hpad : ∀ x ∈ d, ∀ y ∈ pad, f x < y) (hsize : pad.card = n - d.card) :
    (d.image f ∪ pad).card = n := by
  have disjoint : Disjoint (d.image f) pad := by
    rw [Finset.disjoint_left]
    intro y hy hyPad
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.lt_irrefl _ (hpad x hx _ hyPad)
  have hle : d.card ≤ n := by
    simpa only [Finset.card_fin] using Finset.card_le_card
      (Finset.subset_univ d)
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injective _ hf, hsize]
  omega

private theorem exists_shared_ranks {n : Nat} [NeZero n] (d : Finset (Fin n))
    (f g : Fin n → Nat) (hf : Function.Injective f) (hg : Function.Injective g)
    (pad : Finset Nat) (hsize : pad.card = n - d.card)
    (hfPad : ∀ x ∈ d, ∀ y ∈ pad, f x < y) (hgPad : ∀ x ∈ d, ∀ y ∈ pad, g x < y)
    (horder : ∀ x ∈ d, ∀ y ∈ d, f x < f y ↔ g x < g y) :
    ∃ hF : (d.image f ∪ pad).card = n, ∃ hG : (d.image g ∪ pad).card = n,
      ∃ ranks : Fin n → Fin n, ∀ x ∈ d,
        (d.image f ∪ pad).orderEmbOfFin hF (ranks x) = f x ∧
          (d.image g ∪ pad).orderEmbOfFin hG (ranks x) = g x := by
  let a := d.image f ∪ pad
  let b := d.image g ∪ pad
  have ha := padded_image_card d f hf pad hfPad hsize
  have hb := padded_image_card d g hg pad hgPad hsize
  let fr (i : Fin n) (hi : i ∈ d) : Fin n :=
    (a.orderIsoOfFin ha).symm ⟨f i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
  let gr (i : Fin n) (hi : i ∈ d) : Fin n :=
    (b.orderIsoOfFin hb).symm ⟨g i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
  refine ⟨ha, hb, fun i => if hi : i ∈ d then fr i hi else 0, ?_⟩
  intro i hi
  dsimp only
  rw [dite_eq_left hi]
  have hr : fr i hi = gr i hi := by
    apply Fin.ext
    rw [rank_in_padded_image d f hf pad hfPad ha i hi,
        rank_in_padded_image d g hg pad hgPad hb i hi,
        Finset.filter_congr (fun x hx => horder x hx i hi)]
  constructor
  · exact congrArg Subtype.val ((a.orderIsoOfFin ha).apply_symm_apply _)
  · rw [hr]
    exact congrArg Subtype.val ((b.orderIsoOfFin hb).apply_symm_apply _)


private def truncateMask {T : Nat} (mask : Fin (T + 1) → Bool × Bool) : Mask :=
  fun t => if ht : t < T + 1 then mask ⟨t, ht⟩ else (false, false)

private theorem stateAt_mask_congr (P : Protocol S M) (ids : Fin n → Nat)
    (m m' : Mask) (t : Nat) (i : Fin n) (h : ∀ k < t, m k = m' k) :
    stateAt P ids m t i = stateAt P ids m' t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have same (x : Fin n) := ih x (fun k hk => h k (by omega))
    simp only [stateAt, h t (by omega), same]

private theorem observe_mask_congr (P : Protocol S M) (ids : Fin n → Nat)
    (m m' : Mask) (t : Nat) (i : Fin n) (h : ∀ k < t, m k = m' k) :
    observe P ids m t i = observe P ids m' t i := by
  simp only [observe, stateAt_mask_congr P ids m m' t i h]

private abbrev Color (n T : Nat) :=
  (Fin n → Fin n) → (Fin (T + 1) → Bool × Bool) → Fin (T + 1) → Fin n → Bool × Bool × Bool

private def decisionColor (P : Protocol S M) (n T : Nat) [NeZero n]
    (pool : Finset Nat) : Color n T :=
  fun ranks mask t i =>
    if h : pool.card = n then
      observe P (fun p => pool.orderEmbOfFin h (ranks p)) (truncateMask mask) t.val i
    else (false, false, false)

/-- Padding both window supports above their maxima preserves their shared ranks. -/
private theorem homogenized_observations (P : Protocol S M) {T : Nat}
    (pool low high : Finset Nat) (lowSub : low ⊆ pool) (highSub : high ⊆ pool)
    (highSize : high.card = n) (separated : ∀ x ∈ low, ∀ y ∈ high, x < y)
    {value : Color n T} (hom : FiniteRamsey.Homogeneous n (decisionColor P n T) pool value)
    {f g : Fin n → Nat} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfLow : ∀ x, f x ∈ low) (hgLow : ∀ x, g x ∈ low) (mask : Mask)
    (t : Nat) (ht : t ≤ T) (i : Fin n)
    (order : ∀ u < rightWidth mask t + leftWidth mask t + 1,
      ∀ v < rightWidth mask t + leftWidth mask t + 1,
      f (windowPos i (rightWidth mask t) u) < f (windowPos i (rightWidth mask t) v) ↔
        g (windowPos i (rightWidth mask t) u) < g (windowPos i (rightWidth mask t) v)) :
    observe P f mask t i = observe P g mask t i := by
  let a := rightWidth mask t
  let b := leftWidth mask t
  let d := (Finset.range (a + b + 1)).image (windowPos i a)
  obtain ⟨pad, padSub, padSize⟩ := Finset.exists_subset_card_eq
    (show n - d.card ≤ high.card by omega)
  have related : ∀ x ∈ d, ∀ y ∈ d, f x < f y ↔ g x < g y := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact order u (Finset.mem_range.mp hu) v (Finset.mem_range.mp hv)
  obtain ⟨fc, gc, ranks, hranks⟩ := exists_shared_ranks d f g hf hg pad padSize
    (fun x _ y hy => separated _ (hfLow x) y (padSub hy))
    (fun x _ y hy => separated _ (hgLow x) y (padSub hy)) related
  let fPool := d.image f ∪ pad
  let gPool := d.image g ∪ pad
  have fSub : fPool ⊆ pool := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact lowSub (hfLow x)
    · exact highSub (padSub hz)
  have gSub : gPool ⊆ pool := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact lowSub (hgLow x)
    · exact highSub (padSub hz)
  let F := fun x => fPool.orderEmbOfFin fc (ranks x)
  let G := fun x => gPool.orderEmbOfFin gc (ranks x)
  have fAgree : Agree f F a b i i := by
    intro u hu
    exact (hranks _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu))).1.symm
  have gAgree : Agree g G a b i i := by
    intro u hu
    exact (hranks _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu))).2.symm
  let short : Fin (T + 1) → Bool × Bool := fun t => mask t.val
  let cut : Fin (T + 1) := ⟨t, by omega⟩
  have sameMask : ∀ k < t, mask k = truncateMask short k := by
    intro k hk
    have hkT : k < T + 1 := by omega
    simp only [truncateMask, dite_eq_left hkT, short]
  have sameColor := (hom fSub fc).trans (hom gSub gc).symm
  have same := congrFun (congrFun (congrFun (congrFun sameColor ranks) short) cut) i
  change observe P f mask t i = observe P g mask t i
  rw [observe_window P f F mask t i i fAgree, observe_window P g G mask t i i gAgree]
  rw [observe_mask_congr P F mask (truncateMask short) t i sameMask,
      observe_mask_congr P G mask (truncateMask short) t i sameMask]
  have hfCard : fPool.card = n := fc
  have hgCard : gPool.card = n := gc
  simpa only [decisionColor, dite_eq_left hfCard, dite_eq_left hgCard] using same

private theorem split_pool {n : Nat} (pool : Finset Nat) (h : pool.card = n + n) :
    ∃ low ⊆ pool, ∃ high ⊆ pool, low.card = n ∧ high.card = n ∧
      ∀ x ∈ low, ∀ y ∈ high, x < y := by
  let emb := pool.orderEmbOfFin h
  let left (i : Fin n) : Fin (n + n) := ⟨i.val, by have := i.isLt; omega⟩
  let right (i : Fin n) : Fin (n + n) := ⟨n + i.val, by have := i.isLt; omega⟩
  have leftInjective : Function.Injective left := by
    intro x y eq
    exact Fin.ext (congrArg (fun p : Fin (n + n) => p.val) eq)
  have rightInjective : Function.Injective right := by
    intro x y eq
    apply Fin.ext
    have hval := congrArg Fin.val eq
    change n + x.val = n + y.val at hval
    omega
  refine ⟨Finset.univ.image (emb ∘ left), ?_, Finset.univ.image (emb ∘ right), ?_,
    ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.orderEmbOfFin_mem _ _ _
  · rw [Finset.card_image_of_injective _ (emb.injective.comp leftInjective), Finset.card_fin]
  · rw [Finset.card_image_of_injective _ (emb.injective.comp rightInjective), Finset.card_fin]
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    apply emb.strictMono
    change i.val < n + j.val
    have := i.isLt
    omega

private theorem shifted_observe (P : Protocol S M) (ids : Fin n → Nat) (mask : Mask)
    (t k : Nat) (i : Fin n) :
    observe P (fun p => ids (advance p k)) mask t i = observe P ids mask t (advance i k) := by
  apply observe_window
  intro u _
  rw [windowPos_shift]

private theorem actual_window_order (P : Protocol S M) {T : Nat}
    (pool low high : Finset Nat) (lowSub : low ⊆ pool) (highSub : high ⊆ pool)
    (highSize : high.card = n) (separated : ∀ x ∈ low, ∀ y ∈ high, x < y)
    {value : Color n T} (hom : FiniteRamsey.Homogeneous n (decisionColor P n T) pool value)
    (ids : Fin n → Nat) (hinj : Function.Injective ids) (idsLow : ∀ x, ids x ∈ low)
    (t : Nat) (ht : t ≤ T) (i j : Fin n) :
    let mask := transmissionMask P ids
    let a := rightWidth mask t
    let b := leftWidth mask t
    (∀ u < a + b + 1, ∀ v < a + b + 1,
      ids (windowPos i a u) < ids (windowPos i a v) ↔
        ids (windowPos j a u) < ids (windowPos j a v)) →
    observe P ids allPorts t i = observe P ids allPorts t j := by
  dsimp only
  intro order
  have existsShift : ∃ shift, advance i shift = j := by
    refine ⟨n - i.val + j.val, ?_⟩
    apply Fin.ext
    change (i.val + (n - i.val + j.val)) % n = j.val
    rw [show i.val + (n - i.val + j.val) = n + j.val by have := i.isLt; omega]
    simp [Nat.mod_eq_of_lt j.isLt]
  obtain ⟨shift, rfl⟩ := existsShift
  let mask := transmissionMask P ids
  have eq := homogenized_observations P pool low high lowSub highSub highSize separated hom
    (f := ids) (g := fun x => ids (advance x shift))
    hinj (hinj.comp (RingReplication.advance_injective shift)) idsLow (fun x => idsLow (advance x shift))
    mask t ht i (by simpa only [windowPos_shift] using order)
  rw [shifted_observe] at eq
  exact (observe_transmissionMask P ids t i).symm.trans
    (eq.trans (observe_transmissionMask P ids t (advance i shift)))

open GeneralComparisonRingLowerBound RingReplication

/-- The right and left counts refer to directed occupied slots, even on a two-node ring. -/
def totalSends (P : Protocol S M) (ids : Fin n → Nat) (T : Nat) : Nat :=
  sumNat T (fun t => rightCount P ids t + leftCount P ids t)

/-- There is one process whose election output is true at this actual run boundary. -/
def UniqueElected (P : Protocol S M) (ids : Fin n → Nat) (t : Nat) : Prop :=
  ∃ i, (observe P ids allPorts t i).2.2 = true ∧
    ∀ j, (observe P ids allPorts t j).2.2 = true → j = i

private def activity (P : Protocol S M) (ids : Fin n → Nat) (t : Nat) : Nat :=
  rightWidth (transmissionMask P ids) t + leftWidth (transmissionMask P ids) t

private theorem activity_succ (P : Protocol S M) (ids : Fin n → Nat) (t : Nat) :
    activity P ids (t + 1) = activity P ids t +
      (if 0 < rightCount P ids t then 1 else 0) +
      (if 0 < leftCount P ids t then 1 else 0) := by
  simp only [activity, rightWidth, leftWidth, active, transmissionMask, decide_eq_true_eq]
  omega

private def WindowOrderObservations (P : Protocol S M) (ids : Fin n → Nat) (T : Nat) : Prop :=
  ∀ t ≤ T, ∀ i j,
    let mask := transmissionMask P ids
    let a := rightWidth mask t
    let b := leftWidth mask t
    (∀ u < a + b + 1, ∀ v < a + b + 1,
      ids (windowPos i a u) < ids (windowPos i a v) ↔
        ids (windowPos j a u) < ids (windowPos j a v)) →
    observe P ids allPorts t i = observe P ids allPorts t j

private theorem count_ge_of_peers (P : Protocol S M) (ids : Fin n → Nat) {T : Nat}
    (hObs : WindowOrderObservations P ids T) (t : Nat) (ht : t ≤ T)
    (project : Bool × Bool × Bool → Bool) {count : Nat}
    (hPeers : HasWindowPeers ids (activity P ids t + 1) count)
    (positive : 0 < sumFin (fun i => if project (observe P ids allPorts t i) then 1 else 0)) :
    count ≤ sumFin (fun i => if project (observe P ids allPorts t i) then 1 else 0) := by
  obtain ⟨i, hi⟩ := (sumFin_pos_iff _).mp positive
  let mask := transmissionMask P ids
  obtain ⟨g, hg, horder⟩ := hPeers i (rightWidth mask t) (leftWidth mask t) (Nat.le_refl _)
  apply sumFin_ge_of_inj _ g hg
  intro j
  rw [← hObs t ht i (g j) (horder j)]
  exact hi

private theorem activity_of_election (P : Protocol S M) (ids : Fin n → Nat) {T t Q : Nat}
    (hObs : WindowOrderObservations P ids T) (ht : t ≤ T)
    (hPeers : HasWindowPeers ids (Q + 1) 2)
    (elected : UniqueElected P ids t) : Q < activity P ids t := by
  by_contra! hsmall
  obtain ⟨i, hi, uniq⟩ := elected
  let mask := transmissionMask P ids
  obtain ⟨g, hg, horder⟩ :=
    hPeers i (rightWidth mask t) (leftWidth mask t) (Nat.add_le_add_right hsmall 1)
  have peerElected (j : Fin 2) : (observe P ids allPorts t (g j)).2.2 = true := by
    rwa [← hObs t ht i (g j) (horder j)]
  have eq : (0 : Fin 2) = 1 := hg ((uniq _ (peerElected 0)).trans (uniq _ (peerElected 1)).symm)
  exact (by decide : (0 : Fin 2) ≠ 1) eq

/-- Charge each new direction using the peer count at its opening boundary. -/
private theorem potential_bound (P : Protocol S M) (ids : Fin n → Nat) {T : Nat}
    (hObs : WindowOrderObservations P ids T) (w : Nat → Nat) (anti : Antitone w)
    (peers : ∀ q, HasWindowPeers ids (q + 1) (w q)) (t : Nat) (ht : t ≤ T) :
    sumNat (activity P ids t) w ≤ totalSends P ids t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    let q := activity P ids t
    have prevBound := ih (by omega)
    change sumNat q w ≤ totalSends P ids t at prevBound
    have rbound (h : 0 < rightCount P ids t) : w q ≤ rightCount P ids t :=
      count_ge_of_peers P ids hObs t (by omega) Prod.fst (peers q) h
    have lbound (h : 0 < leftCount P ids t) : w q ≤ leftCount P ids t :=
      count_ge_of_peers P ids hObs t (by omega) (fun p => p.2.1) (peers q) h
    have step : sumNat (activity P ids (t + 1)) w ≤
        sumNat q w + (rightCount P ids t + leftCount P ids t) := by
      rw [activity_succ]
      change sumNat (q + _ + _) w ≤ _
      by_cases r : 0 < rightCount P ids t <;> by_cases l : 0 < leftCount P ids t
      · have hr := rbound r
        have hl := lbound l
        have hw := anti (show q ≤ q + 1 by omega)
        simp only [ite_eq_left r, ite_eq_left l, sumNat]
        omega
      · have hr := rbound r
        simp only [ite_eq_left r, ite_eq_right l, Nat.add_zero, sumNat]
        omega
      · have hl := lbound l
        simp only [ite_eq_right r, ite_eq_left l, Nat.add_zero, sumNat]
        omega
      · simp only [ite_eq_right r, ite_eq_right l, Nat.add_zero]
        omega
    change sumNat (activity P ids (t + 1)) w ≤
      totalSends P ids t + (rightCount P ids t + leftCount P ids t)
    omega

private theorem transport_peers (code : Fin n → Nat) (rename : Nat → Nat)
    (order : ∀ i j, rename (code i) < rename (code j) ↔ code i < code j) {len count : Nat}
    (hf : HasWindowPeers code len count) : HasWindowPeers (fun i => rename (code i)) len count := by
  intro i a b hab
  obtain ⟨g, hg, horder⟩ := hf i a b hab
  exact ⟨g, hg, fun x u hu v hv =>
    (order _ _).trans ((horder x u hu v hv).trans (order _ _).symm)⟩

private theorem explicit_bound_of_window_order (P : Protocol S M) (code : Fin n → Nat)
    (rename : Nat → Nat) {T cut : Nat} (ht : cut ≤ T)
    (hn : 9 ^ 4 ≤ n)
    (hcode : code = generalId n (Nat.log 9 n / 2))
    (order : ∀ i j, rename (code i) < rename (code j) ↔ code i < code j)
    (hObs : WindowOrderObservations P (fun i => rename (code i)) T)
    (elected : UniqueElected P (fun i => rename (code i)) cut) :
    n * (Nat.log 9 n - 5) ≤ 162 * totalSends P (fun i => rename (code i)) cut := by
  let d := Nat.log 9 n / 2
  let ids := fun i => rename (code i)
  have logMin : 4 ≤ Nat.log 9 n := by
    by_contra! h
    have step : 9 ^ (Nat.log 9 n + 1) ≤ 9 ^ 4 := nine_pow_le_nine_pow (by omega)
    have strict : n < 9 ^ (Nat.log 9 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    omega
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hn' : 9 ^ (2 * d) ≤ n :=
    (nine_pow_le_nine_pow (by dsimp [d]; omega)).trans (Nat.pow_log_le_self 9 (by omega))
  let μ := paramMin n d
  let Q := 9 ^ (d - 2) * μ
  let w := ringWeight d μ
  have peerQ : HasWindowPeers code (Q + 1) 2 := by
    rw [hcode]
    intro i a b hab
    obtain ⟨g, hg, horder⟩ := generalId_level_peers
      (n := n) (d := d) (i := 2) hd hn' (by decide) hd i a b hab
    let embed (j : Fin 2) : Fin (9 ^ (2 - 1)) := ⟨j.val, by have := j.isLt; omega⟩
    have injEmbed : Function.Injective embed :=
      fun _ _ eq => Fin.ext (congrArg (fun j : Fin (9 ^ (2 - 1)) => j.val) eq)
    exact ⟨g ∘ embed, hg.comp injEmbed, fun j => horder (embed j)⟩
  have bigActivity : Q < activity P ids cut :=
    activity_of_election P ids hObs ht (transport_peers _ _ order peerQ) elected
  have hpeers (q : Nat) : HasWindowPeers ids (q + 1) (w q) := by
    apply transport_peers _ _ order
    rw [hcode]
    exact generalId_ringWeight_peers hd hn' q
  have hpotential := potential_bound P ids hObs w (fun _ _ h => ringWeight_antitone d μ h)
    hpeers cut ht
  have hsum : sumNat Q w ≤ totalSends P ids cut :=
    (sumNat_mono_bound (Nat.le_of_lt bigActivity) w).trans hpotential
  have heval : sumNat Q w = 9 ^ (d - 1) * μ + (d - 2) * (8 * 9 ^ (d - 2) * μ) :=
    sumNat_ringWeight_nine_pow hd (paramMin_pos hd hn') (d - 2) (Nat.le_refl _)
  have hband : (d - 2) * (8 * 9 ^ (d - 2) * μ) ≤ totalSends P ids cut := by omega
  have hsize : n ≤ 2 * paramN d * μ := le_two_mul_paramN_mul_paramMin hd hn'
  have hpow : paramN d = 81 * 9 ^ (d - 2) := by
    unfold paramN
    calc
      9 ^ d = 9 ^ (2 + (d - 2)) := congrArg (9 ^ ·) (by omega)
      _ = 81 * 9 ^ (d - 2) := nine_pow_add 2 (d - 2)
  have hel : n * (d - 2) ≤ 81 * totalSends P ids cut := by
    calc
      n * (d - 2) ≤ (2 * paramN d * μ) * (d - 2) := Nat.mul_le_mul_right _ hsize
      _ ≤ (8 * paramN d * μ) * (d - 2) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
      _ = 81 * ((d - 2) * (8 * 9 ^ (d - 2) * μ)) := by rw [hpow]; ac_rfl
      _ ≤ 81 * totalSends P ids cut := Nat.mul_le_mul_left _ hband
  have hlog : Nat.log 9 n - 5 ≤ 2 * (d - 2) := by dsimp [d]; omega
  calc
    n * (Nat.log 9 n - 5) ≤ n * (2 * (d - 2)) := Nat.mul_le_mul_left _ hlog
    _ = 2 * (n * (d - 2)) := by ac_rfl
    _ ≤ 162 * totalSends P ids cut := by
      have h := Nat.mul_le_mul_left 2 hel
      simpa only [← Nat.mul_assoc] using h

/-- With a sufficiently large finite identifier pool, arbitrary deterministic ID operations
still require a large number of actual port sends on a synchronous bidirectional ring.
The threshold depends on ring size and deadline alone. The hard assignment satisfies the
bound at every uniquely elected boundary up to the stated deadline. -/
theorem time_bounded_message_lower_bound (n T : Nat) [NeZero n] (hn : 9 ^ 4 ≤ n) :
    ∃ bound, ∀ (pool : Finset Nat), bound ≤ pool.card →
      ∀ {S M : Type*} (P : Protocol S M),
        ∃ ids : Fin n → Nat, Function.Injective ids ∧ (∀ i, ids i ∈ pool) ∧
          ∀ cut ≤ T, UniqueElected P ids cut →
            n * (Nat.log 9 n - 5) ≤ 162 * totalSends P ids cut := by
  classical
  let : Fintype (Fin n → Bool × Bool × Bool) := inferInstance
  let : Fintype (Fin (T + 1) → Fin n → Bool × Bool × Bool) := inferInstance
  let : DecidableEq (Fin (T + 1) → Bool × Bool) := Classical.decEq _
  let : DecidableEq (Fin n → Fin n) := Classical.decEq _
  let : Fintype ((Fin (T + 1) → Bool × Bool) → Fin (T + 1) → Fin n →
      Bool × Bool × Bool) := inferInstance
  let : Fintype (Color n T) := inferInstance
  obtain ⟨bound, hRamsey⟩ := FiniteRamsey.exists_threshold (Color n T) n (n + n)
  refine ⟨bound, fun pool hPool S M P => ?_⟩
  obtain ⟨middle, middleSub, middleCard, value, hom⟩ :=
    hRamsey pool hPool (decisionColor P n T)
  obtain ⟨low, lowSub, high, highSub, lowSize, highSize, separated⟩ := split_pool middle middleCard
  let code := generalId n (Nat.log 9 n / 2)
  let domain := Finset.univ.image code
  have codeInj : Function.Injective code := generalId_log_injective hn
  have codeCard : domain.card = n := by
    rw [Finset.card_image_of_injective _ codeInj, Finset.card_fin]
  let rename (x : Nat) := if hx : x ∈ domain then
    low.orderEmbOfFin lowSize ((domain.orderIsoOfFin codeCard).symm ⟨x, hx⟩)
    else 0
  let ids := fun i => rename (code i)
  have domainMem (i : Fin n) : code i ∈ domain := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have order (i j : Fin n) : ids i < ids j ↔ code i < code j := by
    change rename (code i) < rename (code j) ↔ _
    simp only [rename, dite_eq_left (domainMem i), dite_eq_left (domainMem j)]
    rw [(low.orderEmbOfFin lowSize).strictMono.lt_iff_lt,
      (domain.orderIsoOfFin codeCard).symm.lt_iff_lt]
    rfl
  have idsLow (i : Fin n) : ids i ∈ low := by
    change rename (code i) ∈ low
    simp only [rename, dite_eq_left (domainMem i), Finset.orderEmbOfFin_mem]
  have idsInj : Function.Injective ids := by
    intro i j eq
    apply codeInj
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun strict => (Nat.ne_of_lt ((order j i).mpr strict)) eq.symm)
    · exact Nat.le_of_not_gt (fun strict => (Nat.ne_of_lt ((order i j).mpr strict)) eq)
  have observations : WindowOrderObservations P ids T := by
    intro t ht i j
    exact actual_window_order P middle low high lowSub highSub highSize separated hom
      ids idsInj idsLow t ht i j
  refine ⟨ids, idsInj, fun i => middleSub (lowSub (idsLow i)), fun cut ht elected => ?_⟩
  exact explicit_bound_of_window_order P code rename ht hn rfl order observations elected

/-- Election by the deadline on every distinct assignment gives an execution that uses the
lower bound by its own election cut, which may precede the common deadline. -/
theorem time_bounded_election_worst_case (n T : Nat) [NeZero n] (hn : 9 ^ 4 ≤ n) :
    ∃ bound, ∀ (pool : Finset Nat), bound ≤ pool.card →
      ∀ {S M : Type*} (P : Protocol S M),
        (∀ ids : Fin n → Nat, Function.Injective ids → (∀ i, ids i ∈ pool) →
          ∃ cut ≤ T, UniqueElected P ids cut) →
        ∃ ids : Fin n → Nat, Function.Injective ids ∧ (∀ i, ids i ∈ pool) ∧
          ∃ cut ≤ T, UniqueElected P ids cut ∧
            n * (Nat.log 9 n - 5) ≤ 162 * totalSends P ids cut := by
  obtain ⟨bound, h⟩ := time_bounded_message_lower_bound n T hn
  refine ⟨bound, fun pool hpool S M P solves => ?_⟩
  obtain ⟨ids, injective, inPool, hard⟩ := h pool hpool P
  obtain ⟨cut, ht, elected⟩ := solves ids injective inPool
  exact ⟨ids, injective, inPool, cut, ht, elected, hard cut ht elected⟩

end DistributedAlgorithms.TimeBoundedRingLowerBound

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import DistributedAlgorithms.StoppingRounds

/-! # Basic `(f + 1) * d` Time Lower Bound for Timed Consensus (§25.3.2)

Formalization of the basic `(f + 1) * d` lower bound of Attiya, Dwork, Lynch,
and Stockmeyer (*Bounds on the Time to Reach Agreement in the Presence of Timing
Uncertainty*, §4, DOI 10.1145/174652.174654) for `f`-resilient consensus among
`n ≥ f + 2` deterministic processes with local step bounds `0 < c₁ ≤ c₂` and
reliable directed FIFO channels with delivery delay upper bound `d > 0`.

## Model Summary
* **Legal step cadence**: Processes take local steps at cadence points
  `k * C.step` (`k : ℕ`) for any fixed legal step time `C.step ∈ [c₁, c₂]`
  (for example, the upper endpoint `c₂`). No divisibility assumption between
  `d` and `C.step` is made.
* **Half-open delivery batches**: All cadence points are partitioned into
  half-open blocks `[r * d, (r + 1) * d)`. Initial inputs are provided
  simultaneously at time `0` (before block `0`). All messages sent during block
  `r` (timestamps in `[r * d, (r + 1) * d)`) are buffered and delivered at the
  left boundary `(r + 1) * d` of block `r + 1` before any local steps at or
  after `(r + 1) * d`, with delay in `(0, d]` and exact per-channel FIFO order.
* **Arbitrary deterministic local step program**: A `LocalProgram` supplies an
  initial state map `init`, a left-boundary inbox handler `deliver`, and a
  local step transition `step` that emits an arbitrary finite ordered list of
  directed messages and an optional Boolean decision at each cadence point.
* **Ordered crash-prefix interruption semantics**: If process `p` crashes during
  block `r`, its actual outgoing stream in block `r` is a prefix
  `nominalSends.take (e.cut p)` of its nominal block-`r` outgoing stream, and
  `p` takes no steps and emits no messages in any later block `r' > r`.
* **Clean infinite continuation**: Every finite reachable prefix at depth `t`
  already determines a complete infinite admissible execution in which no new
  crashes occur at or after block `t`.
* **Main result**: Under consensus agreement and failure-free unanimity (plus
  survivor termination for the eventual decision witness), for `f + 2 ≤ n`,
  there exists a reachable admissible execution with at most `f` crashes and a
  permanent survivor that produces no decision strictly before `(f + 1) * d`
  (and whose eventual decision occurs at timestamp `≥ (f + 1) * d`).
-/

namespace DistributedAlgorithms.IOA.TimedConsensusLowerBound

open DistributedAlgorithms.StoppingRounds (stopped firstBits)

noncomputable section

universe u v

/-! ## Small Arithmetic and List Helpers -/

private theorem range'_append_one (s m n : ℕ) :
    List.range' s m ++ List.range' (s + m) n = List.range' s (m + n) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add]
    change s :: (List.range' (s + 1) m ++ List.range' (s + (m + 1)) n) =
      s :: List.range' (s + 1) (m + n)
    congr 1
    have hadd : s + (m + 1) = (s + 1) + m := by omega
    rw [hadd]
    exact ih (s + 1)

private theorem range'_zero_eq_range (n : ℕ) : List.range' 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, ← ih, ← range'_append_one 0 n 1]
    simp [List.range']

private theorem filter_eq_nil_of_false {α : Type*} {l : List α} {p : α → Bool}
    (h : ∀ a ∈ l, p a = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_eq_self_of_true {α : Type*} {l : List α} {p : α → Bool}
    (h : ∀ a ∈ l, p a = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, h a (by simp)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem range_filter_ge (a m : ℕ) (h : a ≤ m) :
    (List.range m).filter (fun k => decide (a ≤ k)) = List.range' a (m - a) := by
  induction m with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [List.range_succ, List.filter_append, ih ham]
      have hdec : decide (a ≤ m) = true := decide_eq_true ham
      simp only [List.filter_cons, hdec, List.filter_nil]
      have hsub : m + 1 - a = (m - a) + 1 := by omega
      rw [hsub, ← range'_append_one a (m - a) 1]
      have hadd : a + (m - a) = m := by omega
      rw [hadd]
      rfl
    · have ha : a = m + 1 := by omega
      subst ha
      have hnil : (List.range (m + 1)).filter (fun k => decide (m + 1 ≤ k)) = [] := by
        apply filter_eq_nil_of_false
        intro k hk
        rw [List.mem_range] at hk
        exact decide_eq_false (by omega)
      rw [hnil]
      simp

private theorem pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private theorem pairwise_filter {α : Type*} {R : α → α → Prop} {l : List α} (p : α → Bool)
    (h : l.Pairwise R) : (l.filter p).Pairwise R := by
  induction h with
  | nil => simp
  | @cons a l ha _ ih =>
    simp only [List.filter_cons]
    split
    · exact List.Pairwise.cons (fun b hb => ha b (List.mem_filter.mp hb).1) ih
    · exact ih

private theorem pairwise_const_map {α β : Type*} {R : β → β → Prop} {l : List α} {f : α → β}
    (h : ∀ x y, R (f x) (f y)) : (l.map f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons]
    refine List.Pairwise.cons ?_ ih
    intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact h a x

private theorem take_succ_eq_append {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    ∃ x, x ∈ l ∧ l.take (k + 1) = l.take k ++ [x] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => exact ⟨a, by simp, by simp⟩
    | succ k =>
      obtain ⟨x, hx, heq⟩ := ih k (by simpa using hk)
      exact ⟨x, List.mem_cons_of_mem a hx, by simp [heq]⟩

private theorem mem_of_head?_eq_some {α : Type*} {l : List α} {x : α}
    (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

private theorem head?_eq_none_iff_forall_not_mem {α : Type*} {l : List α} :
    l.head? = none ↔ ∀ x, x ∉ l := by
  cases l with
  | nil => simp
  | cons a as =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨a, by simp⟩

/-- Elementary list concatenation-map (independent of `flatMap`/`bind` naming). -/
def concatMap {α : Type*} {β : Type*} (f : α → List β) : List α → List β
  | [] => []
  | a :: as => f a ++ concatMap f as

private theorem mem_concatMap {α : Type*} {β : Type*} {f : α → List β} {l : List α} {b : β} :
    b ∈ concatMap f l ↔ ∃ a ∈ l, b ∈ f a := by
  induction l with
  | nil => simp [concatMap]
  | cons a as ih =>
    simp [concatMap, ih]

private theorem concatMap_congr {α : Type*} {β : Type*} {f g : α → List β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : concatMap f l = concatMap g l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [concatMap]
    rw [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_concatMap {α : Type*} {β : Type*} (p : β → Bool) (f : α → List β)
    (l : List α) :
    (concatMap f l).filter p = concatMap (fun a => (f a).filter p) l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [concatMap, List.filter_append, ih]

private theorem concatMap_eq_single_of_nodup {α : Type*} {β : Type*} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) {f : α → List β}
    (hzero : ∀ x, x ≠ a → f x = []) :
    concatMap f l = f a := by
  induction hnd with
  | nil => simp at ha
  | @cons x xs hnotin hnd' ih =>
    simp only [concatMap]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hrest : concatMap f xs = [] := by
        have hEq : concatMap f xs = concatMap (fun _ => []) xs :=
          concatMap_congr (fun y hy => hzero y (fun h => hnotin y hy h.symm))
        rw [hEq]
        clear hEq hzero hnotin hnd' ih
        induction xs with
        | nil => rfl
        | cons _ _ ih' => simpa [concatMap] using ih'
      simp [hrest]
    · have hne : x ≠ a := fun h => hnotin a hmem h
      rw [hzero x hne, List.nil_append, ih hmem]

/-! ## Timing Parameters, Legal Cadence, and Half-Open Block Schedule -/

/-- Timing bounds for the timed distributed system:
    local step bounds `0 < c₁ ≤ c₂` and message delivery upper bound `d > 0`. -/
structure TimingParams where
  c₁ : ℝ
  c₂ : ℝ
  d : ℝ
  hc₁ : 0 < c₁
  hc₁₂ : c₁ ≤ c₂
  hd : 0 < d

/-- Any fixed positive legal local step cadence `step ∈ [c₁, c₂]`. -/
structure Cadence (T : TimingParams) where
  step : ℝ
  lower : T.c₁ ≤ step
  upper : step ≤ T.c₂

theorem Cadence.pos {T : TimingParams} (C : Cadence T) : 0 < C.step :=
  lt_of_lt_of_le T.hc₁ C.lower

/-- The upper-endpoint legal cadence `step = c₂`. -/
def Cadence.upperEndpoint (T : TimingParams) : Cadence T :=
  ⟨T.c₂, T.hc₁₂, le_refl T.c₂⟩

theorem cadence_bounds {T : TimingParams} (C : Cadence T) :
    T.c₁ ≤ C.step ∧ C.step ≤ T.c₂ :=
  ⟨C.lower, C.upper⟩

/-- Consecutive global cadence steps `k` and `k + 1` are spaced by exactly `C.step ∈ [c₁, c₂]`. -/
theorem step_spacing_legal {T : TimingParams} (C : Cadence T) (k : ℕ) :
    T.c₁ ≤ ((k + 1 : ℕ) : ℝ) * C.step - (k : ℝ) * C.step ∧
    ((k + 1 : ℕ) : ℝ) * C.step - (k : ℝ) * C.step ≤ T.c₂ := by
  have hdiff : ((k + 1 : ℕ) : ℝ) * C.step - (k : ℝ) * C.step = C.step := by
    push_cast
    ring
  rw [hdiff]
  exact cadence_bounds C

/-- Membership of cadence index `k` in the half-open time block `[r * d, (r + 1) * d)`. -/
abbrev inBlock (T : TimingParams) (C : Cadence T) (r k : ℕ) : Prop :=
  (r : ℝ) * T.d ≤ (k : ℝ) * C.step ∧ (k : ℝ) * C.step < ((r + 1 : ℕ) : ℝ) * T.d

/-- First cadence index `k` whose timestamp `k * C.step` is `≥ r * d`, computed via `Nat.ceil`. -/
def blockStart (T : TimingParams) (C : Cadence T) (r : ℕ) : ℕ :=
  Nat.ceil ((r : ℝ) * T.d / C.step)

/-- Candidate cadence indices in `[0, blockStart (r + 1))` filtered by real-time membership
    in `[r * d, (r + 1) * d)`. Requires no dependent termination proof and makes no
    divisibility assumption on `d / C.step`. -/
def blockStepIndices (T : TimingParams) (C : Cadence T) (r : ℕ) : List ℕ :=
  open Classical in
  (List.range (blockStart T C (r + 1))).filter (fun k => decide (inBlock T C r k))

/-- Concatenation of all cadence step indices executed across blocks `0, 1, ..., t`. -/
def prefixSteps (T : TimingParams) (C : Cadence T) : ℕ → List ℕ
  | 0 => blockStepIndices T C 0
  | t + 1 => prefixSteps T C t ++ blockStepIndices T C (t + 1)

theorem blockStart_zero (T : TimingParams) (C : Cadence T) : blockStart T C 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.ceil_le.mpr
  simp

theorem blockStart_mono (T : TimingParams) (C : Cadence T) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    blockStart T C r₁ ≤ blockStart T C r₂ := by
  apply Nat.ceil_le.mpr
  refine le_trans ?_ (Nat.le_ceil _)
  have hcast : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr h
  have hmul : (r₁ : ℝ) * T.d ≤ (r₂ : ℝ) * T.d :=
    mul_le_mul_of_nonneg_right hcast (le_of_lt T.hd)
  exact (div_le_iff₀ C.pos).mpr
    (le_trans hmul (by
      have hmul2 : (r₂ : ℝ) * T.d / C.step * C.step = (r₂ : ℝ) * T.d := by
        have hne : C.step ≠ 0 := ne_of_gt C.pos
        field_simp
      linarith))

theorem inBlock_iff_bounds (T : TimingParams) (C : Cadence T) (r k : ℕ) :
    inBlock T C r k ↔ blockStart T C r ≤ k ∧ k < blockStart T C (r + 1) := by
  unfold inBlock blockStart
  rw [Nat.ceil_le, Nat.lt_ceil, div_le_iff₀ C.pos, lt_div_iff₀ C.pos]

theorem mem_blockStepIndices (T : TimingParams) (C : Cadence T) {r k : ℕ} :
    k ∈ blockStepIndices T C r ↔ inBlock T C r k := by
  unfold blockStepIndices
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨((inBlock_iff_bounds T C r k).mp h).2, h⟩

theorem step_time_in_block (T : TimingParams) (C : Cadence T) {r k : ℕ}
    (hk : k ∈ blockStepIndices T C r) :
    (r : ℝ) * T.d ≤ (k : ℝ) * C.step ∧ (k : ℝ) * C.step < ((r + 1 : ℕ) : ℝ) * T.d :=
  (mem_blockStepIndices T C).mp hk

theorem blockStepIndices_eq_range' (T : TimingParams) (C : Cadence T) (r : ℕ) :
    blockStepIndices T C r =
      List.range' (blockStart T C r) (blockStart T C (r + 1) - blockStart T C r) := by
  have hfilter :
      blockStepIndices T C r =
        (List.range (blockStart T C (r + 1))).filter (fun k => decide (blockStart T C r ≤ k)) := by
    unfold blockStepIndices
    apply filter_congr_mem
    intro k hk
    rw [List.mem_range] at hk
    have hiff : inBlock T C r k ↔ blockStart T C r ≤ k := by
      rw [inBlock_iff_bounds]
      exact ⟨fun h => h.1, fun h => ⟨h, hk⟩⟩
    by_cases hge : blockStart T C r ≤ k
    · rw [decide_eq_true (hiff.mpr hge), decide_eq_true hge]
    · rw [decide_eq_false (fun h => hge (hiff.mp h)), decide_eq_false hge]
  rw [hfilter]
  exact range_filter_ge (blockStart T C r) (blockStart T C (r + 1))
    (blockStart_mono T C (Nat.le_succ r))

theorem blockStepIndices_strictly_increasing (T : TimingParams) (C : Cadence T) (r : ℕ) :
    (blockStepIndices T C r).Pairwise (· < ·) := by
  unfold blockStepIndices
  exact pairwise_filter _ (pairwise_lt_range _)

/-- Simultaneous start at time `0` belongs to block `0 = [0, d)`. -/
theorem zero_mem_blockStepIndices_zero (T : TimingParams) (C : Cadence T) :
    0 ∈ blockStepIndices T C 0 := by
  rw [mem_blockStepIndices]
  unfold inBlock
  simp [T.hd]

/-- Every cadence index `k : ℕ` belongs to a unique half-open block `[r * d, (r + 1) * d)`. -/
theorem exists_unique_block_for_step (T : TimingParams) (C : Cadence T) (k : ℕ) :
    ∃! r : ℕ, k ∈ blockStepIndices T C r := by
  let r : ℕ := Nat.floor ((k : ℝ) * C.step / T.d)
  have hnonneg : 0 ≤ (k : ℝ) * C.step / T.d :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (le_of_lt C.pos)) (le_of_lt T.hd)
  have hmem : k ∈ blockStepIndices T C r := by
    rw [mem_blockStepIndices]
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ T.hd).mp (Nat.floor_le hnonneg)
    · have hlt := Nat.lt_floor_add_one ((k : ℝ) * C.step / T.d)
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact (div_lt_iff₀ T.hd).mp hlt
  refine ⟨r, hmem, ?_⟩
  intro r' hr'
  have h1 := step_time_in_block T C hmem
  have h2 := step_time_in_block T C hr'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((r' + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hlt
    have hmul : ((r' + 1 : ℕ) : ℝ) * T.d ≤ (r : ℝ) * T.d :=
      mul_le_mul_of_nonneg_right hle (le_of_lt T.hd)
    linarith [h1.1, h2.2]
  · have hle : ((r + 1 : ℕ) : ℝ) ≤ (r' : ℝ) := Nat.cast_le.mpr hgt
    have hmul : ((r + 1 : ℕ) : ℝ) * T.d ≤ (r' : ℝ) * T.d :=
      mul_le_mul_of_nonneg_right hle (le_of_lt T.hd)
    linarith [h2.1, h1.2]

theorem blockStepIndices_cross_lt (T : TimingParams) (C : Cadence T) {r₁ r₂ k₁ k₂ : ℕ}
    (hr : r₁ < r₂) (hk₁ : k₁ ∈ blockStepIndices T C r₁) (hk₂ : k₂ ∈ blockStepIndices T C r₂) :
    k₁ < k₂ := by
  have h1 := step_time_in_block T C hk₁
  have h2 := step_time_in_block T C hk₂
  have hle : ((r₁ + 1 : ℕ) : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
  have hmul : ((r₁ + 1 : ℕ) : ℝ) * T.d ≤ (r₂ : ℝ) * T.d :=
    mul_le_mul_of_nonneg_right hle (le_of_lt T.hd)
  have hlt : (k₁ : ℝ) * C.step < (k₂ : ℝ) * C.step := by linarith [h1.2, h2.1]
  by_contra hge
  push Not at hge
  have hge' : (k₂ : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr hge
  have hmul' : (k₂ : ℝ) * C.step ≤ (k₁ : ℝ) * C.step :=
    mul_le_mul_of_nonneg_right hge' (le_of_lt C.pos)
  linarith

/-- The steps executed across blocks `0, ..., t` are precisely `0, 1, ..., blockStart (t + 1) - 1`
    in exact chronological order with no gaps or duplicates. -/
theorem prefixSteps_eq_range (T : TimingParams) (C : Cadence T) (t : ℕ) :
    prefixSteps T C t = List.range (blockStart T C (t + 1)) := by
  induction t with
  | zero =>
    rw [prefixSteps, blockStepIndices_eq_range', blockStart_zero, Nat.sub_zero,
      range'_zero_eq_range]
  | succ t ih =>
    rw [prefixSteps, ih, blockStepIndices_eq_range', ← range'_zero_eq_range]
    have hmono := blockStart_mono T C (Nat.le_succ (t + 1))
    have h1 := range'_append_one 0 (blockStart T C (t + 1))
      (blockStart T C (t + 2) - blockStart T C (t + 1))
    simp only [Nat.zero_add] at h1
    rw [h1, Nat.add_sub_of_le hmono, range'_zero_eq_range]

/-- Exact equivalence between a cadence step having time `< (t + 1) * d` and belonging to
    some block `r ≤ t`. -/
theorem step_time_lt_boundary_iff (T : TimingParams) (C : Cadence T) (t k : ℕ) :
    (k : ℝ) * C.step < ((t + 1 : ℕ) : ℝ) * T.d ↔ ∃ r ≤ t, k ∈ blockStepIndices T C r := by
  constructor
  · intro hlt
    obtain ⟨r, hr, _⟩ := exists_unique_block_for_step T C k
    refine ⟨r, ?_, hr⟩
    have hlow := (step_time_in_block T C hr).1
    by_contra hgt
    push Not at hgt
    have hle : ((t + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hgt
    have hmul : ((t + 1 : ℕ) : ℝ) * T.d ≤ (r : ℝ) * T.d :=
      mul_le_mul_of_nonneg_right hle (le_of_lt T.hd)
    linarith
  · rintro ⟨r, hr, hk⟩
    have hhigh := (step_time_in_block T C hk).2
    have hle : ((r + 1 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.succ_le_succ hr)
    have hmul : ((r + 1 : ℕ) : ℝ) * T.d ≤ ((t + 1 : ℕ) : ℝ) * T.d :=
      mul_le_mul_of_nonneg_right hle (le_of_lt T.hd)
    linarith

/-! ## Arbitrary Deterministic Local Step Program and Pure Block Evaluator -/

/-- An individually directed message emitted during a local step. -/
structure OutMsg (n : ℕ) (M : Type v) where
  dst : Fin n
  payload : M
  deriving DecidableEq

/-- A timestamped outgoing message produced at cadence step `stepIdx` and real time `time`. -/
structure TimedSend (n : ℕ) (M : Type v) where
  stepIdx : ℕ
  time : ℝ
  dst : Fin n
  payload : M

/-- A delivered message recorded with sender, send timestamp, delivery timestamp, and payload. -/
structure DeliveredMsg (n : ℕ) (M : Type v) where
  src : Fin n
  sendTime : ℝ
  recvTime : ℝ
  payload : M

/-- A concrete decision event recording the Boolean decision, step index, and real timestamp. -/
structure DecisionRecord where
  value : Bool
  stepIdx : ℕ
  time : ℝ

/-- Local process state together with its latched first decision (preserving exact timestamp). -/
structure LocalState (S : Type u) where
  state : S
  latched : Option DecisionRecord

/-- Output of a single deterministic local step: next state, arbitrary finite ordered list
    of directed sends, and an optional Boolean decision. -/
structure StepOutput (n : ℕ) (M : Type v) (S : Type u) where
  state : S
  sends : List (OutMsg n M)
  decision : Option Bool

/-- Arbitrary deterministic local step program for `n` processes with state space `S` and
    message type `M`:
    * `init` initializes local state from private Boolean input at time `0`;
    * `deliver` receives the ordered incoming batch at the left boundary of a block;
    * `step` executes one local transition at each cadence point. -/
structure LocalProgram (n : ℕ) (S : Type u) (M : Type v) where
  init : Fin n → Bool → S
  deliver : Fin n → S → List (Fin n × M) → S
  step : Fin n → S → StepOutput n M S

/-- Helper constructor for a `LocalProgram` whose inbox handler folds a single-message
    `recv` transition in exact delivery order. -/
def LocalProgram.ofRecv {n : ℕ} {S : Type u} {M : Type v}
    (init : Fin n → Bool → S)
    (recv : Fin n → S → Fin n → M → S)
    (step : Fin n → S → StepOutput n M S) : LocalProgram n S M where
  init := init
  deliver i s inbox := inbox.foldl (fun st m => recv i st m.1 m.2) s
  step := step

variable {n : ℕ} {S : Type u} {M : Type v}

/-- Execute a single local step of process `i` at cadence index `k` (timestamp `k * C.step`). -/
def runOneStep (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (i : Fin n) (k : ℕ) (loc : LocalState S) :
    LocalState S × List (TimedSend n M) :=
  let out := P.step i loc.state
  let t : ℝ := (k : ℝ) * C.step
  let latched' :=
    match loc.latched, out.decision with
    | some d, _ => some d
    | none, some b => some ⟨b, k, t⟩
    | none, none => none
  let sends := out.sends.map (fun m => ⟨k, t, m.dst, m.payload⟩)
  (⟨out.state, latched'⟩, sends)

/-- Execute a finite ordered sequence of cadence step indices `ks` with no inter-process delivery. -/
def runSteps (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (i : Fin n) : List ℕ → LocalState S → LocalState S × List (TimedSend n M)
  | [], loc => (loc, [])
  | k :: ks, loc =>
    let stepRes := runOneStep P T C i k loc
    let rest := runSteps P T C i ks stepRes.1
    (rest.1, stepRes.2 ++ rest.2)

/-- Ordered list of all concrete decision events emitted during cadence steps `ks`. -/
def stepDecisions (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (i : Fin n) : List ℕ → S → List DecisionRecord
  | [], _ => []
  | k :: ks, s =>
    let out := P.step i s
    let t : ℝ := (k : ℝ) * C.step
    let here := match out.decision with
      | some b => [⟨b, k, t⟩]
      | none => []
    here ++ stepDecisions P T C i ks out.state

/-- Result of simulating one pure local half-open block `[r * d, (r + 1) * d)`:
    end-of-block state & latched decision, nominal ordered outgoing stream, and
    nominal decisions of the uninterrupted local steps. -/
structure BlockResult (n : ℕ) (S : Type u) (M : Type v) where
  loc : LocalState S
  nominalSends : List (TimedSend n M)
  decisions : List DecisionRecord

/-- Pure local block evaluator for block `0 = [0, d)` (simultaneous initialization, no incoming
    delivery). Constructed directly from the local step program `P` and checked schedule. -/
def evalInitBlock (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (i : Fin n) (input : Bool) : BlockResult n S M :=
  let s₀ := P.init i input
  let ks := blockStepIndices T C 0
  let res := runSteps P T C i ks ⟨s₀, none⟩
  ⟨res.1, res.2, stepDecisions P T C i ks s₀⟩

/-- Pure local block evaluator for block `r + 1 = [(r + 1) * d, (r + 2) * d)`:
    delivers the ordered inbox at the left boundary `(r + 1) * d` and executes every cadence
    step in the half-open block. -/
def evalNextBlock (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (r : ℕ) (i : Fin n) (prev : LocalState S) (inbox : List (Fin n × M)) :
    BlockResult n S M :=
  let s₁ := P.deliver i prev.state inbox
  let ks := blockStepIndices T C (r + 1)
  let res := runSteps P T C i ks ⟨s₁, prev.latched⟩
  ⟨res.1, res.2, stepDecisions P T C i ks s₁⟩

theorem runSteps_latched_eq_or (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (i : Fin n) (ks : List ℕ) (loc : LocalState S) :
    (runSteps P T C i ks loc).1.latched =
      loc.latched.or (stepDecisions P T C i ks loc.state).head? := by
  induction ks generalizing loc with
  | nil => simp [runSteps, stepDecisions]
  | cons k ks ih =>
    simp only [runSteps]
    rw [ih]
    simp only [runOneStep, stepDecisions]
    cases hloc : loc.latched with
    | some d => simp
    | none =>
      cases hdec : (P.step i loc.state).decision with
      | none => simp
      | some b => simp

theorem mem_stepDecisions_info (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (i : Fin n) (ks : List ℕ) (s : S) {d : DecisionRecord}
    (hd : d ∈ stepDecisions P T C i ks s) :
    d.stepIdx ∈ ks ∧ d.time = (d.stepIdx : ℝ) * C.step := by
  induction ks generalizing s with
  | nil => simp [stepDecisions] at hd
  | cons k ks ih =>
    simp only [stepDecisions, List.mem_append] at hd
    rcases hd with hhere | hrest
    · cases hdec : (P.step i s).decision with
      | none => simp [hdec] at hhere
      | some b =>
        simp only [hdec, List.mem_singleton] at hhere
        subst hhere
        exact ⟨by simp, rfl⟩
    · obtain ⟨hk, ht⟩ := ih _ hrest
      exact ⟨List.mem_cons_of_mem k hk, ht⟩

theorem mem_runSteps_sends_info (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (i : Fin n) (ks : List ℕ) (loc : LocalState S) {m : TimedSend n M}
    (hm : m ∈ (runSteps P T C i ks loc).2) :
    m.stepIdx ∈ ks ∧ m.time = (m.stepIdx : ℝ) * C.step := by
  induction ks generalizing loc with
  | nil => simp [runSteps] at hm
  | cons k ks ih =>
    simp only [runSteps, List.mem_append] at hm
    rcases hm with hhere | hrest
    · simp only [runOneStep, List.mem_map] at hhere
      obtain ⟨outm, _, rfl⟩ := hhere
      exact ⟨by simp, rfl⟩
    · obtain ⟨hk, ht⟩ := ih _ hrest
      exact ⟨List.mem_cons_of_mem k hk, ht⟩

theorem runSteps_sends_pairwise_stepIdx (P : LocalProgram n S M) (T : TimingParams)
    (C : Cadence T) (i : Fin n) (ks : List ℕ) (loc : LocalState S)
    (hks : ks.Pairwise (· < ·)) :
    (runSteps P T C i ks loc).2.Pairwise (fun m₁ m₂ => m₁.stepIdx ≤ m₂.stepIdx) := by
  induction ks generalizing loc with
  | nil => simp [runSteps]
  | cons k ks ih =>
    obtain ⟨hk, hks'⟩ := List.pairwise_cons.mp hks
    simp only [runSteps]
    rw [List.pairwise_append]
    refine ⟨?_, ih _ hks', ?_⟩
    · simp only [runOneStep]
      exact pairwise_const_map (fun _ _ => le_refl k)
    · intro m₁ hm₁ m₂ hm₂
      simp only [runOneStep, List.mem_map] at hm₁
      obtain ⟨_, _, rfl⟩ := hm₁
      have hinfo := mem_runSteps_sends_info P T C i ks _ hm₂
      exact le_of_lt (hk m₂.stepIdx hinfo.1)

theorem runSteps_sends_pairwise_time (P : LocalProgram n S M) (T : TimingParams)
    (C : Cadence T) (i : Fin n) (ks : List ℕ) (loc : LocalState S)
    (hks : ks.Pairwise (· < ·)) :
    (runSteps P T C i ks loc).2.Pairwise (fun m₁ m₂ => m₁.time ≤ m₂.time) := by
  have hidx := runSteps_sends_pairwise_stepIdx P T C i ks loc hks
  have htime : ∀ m ∈ (runSteps P T C i ks loc).2, m.time = (m.stepIdx : ℝ) * C.step :=
    fun m hm => (mem_runSteps_sends_info P T C i ks loc hm).2
  clear hks
  generalize (runSteps P T C i ks loc).2 = ms at hidx htime
  induction hidx with
  | nil => simp
  | @cons m₁ ms hall _ ih =>
    refine List.Pairwise.cons ?_ (ih (fun m hm => htime m (List.mem_cons_of_mem m₁ hm)))
    intro m₂ hm₂
    rw [htime m₁ (by simp), htime m₂ (List.mem_cons_of_mem m₁ hm₂)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hall m₂ hm₂)) (le_of_lt C.pos)

/-! ## Timed-Batch Execution, Crash-Prefix Interruption, and Validity Facts -/

/-- Reuse the Chapter 6 stopping schedule type (`Fin n → Option ℕ`). -/
abbrev StopSchedule (n : ℕ) := DistributedAlgorithms.StoppingConsensus.Schedule n

/-- A complete timed-batch execution specification:
    * `input` gives simultaneous initial Boolean inputs at time `0`;
    * `stop i = none` means `i` is a permanent survivor;
    * `stop i = some c` means `i` crashes during block `c`, emitting only the prefix of
      length `cut i` of its nominal block-`c` outgoing stream and taking no steps in blocks `> c`. -/
structure Execution (n : ℕ) where
  input : Fin n → Bool
  stop : StopSchedule n
  cut : Fin n → ℕ

/-- Failure-free execution with simultaneous initial input `input`. -/
def Execution.initial (input : Fin n → Bool) : Execution n :=
  ⟨input, fun _ => none, fun _ => 0⟩

/-- Extend execution `e` by crashing a previously unstopped process `p` during block `t`
    after emitting the first `k` messages of its nominal block-`t` outgoing stream. -/
def Execution.crash (e : Execution n) (t : ℕ) (p : Fin n) (_fresh : e.stop p = none)
    (k : ℕ) : Execution n where
  input := e.input
  stop i := if i = p then some t else e.stop i
  cut i := if i = p then k else e.cut i

/-- Process `i` is active during block `r` iff it has not crashed in an earlier block `< r`. -/
def activeInBlock (s : StopSchedule n) (r : ℕ) (i : Fin n) : Bool :=
  match s i with
  | none => true
  | some c => decide (r ≤ c)

/-- Ordered send-interruption semantics for block `r`:
    * unstopped or not-yet-stopped senders emit their entire nominal stream;
    * a sender crashing in block `r` emits the exact prefix `nominal.take (e.cut u)`;
    * a sender crashed in an earlier block `< r` emits `[]`. -/
def emittedFromNominal (e : Execution n) (r : ℕ) (u : Fin n)
    (nominal : List (TimedSend n M)) : List (TimedSend n M) :=
  match e.stop u with
  | none => nominal
  | some c =>
    if r < c then nominal
    else if r = c then nominal.take (e.cut u)
    else []

/-- Messages delivered from sender `u` to recipient `q` at the left boundary `(r + 1) * d`
    of block `r + 1`, preserving exact send order. -/
def channelDeliveries (T : TimingParams) (r : ℕ) (u q : Fin n)
    (emitted : List (TimedSend n M)) : List (DeliveredMsg n M) :=
  (emitted.filter (fun m => decide (m.dst = q))).map
    (fun m => ⟨u, m.time, ((r + 1 : ℕ) : ℝ) * T.d, m.payload⟩)

/-- Full ordered delivered batch for recipient `q` at time `(r + 1) * d` across all senders. -/
def deliveredBatch (T : TimingParams) (r : ℕ)
    (emittedBy : Fin n → List (TimedSend n M)) (q : Fin n) : List (DeliveredMsg n M) :=
  concatMap (fun u => channelDeliveries T r u q (emittedBy u)) (List.finRange n)

/-- Strip global timestamps to form the local inbox `(sender, payload)` passed to `P.deliver`. -/
def toInbox (batch : List (DeliveredMsg n M)) : List (Fin n × M) :=
  batch.map (fun m => (m.src, m.payload))

/-- Complete infinite block-by-block timed execution of local step program `P`. -/
def simBlock (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) : ℕ → Fin n → BlockResult n S M
  | 0 => fun q => evalInitBlock P T C q (e.input q)
  | r + 1 => fun q =>
    let prev := simBlock P T C e r
    if activeInBlock e.stop (r + 1) q then
      let emittedBy := fun u => emittedFromNominal e r u (prev u).nominalSends
      let inbox := toInbox (deliveredBatch T r emittedBy q)
      evalNextBlock P T C r q (prev q).loc inbox
    else
      ⟨(prev q).loc, [], []⟩

/-- Actual outgoing stream emitted by process `u` during block `r`. -/
def emittedSends (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (u : Fin n) : List (TimedSend n M) :=
  emittedFromNominal e r u (simBlock P T C e r u).nominalSends

/-- Full delivered batch arriving at process `q` at boundary time `(r + 1) * d`. -/
def batchDeliveries (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (q : Fin n) : List (DeliveredMsg n M) :=
  deliveredBatch T r (emittedSends P T C e r) q

/-- Cumulative messages delivered to `q` across the first `t` delivery batches
    (boundary times `d, 2d, ..., t * d`). -/
def cumulativeDeliveries (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) : ℕ → Fin n → List (DeliveredMsg n M)
  | 0, _ => []
  | t + 1, q => cumulativeDeliveries P T C e t q ++ batchDeliveries P T C e t q

/-- Cumulative messages emitted by `u` to `q` across blocks `0, ..., t - 1` (send times `< t * d`). -/
def cumulativeEmittedTo (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) : ℕ → Fin n → Fin n → List (TimedSend n M)
  | 0, _, _ => []
  | t + 1, u, q =>
    cumulativeEmittedTo P T C e t u q ++
      (emittedSends P T C e t u).filter (fun m => decide (m.dst = q))

/-- Place a crash at the timestamp of the first omitted send, or at the right boundary
    before the next block's actions if the entire nominal stream was sent. -/
def crashTime (T : TimingParams) (r : ℕ) (cut : ℕ) (nominal : List (TimedSend n M)) : ℝ :=
  match (nominal.drop cut).head? with
  | some next => next.time
  | none => ((r + 1 : ℕ) : ℝ) * T.d

/-- A decision on the interrupted local step is unobserved, even if part of the
    step's directed send list was emitted before the crash. -/
def DecisionEventIn (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (i : Fin n) (d : DecisionRecord) : Prop :=
  let result := simBlock P T C e r i
  d ∈ result.decisions ∧
    (e.stop i = some r → d.time < crashTime T r (e.cut i) result.nominalSends)

/-- Process `i` emits concrete decision event `d` at some block in the infinite run of `e`. -/
def DecisionEvent (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (i : Fin n) (d : DecisionRecord) : Prop :=
  ∃ r : ℕ, DecisionEventIn P T C e r i d

/-! ### Named Schedule, Prefix-Interruption, Delay-Bound, and Directed FIFO Validity Facts -/

/-- Every nominal send produced in block `r` is timestamped by a cadence point in `[r*d, (r+1)*d)`. -/
theorem nominalSend_time_in_block (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (u : Fin n) {m : TimedSend n M}
    (hm : m ∈ (simBlock P T C e r u).nominalSends) :
    m.stepIdx ∈ blockStepIndices T C r ∧
    m.time = (m.stepIdx : ℝ) * C.step ∧
    (r : ℝ) * T.d ≤ m.time ∧ m.time < ((r + 1 : ℕ) : ℝ) * T.d := by
  cases r with
  | zero =>
    have hinfo := mem_runSteps_sends_info P T C u (blockStepIndices T C 0) _ hm
    have hblk := step_time_in_block T C hinfo.1
    exact ⟨hinfo.1, hinfo.2, hinfo.2 ▸ hblk.1, hinfo.2 ▸ hblk.2⟩
  | succ r =>
    simp only [simBlock] at hm
    split at hm
    · have hinfo := mem_runSteps_sends_info P T C u (blockStepIndices T C (r + 1)) _ hm
      have hblk := step_time_in_block T C hinfo.1
      exact ⟨hinfo.1, hinfo.2, hinfo.2 ▸ hblk.1, hinfo.2 ▸ hblk.2⟩
    · simp at hm

/-- Within every block `r`, a sender's nominal outgoing stream has non-decreasing timestamps. -/
theorem nominalSends_time_monotone (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (u : Fin n) :
    (simBlock P T C e r u).nominalSends.Pairwise (fun m₁ m₂ => m₁.time ≤ m₂.time) := by
  cases r with
  | zero =>
    exact runSteps_sends_pairwise_time P T C u (blockStepIndices T C 0) _
      (blockStepIndices_strictly_increasing T C 0)
  | succ r =>
    simp only [simBlock]
    split
    · exact runSteps_sends_pairwise_time P T C u (blockStepIndices T C (r + 1)) _
        (blockStepIndices_strictly_increasing T C (r + 1))
    · simp

/-- The crash cut lies within the block, allowing its right boundary before the
    next block begins. -/
theorem crashTime_in_block (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (i : Fin n) (cut : ℕ) :
    let nominal := (simBlock P T C e r i).nominalSends
    (r : ℝ) * T.d ≤ crashTime T r cut nominal ∧
      crashTime T r cut nominal ≤ ((r + 1 : ℕ) : ℝ) * T.d := by
  dsimp only [crashTime]
  split
  · rename_i next hnext
    have hmem := mem_of_head?_eq_some hnext
    have h := nominalSend_time_in_block P T C e r i
      (List.mem_of_mem_drop hmem)
    exact ⟨h.2.2.1, h.2.2.2.le⟩
  · push_cast
    constructor
    · linarith [T.hd]
    · rfl

/-- Every transmitted occurrence in a crash prefix is at or before the crash time.
    Occurrences at the crash timestamp are ordered before the crash. -/
theorem sent_prefix_le_crashTime (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (i : Fin n) (cut : ℕ) {m : TimedSend n M}
    (hm : m ∈ (simBlock P T C e r i).nominalSends.take cut) :
    m.time ≤ crashTime T r cut (simBlock P T C e r i).nominalSends := by
  unfold crashTime
  split
  · rename_i next hnext
    have hpair := nominalSends_time_monotone P T C e r i
    nth_rw 1 [← List.take_append_drop cut (simBlock P T C e r i).nominalSends] at hpair
    exact (List.pairwise_append.mp hpair).2.2 _ hm _ (mem_of_head?_eq_some hnext)
  · exact (nominalSend_time_in_block P T C e r i (List.mem_of_mem_take hm)).2.2.2.le

/-- Ordered send interruption: the actual emitted stream of every sender in every block is
    always a prefix of its nominal outgoing stream. -/
theorem emittedSends_isPrefix (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (u : Fin n) :
    ∃ rest, emittedSends P T C e r u ++ rest = (simBlock P T C e r u).nominalSends := by
  unfold emittedSends emittedFromNominal
  cases h : e.stop u with
  | none => exact ⟨[], by simp⟩
  | some c =>
    by_cases hlt : r < c
    · simp [hlt]
    · by_cases heq : r = c
      · subst r
        simp only [lt_self_iff_false, ite_false, ite_true]
        exact ⟨(simBlock P T C e c u).nominalSends.drop (e.cut u),
          List.take_append_drop (e.cut u) _⟩
      · simp [hlt, heq]

/-- Every actually emitted send in block `r` belongs to the nominal stream of block `r`. -/
theorem mem_nominal_of_mem_emitted (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (u : Fin n) {m : TimedSend n M}
    (hm : m ∈ emittedSends P T C e r u) :
    m ∈ (simBlock P T C e r u).nominalSends := by
  obtain ⟨rest, hpref⟩ := emittedSends_isPrefix P T C e r u
  rw [← hpref]
  exact List.mem_append_left rest hm

/-- A process that crashed in block `c` emits no messages in any later block `r > c`. -/
theorem emittedSends_after_crash (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) {r c : ℕ} {u : Fin n} (hstop : e.stop u = some c) (hgt : c < r) :
    emittedSends P T C e r u = [] := by
  have h1 : ¬ r < c := by omega
  have h2 : r ≠ c := by omega
  simp [emittedSends, emittedFromNominal, hstop, h1, h2]

/-- Causality and upper bound `d` on message delivery delay: every message delivered at the
    left boundary `(r + 1) * d` of block `r + 1` was sent in `[r * d, (r + 1) * d)`, so its
    delivery delay lies in `(0, d]`. -/
theorem delivered_delay_bounds (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (q : Fin n) {dm : DeliveredMsg n M}
    (hdm : dm ∈ batchDeliveries P T C e r q) :
    dm.recvTime = ((r + 1 : ℕ) : ℝ) * T.d ∧
    (r : ℝ) * T.d ≤ dm.sendTime ∧
    dm.sendTime < dm.recvTime ∧
    0 < dm.recvTime - dm.sendTime ∧
    dm.recvTime - dm.sendTime ≤ T.d := by
  unfold batchDeliveries deliveredBatch at hdm
  obtain ⟨u, _, hchan⟩ := mem_concatMap.mp hdm
  unfold channelDeliveries at hchan
  obtain ⟨m, hmfilt, rfl⟩ := List.mem_map.mp hchan
  have hmem := mem_nominal_of_mem_emitted P T C e r u (List.mem_filter.mp hmfilt).1
  have htime := nominalSend_time_in_block P T C e r u hmem
  have hstep : ((r + 1 : ℕ) : ℝ) * T.d - (r : ℝ) * T.d = T.d := by
    push_cast
    ring
  refine ⟨rfl, htime.2.2.1, htime.2.2.2, ?_, ?_⟩
  · linarith [htime.2.2.2]
  · linarith [htime.2.2.1, hstep]

/-- Delivery at the strict endpoint `(f + 1) * d` of block `f`'s messages is always admissible. -/
theorem strict_endpoint_delivery_admissible (P : LocalProgram n S M) (T : TimingParams)
    (C : Cadence T) (e : Execution n) (f : ℕ) (q : Fin n) {dm : DeliveredMsg n M}
    (hdm : dm ∈ batchDeliveries P T C e f q) :
    dm.recvTime = ((f + 1 : ℕ) : ℝ) * T.d ∧
    0 < dm.recvTime - dm.sendTime ∧
    dm.recvTime - dm.sendTime ≤ T.d := by
  have h := delivered_delay_bounds P T C e f q hdm
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Exact directed FIFO reliability within a delivery batch: filtering `q`'s delivered batch at
    `(r + 1) * d` to sender `u` reproduces `u`'s emitted sends directed to `q` in exact order. -/
theorem directed_fifo_in_batch (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (u q : Fin n) :
    ((batchDeliveries P T C e r q).filter (fun dm => decide (dm.src = u))).map
        (fun dm => (dm.sendTime, dm.payload)) =
      ((emittedSends P T C e r u).filter (fun m => decide (m.dst = q))).map
        (fun m => (m.time, m.payload)) := by
  unfold batchDeliveries deliveredBatch
  rw [filter_concatMap]
  have hsingle :
      concatMap (fun v => (channelDeliveries T r v q (emittedSends P T C e r v)).filter
          (fun dm => decide (dm.src = u))) (List.finRange n) =
        (channelDeliveries T r u q (emittedSends P T C e r u)).filter
          (fun dm => decide (dm.src = u)) := by
    apply concatMap_eq_single_of_nodup (List.nodup_finRange n) (List.mem_finRange u)
    intro v hne
    apply filter_eq_nil_of_false
    intro dm hdm
    unfold channelDeliveries at hdm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hdm
    exact decide_eq_false hne
  rw [hsingle]
  have hself :
      (channelDeliveries T r u q (emittedSends P T C e r u)).filter
          (fun dm => decide (dm.src = u)) =
        channelDeliveries T r u q (emittedSends P T C e r u) := by
    apply filter_eq_self_of_true
    intro dm hdm
    unfold channelDeliveries at hdm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hdm
    exact decide_eq_true rfl
  rw [hself]
  unfold channelDeliveries
  rw [List.map_map]
  rfl

/-- Exact directed FIFO preservation across batch boundaries: through any delivery boundary `t * d`,
    the sequence of messages delivered to `q` from sender `u` matches the exact concatenation of
    messages emitted by `u` to `q` across blocks `0, ..., t - 1`. -/
theorem directed_fifo_through_block (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (t : ℕ) (u q : Fin n) :
    ((cumulativeDeliveries P T C e t q).filter (fun dm => decide (dm.src = u))).map
        (fun dm => (dm.sendTime, dm.payload)) =
      (cumulativeEmittedTo P T C e t u q).map (fun m => (m.time, m.payload)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cumulativeDeliveries, cumulativeEmittedTo, List.filter_append, List.map_append]
    rw [ih, directed_fifo_in_batch]

/-- Delivery timestamps across consecutive batches are strictly increasing. -/
theorem batch_delivery_time_strictly_increasing (P : LocalProgram n S M) (T : TimingParams)
    (C : Cadence T) (e : Execution n) {r₁ r₂ : ℕ} (hr : r₁ < r₂) (q : Fin n)
    {dm₁ dm₂ : DeliveredMsg n M}
    (h₁ : dm₁ ∈ batchDeliveries P T C e r₁ q) (h₂ : dm₂ ∈ batchDeliveries P T C e r₂ q) :
    dm₁.recvTime < dm₂.recvTime := by
  have ht₁ := (delivered_delay_bounds P T C e r₁ q h₁).1
  have ht₂ := (delivered_delay_bounds P T C e r₂ q h₂).1
  rw [ht₁, ht₂]
  have hlt : ((r₁ + 1 : ℕ) : ℝ) < ((r₂ + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.succ_lt_succ hr)
  exact mul_lt_mul_of_pos_right hlt T.hd

/-! ### Exact Equivalence of Latched Decision Through Block `t` and Strict Time `< (t + 1) * d` -/

theorem decisionEvent_time_in_block (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) {r : ℕ} {i : Fin n} {d : DecisionRecord}
    (hd : DecisionEventIn P T C e r i d) :
    d.stepIdx ∈ blockStepIndices T C r ∧
    d.time = (d.stepIdx : ℝ) * C.step ∧
    (r : ℝ) * T.d ≤ d.time ∧ d.time < ((r + 1 : ℕ) : ℝ) * T.d := by
  have hd := hd.1
  cases r with
  | zero =>
    have hinfo := mem_stepDecisions_info P T C i (blockStepIndices T C 0) _ hd
    have hblk := step_time_in_block T C hinfo.1
    exact ⟨hinfo.1, hinfo.2, hinfo.2 ▸ hblk.1, hinfo.2 ▸ hblk.2⟩
  | succ r =>
    simp only [simBlock] at hd
    split at hd
    · have hinfo := mem_stepDecisions_info P T C i (blockStepIndices T C (r + 1)) _ hd
      have hblk := step_time_in_block T C hinfo.1
      exact ⟨hinfo.1, hinfo.2, hinfo.2 ▸ hblk.1, hinfo.2 ▸ hblk.2⟩
    · simp at hd

theorem simBlock_latched_zero (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (i : Fin n) :
    (simBlock P T C e 0 i).loc.latched = (simBlock P T C e 0 i).decisions.head? := by
  simp only [simBlock, evalInitBlock]
  rw [runSteps_latched_eq_or]
  rfl

theorem simBlock_latched_succ (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (r : ℕ) (i : Fin n) (hi : e.stop i = none) :
    (simBlock P T C e (r + 1) i).loc.latched =
      (simBlock P T C e r i).loc.latched.or (simBlock P T C e (r + 1) i).decisions.head? := by
  simp only [simBlock, activeInBlock, hi, ite_true, evalNextBlock]
  exact runSteps_latched_eq_or P T C i (blockStepIndices T C (r + 1)) _

/-- A latched decision through block `t` of a survivor is witnessed by a concrete decision event
    at some block `r ≤ t` with timestamp strictly before `(t + 1) * d`. -/
theorem latched_witness (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (t : ℕ) (i : Fin n) (hi : e.stop i = none) {d : DecisionRecord}
    (h : (simBlock P T C e t i).loc.latched = some d) :
    ∃ r ≤ t, DecisionEventIn P T C e r i d ∧ d.time < ((t + 1 : ℕ) : ℝ) * T.d := by
  induction t with
  | zero =>
    rw [simBlock_latched_zero] at h
    have hmem : DecisionEventIn P T C e 0 i d :=
      ⟨mem_of_head?_eq_some h, by simp [hi]⟩
    have ht := (decisionEvent_time_in_block P T C e hmem).2.2.2
    exact ⟨0, le_refl 0, hmem, ht⟩
  | succ t ih =>
    rw [simBlock_latched_succ P T C e t i hi] at h
    cases hold : (simBlock P T C e t i).loc.latched with
    | none =>
      simp only [hold, Option.none_or] at h
      have hmem : DecisionEventIn P T C e (t + 1) i d :=
        ⟨mem_of_head?_eq_some h, by simp [hi]⟩
      have ht := (decisionEvent_time_in_block P T C e hmem).2.2.2
      exact ⟨t + 1, le_refl _, hmem, ht⟩
    | some d' =>
      simp only [hold, Option.some_or, Option.some.injEq] at h
      subst h
      obtain ⟨r, hr, hmem, ht⟩ := ih hold
      have hle : ((t + 1 : ℕ) : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      have hmul : ((t + 1 : ℕ) : ℝ) * T.d ≤ ((t + 2 : ℕ) : ℝ) * T.d :=
        mul_le_mul_of_nonneg_right hle (le_of_lt T.hd)
      exact ⟨r, by omega, hmem, lt_of_lt_of_le ht hmul⟩

theorem latched_none_iff_no_decision_through_block (P : LocalProgram n S M) (T : TimingParams)
    (C : Cadence T) (e : Execution n) (t : ℕ) (i : Fin n) (hi : e.stop i = none) :
    (simBlock P T C e t i).loc.latched = none ↔
      ∀ r ≤ t, ∀ d, ¬ DecisionEventIn P T C e r i d := by
  have observed (r : ℕ) (d : DecisionRecord) :
      DecisionEventIn P T C e r i d ↔ d ∈ (simBlock P T C e r i).decisions := by
    simp [DecisionEventIn, hi]
  simp only [observed]
  induction t with
  | zero =>
    rw [simBlock_latched_zero, head?_eq_none_iff_forall_not_mem]
    constructor
    · intro h r hr d hd
      have hr0 : r = 0 := by omega
      subst hr0
      exact h d hd
    · intro h d hd
      exact h 0 (le_refl 0) d hd
  | succ t ih =>
    rw [simBlock_latched_succ P T C e t i hi, Option.or_eq_none_iff]
    simp only [ih, head?_eq_none_iff_forall_not_mem]
    constructor
    · rintro ⟨hearlier, hlast⟩ r hr d hd
      rcases Nat.lt_or_eq_of_le hr with hlt | rfl
      · exact hearlier r (by omega) d hd
      · exact hlast d hd
    · intro h
      exact ⟨fun r hr => h r (by omega), h (t + 1) (le_refl _)⟩

/-- Exact equivalence between having no latched decision through block `t` and producing
    no decision event strictly before real time `(t + 1) * d` in the entire infinite run. -/
theorem latched_none_iff_no_decision_before_time (P : LocalProgram n S M) (T : TimingParams)
    (C : Cadence T) (e : Execution n) (t : ℕ) (i : Fin n) (hi : e.stop i = none) :
    (simBlock P T C e t i).loc.latched = none ↔
      ∀ d, DecisionEvent P T C e i d → ((t + 1 : ℕ) : ℝ) * T.d ≤ d.time := by
  rw [latched_none_iff_no_decision_through_block P T C e t i hi]
  constructor
  · intro hno d ⟨r, hr⟩
    have hgt : ¬ r ≤ t := fun hle => hno r hle d hr
    have hge : t + 1 ≤ r := by omega
    have hlow := (decisionEvent_time_in_block P T C e hr).2.2.1
    have hmul : ((t + 1 : ℕ) : ℝ) * T.d ≤ (r : ℝ) * T.d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) (le_of_lt T.hd)
    linarith
  · intro hge r hr d hd
    have h1 := hge d ⟨r, hd⟩
    have h2 := (decisionEvent_time_in_block P T C e hd).2.2.2
    have hle : ((r + 1 : ℕ) : ℝ) * T.d ≤ ((t + 1 : ℕ) : ℝ) * T.d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hr)) (le_of_lt T.hd)
    linarith

/-! ## Reachable Prefixes, Crash Budgets, and Clean Infinite Continuation -/

/-- Reachable finite schedules at depth `t`: constructed by `t` extensions (either clean or
    with one fresh crash-prefix cut per extension), with no crashes scheduled at or after `t`. -/
inductive Reachable : ℕ → Execution n → Prop where
  | initial (x : Fin n → Bool) : Reachable 0 (.initial x)
  | clean {t e} : Reachable t e → Reachable (t + 1) e
  | crash {t e} (h : Reachable t e) (p : Fin n) (fresh : e.stop p = none) (k : ℕ) :
      Reachable (t + 1) (e.crash t p fresh k)

/-- Every stop in a depth-`t` reachable execution occurred strictly before block `t`. -/
theorem Reachable.past {t : ℕ} {e : Execution n} (h : Reachable t e) :
    ∀ i c, e.stop i = some c → c < t := by
  induction h with
  | initial => simp [Execution.initial]
  | clean _ ih => exact fun i c hc => Nat.lt_succ_of_lt (ih i c hc)
  | @crash t e _ p fresh k ih =>
    intro i c hc
    by_cases hip : i = p
    · have eq : t = c := by simpa [Execution.crash, hip] using hc
      omega
    · exact Nat.lt_succ_of_lt (ih i c (by simpa [Execution.crash, hip] using hc))

private theorem mem_stopped {s : StopSchedule n} {i : Fin n} :
    i ∈ stopped s ↔ (s i).isSome := by simp [stopped]

/-- Crash budget: a depth-`t` reachable execution has at most `t` crashed processes. -/
theorem Reachable.budget {t : ℕ} {e : Execution n} (h : Reachable t e) :
    (stopped e.stop).length ≤ t := by
  induction h with
  | initial => simp [Execution.initial, stopped]
  | clean _ ih => exact Nat.le_succ_of_le ih
  | @crash t e _ p fresh k ih =>
    let s := (e.crash t p fresh k).stop
    have sub : stopped s ⊆ p :: stopped e.stop := by
      intro i hi
      by_cases eq : i = p
      · simp [eq]
      · exact List.mem_cons_of_mem p (mem_stopped.mpr (by
          simpa [s, Execution.crash, eq] using mem_stopped.mp hi))
    have distinct : (stopped s).Nodup := (List.nodup_finRange n).filter _
    have le := distinct.length_le_of_subset sub
    change (stopped s).length ≤ t + 1
    exact Nat.le_trans le (Nat.succ_le_succ ih)

/-- A depth-`t` prefix bundling an execution with its reachability certificate. -/
structure Prefix (n t : ℕ) where
  exec : Execution n
  reachable : Reachable t exec

variable {t : ℕ}

def Prefix.clean (A : Prefix n t) : Prefix n (t + 1) := ⟨A.exec, A.reachable.clean⟩

def Prefix.crash (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) (k : ℕ) :
    Prefix n (t + 1) := ⟨A.exec.crash t p h k, A.reachable.crash p h k⟩

/-- Failure-free prefix at depth `t` on initial input `x`. -/
def quiet (x : Fin n → Bool) : (t : ℕ) → Prefix n t
  | 0 => ⟨.initial x, .initial x⟩
  | t + 1 => (quiet x t).clean

@[simp] theorem quiet_exec (x : Fin n → Bool) (t : ℕ) : (quiet x t).exec = .initial x := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- Clean infinite continuation: in any depth-`t` reachable execution `A.exec`, no new crashes
    ever occur in any block `r ≥ t`—permanent survivors emit their full nominal streams and
    already-stopped processes remain completely silent forever. -/
theorem clean_infinite_continuation (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) {r : ℕ} (hr : t ≤ r) (u : Fin n) :
    (A.exec.stop u = none →
      activeInBlock A.exec.stop r u = true ∧
      emittedSends P T C A.exec r u = (simBlock P T C A.exec r u).nominalSends) ∧
    (A.exec.stop u ≠ none →
      activeInBlock A.exec.stop r u = false ∧
      emittedSends P T C A.exec r u = []) := by
  constructor
  · intro hnone
    simp [activeInBlock, emittedSends, emittedFromNominal, hnone]
  · intro hsome
    cases h : A.exec.stop u with
    | none => exact False.elim (hsome h)
    | some c =>
      have hlt : c < r := lt_of_lt_of_le (A.reachable.past u c h) hr
      have hnotle : ¬ r ≤ c := by omega
      exact ⟨by simp [activeInBlock, h, hnotle], emittedSends_after_crash P T C A.exec h hlt⟩

/-- A fresh crash during block `t` leaves the entire simulation through block `t` intact. -/
theorem simBlock_before_crash (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (e : Execution n) (p : Fin n) (h : e.stop p = none) (k : ℕ)
    {r : ℕ} (hr : r ≤ t) :
    simBlock P T C (e.crash t p h k) r = simBlock P T C e r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have prev := ih (by omega)
    funext q
    have sameActive :
        activeInBlock (e.crash t p h k).stop (r + 1) q = activeInBlock e.stop (r + 1) q := by
      by_cases eq : q = p
      · subst q
        simp [activeInBlock, Execution.crash, h, hr]
      · simp [activeInBlock, Execution.crash, eq]
    have sameEmit (u : Fin n) (nom : List (TimedSend n M)) :
        emittedFromNominal (e.crash t p h k) r u nom = emittedFromNominal e r u nom := by
      by_cases eq : u = p
      · subst u
        have hlt : r < t := by omega
        simp [emittedFromNominal, Execution.crash, h, hlt]
      · simp [emittedFromNominal, Execution.crash, eq]
    simp only [simBlock, prev, sameActive]
    split
    · have heq :
          (fun u => emittedFromNominal (e.crash t p h k) r u (simBlock P T C e r u).nominalSends) =
          (fun u => emittedFromNominal e r u (simBlock P T C e r u).nominalSends) := by
        funext u
        exact sameEmit u _
      rw [heq]
    · rfl

/-- On a depth-`t` reachable prefix, clean extension delivers full nominal streams from survivors
    and `[]` from already-stopped processes. -/
theorem emittedSends_clean (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (u : Fin n) :
    emittedSends P T C A.exec t u =
      if A.exec.stop u = none then (simBlock P T C A.exec t u).nominalSends else [] := by
  cases h : A.exec.stop u with
  | none => simp [emittedSends, emittedFromNominal, h]
  | some c =>
    have hgt : c < t := A.reachable.past u c h
    simp [emittedSends_after_crash P T C A.exec h hgt]

/-- In a fresh crash at block `t` with prefix cut `k`, the crashing process `p` emits
    `nominalSends.take k` while every other process `u ≠ p` emits identically to `A`. -/
theorem emittedSends_crash (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p : Fin n) (fresh : A.exec.stop p = none) (k : ℕ) (u : Fin n) :
    emittedSends P T C (A.crash p fresh k).exec t u =
      if u = p then (simBlock P T C A.exec t p).nominalSends.take k
      else emittedSends P T C A.exec t u := by
  unfold emittedSends
  rw [Prefix.crash, simBlock_before_crash P T C A.exec p fresh k (le_refl t)]
  by_cases eq : u = p
  · subst u
    simp [emittedFromNominal, Execution.crash]
  · simp [emittedFromNominal, Execution.crash, eq]

/-! ## Inductive Chain of Shared-Observer Links (Adapted for Ordered Crash-Prefix Cuts) -/

theorem successor_eq (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {a b : Execution n} {r : ℕ} {q : Fin n}
    (ha : a.stop q = none) (hb : b.stop q = none)
    (own : simBlock P T C a r q = simBlock P T C b r q)
    (inbox : ∀ u, channelDeliveries T r u q (emittedSends P T C a r u) =
                  channelDeliveries T r u q (emittedSends P T C b r u)) :
    simBlock P T C a (r + 1) q = simBlock P T C b (r + 1) q := by
  have step (e : Execution n) (he : e.stop q = none) :
      simBlock P T C e (r + 1) q =
        evalNextBlock P T C r q (simBlock P T C e r q).loc
          (toInbox (deliveredBatch T r (emittedSends P T C e r) q)) := by
    simp [simBlock, activeInBlock, he]
    rfl
  rw [step a ha, step b hb, own]
  have hbatch : deliveredBatch T r (emittedSends P T C a r) q =
                deliveredBatch T r (emittedSends P T C b r) q :=
    concatMap_congr (fun u _ => inbox u)
  rw [hbatch]

/-- Shared-observer link at depth `t` away from an exceptional process `p` (adapted from
    `StoppingRounds.LinkAt`): every `q ≠ p` has the same survivor status, and if surviving,
    has identical block-`t` result (state, latched decision, nominal outgoing stream). -/
structure LinkAt (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {t : ℕ} (A B : Prefix n t) (p : Fin n) : Prop where
  survivors : ∀ q, q ≠ p → (A.exec.stop q = none ↔ B.exec.stop q = none)
  views : ∀ q, q ≠ p → A.exec.stop q = none →
    simBlock P T C A.exec t q = simBlock P T C B.exec t q

theorem LinkAt.symm (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {A B : Prefix n t} {p : Fin n} (h : LinkAt P T C A B p) : LinkAt P T C B A p :=
  ⟨fun q ne => (h.survivors q ne).symm,
   fun q ne hb => (h.views q ne ((h.survivors q ne).mpr hb)).symm⟩

/-- Finite chain of shared-observer links among depth-`t` reachable prefixes. -/
inductive Chain (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) {t : ℕ} :
    Prefix n t → Prefix n t → Prop where
  | refl (A : Prefix n t) : Chain P T C A A
  | edge {A B : Prefix n t} {p : Fin n} : LinkAt P T C A B p → Chain P T C A B
  | trans {A B D : Prefix n t} : Chain P T C A B → Chain P T C B D → Chain P T C A D

theorem Chain.symm (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {A B : Prefix n t} (path : Chain P T C A B) : Chain P T C B A := by
  induction path with
  | refl A => exact .refl A
  | edge h => exact .edge (h.symm P T C)
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- Clean extension vs a fresh full-stream crash of `p` differs only to `p`. -/
theorem clean_full_link (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) :
    LinkAt P T C A.clean (A.crash p h (simBlock P T C A.exec t p).nominalSends.length) p := by
  let full := (simBlock P T C A.exec t p).nominalSends.length
  have outside (q : Fin n) (ne : q ≠ p) :
      (A.crash p h full).exec.stop q = A.exec.stop q := by
    simp [Prefix.crash, Execution.crash, ne]
  refine ⟨fun q ne => by rw [outside q ne]; rfl, ?_⟩
  intro q ne alive
  apply successor_eq P T C alive ((outside q ne).trans alive)
  · exact (congrFun (simBlock_before_crash P T C A.exec p h full (le_refl t)) q).symm
  · intro u
    rw [emittedSends_crash]
    by_cases eq : u = p
    · subst u
      change channelDeliveries T t p q (emittedSends P T C A.exec t p) = _
      rw [emittedSends_clean]
      simp [h, full, List.take_length]
    · simp [eq, Prefix.clean]

/-- Two successive crash-prefix cuts `k + 1` and `k` (differing by one single send `m` at
    index `k`) are indistinguishable to every process other than `m.dst`, even when `p`'s
    nominal stream sends multiple messages to the same recipient. -/
theorem cut_step_link (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) (k : ℕ) (m : TimedSend n M)
    (htake : (simBlock P T C A.exec t p).nominalSends.take (k + 1) =
             (simBlock P T C A.exec t p).nominalSends.take k ++ [m]) :
    LinkAt P T C (A.crash p h (k + 1)) (A.crash p h k) m.dst := by
  have sameStop : (A.crash p h (k + 1)).exec.stop = (A.crash p h k).exec.stop := rfl
  refine ⟨fun _ _ => by rw [sameStop], ?_⟩
  intro q ne alive
  have alive' : (A.crash p h k).exec.stop q = none := by rwa [← sameStop]
  apply successor_eq P T C alive alive'
  · change simBlock P T C (A.exec.crash t p h (k + 1)) t q =
           simBlock P T C (A.exec.crash t p h k) t q
    rw [simBlock_before_crash P T C A.exec p h (k + 1) (le_refl t),
        simBlock_before_crash P T C A.exec p h k (le_refl t)]
  · intro u
    rw [emittedSends_crash, emittedSends_crash]
    by_cases eq : u = p
    · subst u
      simp only [ite_true, htake]
      unfold channelDeliveries
      rw [List.filter_append]
      have hdrop : ([m].filter (fun msg => decide (msg.dst = q))) = [] := by
        have hneq : m.dst ≠ q := ne.symm
        simp [decide_eq_false hneq]
      rw [hdrop, List.append_nil]
    · simp [eq]

theorem cut_step_link_exists (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) (k : ℕ)
    (hk : k < (simBlock P T C A.exec t p).nominalSends.length) :
    ∃ r : Fin n, LinkAt P T C (A.crash p h (k + 1)) (A.crash p h k) r := by
  obtain ⟨m, _, htake⟩ := take_succ_eq_append (simBlock P T C A.exec t p).nominalSends k hk
  exact ⟨m.dst, cut_step_link P T C A p h k m htake⟩

/-- Walking the crash cut down from the full nominal stream to the empty prefix `0` connects
    the full-stream crash to the empty-stream crash by a finite chain of shared-observer links. -/
theorem full_empty_chain (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p : Fin n) (h : A.exec.stop p = none) :
    Chain P T C (A.crash p h (simBlock P T C A.exec t p).nominalSends.length) (A.crash p h 0) := by
  suffices ∀ k ≤ (simBlock P T C A.exec t p).nominalSends.length,
      Chain P T C (A.crash p h k) (A.crash p h 0) from this _ (le_refl _)
  intro k hk
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    obtain ⟨r, hedge⟩ := cut_step_link_exists P T C A p h k (by omega)
    exact .trans (.edge hedge) (ih (by omega))

/-- Silence process `p` for block `t`: if `p` is still alive, crash it with cut `0`;
    if `p` already crashed earlier, extend cleanly. -/
def Prefix.silence (A : Prefix n t) (p : Fin n) : Prefix n (t + 1) :=
  if h : A.exec.stop p = none then A.crash p h 0 else A.clean

theorem clean_silence_chain (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p : Fin n) : Chain P T C A.clean (A.silence p) := by
  unfold Prefix.silence
  split
  · rename_i h
    exact .trans (.edge (clean_full_link P T C A p h)) (full_empty_chain P T C A p h)
  · exact .refl _

private theorem silence_stop (A : Prefix n t) (p q : Fin n) (ne : q ≠ p) :
    (A.silence p).exec.stop q = A.exec.stop q := by
  unfold Prefix.silence
  split <;> simp [Prefix.clean, Prefix.crash, Execution.crash, ne]

private theorem silence_old (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p : Fin n) :
    simBlock P T C (A.silence p).exec t = simBlock P T C A.exec t := by
  unfold Prefix.silence
  split
  · rename_i fresh
    exact simBlock_before_crash P T C A.exec p fresh 0 (le_refl t)
  · rfl

theorem silence_emitted (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    (A : Prefix n t) (p u : Fin n) :
    emittedSends P T C (A.silence p).exec t u =
      if u = p then [] else emittedSends P T C A.exec t u := by
  unfold Prefix.silence
  split
  · rw [emittedSends_crash]
    simp
  · rename_i dead
    by_cases eq : u = p
    · subst u
      simp [Prefix.clean, emittedSends_clean, dead]
    · simp [eq, Prefix.clean]

/-- Empty crash cut vs an already-stopped sender (or two empty cuts / two clean dead extensions)
    yields a shared-observer link at depth `t + 1`. -/
theorem silence_link (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {A B : Prefix n t} {p : Fin n} (h : LinkAt P T C A B p) :
    LinkAt P T C (A.silence p) (B.silence p) p := by
  refine ⟨fun q ne => by rw [silence_stop A p q ne, silence_stop B p q ne]; exact h.survivors q ne, ?_⟩
  intro q ne alive
  have ha := (silence_stop A p q ne).symm.trans alive
  have hb := (h.survivors q ne).mp ha
  apply successor_eq P T C alive ((silence_stop B p q ne).trans hb)
  · rw [silence_old, silence_old]
    exact h.views q ne ha
  · intro u
    rw [silence_emitted, silence_emitted]
    by_cases eq : u = p
    · simp [eq]
    · simp only [eq, ite_false, emittedSends_clean]
      by_cases hu : A.exec.stop u = none
      · simp [hu, (h.survivors u eq).mp hu, h.views u eq hu]
      · have dead : B.exec.stop u ≠ none := fun hb' => hu ((h.survivors u eq).mpr hb')
        simp [hu, dead]

private theorem firstBits_zero : firstBits n 0 = fun _ => false := by
  funext q; simp [firstBits]

private theorem firstBits_all : firstBits n n = fun _ => true := by
  funext q; simp [firstBits]

private theorem firstBits_other {j : ℕ} (hj : j < n) (q : Fin n) (ne : q ≠ ⟨j, hj⟩) :
    firstBits n j q = firstBits n (j + 1) q := by
  have diff : q.val ≠ j := fun eq => ne (Fin.ext eq)
  simp only [firstBits, decide_eq_decide]
  omega

/-- Initial chain at depth `0` (after block `0 = [0, d)`, with zero deliveries and zero crashes)
    connecting the all-`false` input to the all-`true` input by flipping one process at a time. -/
theorem initial_chain (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) :
    Chain P T C (quiet (fun _ => false) 0) (quiet (fun _ => true) 0) := by
  have upto (j : ℕ) (hj : j ≤ n) :
      Chain P T C (quiet (firstBits n 0) 0) (quiet (firstBits n j) 0) := by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      refine .trans (ih (by omega)) (.edge (p := ⟨j, by omega⟩) ?_)
      refine ⟨fun _ _ => Iff.rfl, ?_⟩
      intro q ne _
      simp [quiet_exec, simBlock, Execution.initial, firstBits_other (by omega) q ne]
  simpa only [firstBits_zero, firstBits_all] using upto n (le_refl n)

theorem lift_link (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {A B : Prefix n t} {p : Fin n} (h : LinkAt P T C A B p) :
    Chain P T C A.clean B.clean :=
  .trans (clean_silence_chain P T C A p)
    (.trans (.edge (silence_link P T C h)) ((clean_silence_chain P T C B p).symm P T C))

theorem lift_chain (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {A B : Prefix n t} (path : Chain P T C A B) : Chain P T C A.clean B.clean := by
  induction path with
  | refl => exact .refl _
  | edge h => exact lift_link P T C h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Inductive chain at depth `t` connecting the failure-free all-`false` prefix to the
    failure-free all-`true` prefix. -/
theorem block_chain (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) (t : ℕ) :
    Chain P T C (quiet (fun _ => false) t) (quiet (fun _ => true) t) := by
  induction t with
  | zero => exact initial_chain P T C
  | succ t ih => exact lift_chain P T C ih

/-- Population bound `t + 2 ≤ n` guarantees a permanent survivor away from any exception `p`. -/
theorem survivor_away (A : Prefix n t) (hn : t + 2 ≤ n) (p : Fin n) :
    ∃ q, q ≠ p ∧ A.exec.stop q = none := by
  apply Classical.byContradiction
  intro missing
  have sub : List.finRange n ⊆ p :: stopped A.exec.stop := by
    intro q _
    by_cases eq : q = p
    · simp [eq]
    · apply List.mem_cons_of_mem
      apply mem_stopped.mpr
      cases h : A.exec.stop q with
      | none => exact False.elim (missing ⟨q, eq, h⟩)
      | some _ => rfl
  have bound := A.reachable.budget
  have card := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange, List.length_cons] at card
  omega

theorem shared_observer (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {A B : Prefix n t} {p : Fin n} (hn : t + 2 ≤ n) (h : LinkAt P T C A B p) :
    ∃ q, q ≠ p ∧ A.exec.stop q = none ∧ B.exec.stop q = none ∧
      simBlock P T C A.exec t q = simBlock P T C B.exec t q := by
  obtain ⟨q, ne, ha⟩ := survivor_away A hn p
  exact ⟨q, ne, ha, (h.survivors q ne).mp ha, h.views q ne ha⟩

/-! ## Consensus Specification and the Basic `(f + 1) * d` Lower Bound -/

/-- Consensus safety (agreement on permanent survivors and failure-free unanimity) plus
    survivor termination for local step program `P` under timing `T` and legal cadence `C`. -/
structure Solves (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) (f : ℕ) : Prop where
  agreement : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ i j, e.stop i = none → e.stop j = none →
    ∀ d₁ d₂, DecisionEvent P T C e i d₁ → DecisionEvent P T C e j d₂ →
      d₁.value = d₂.value
  validity : ∀ (e : Execution n) (a : Bool),
    (∀ i, e.input i = a) → (∀ i, e.stop i = none) →
    ∀ i d, DecisionEvent P T C e i d → d.value = a
  termination : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
    ∀ i, e.stop i = none → ∃ d, DecisionEvent P T C e i d

/-- All permanent survivors in prefix `A` have latched a decision by block `t` with common value `b`
    (their individual decision timestamps may differ). -/
def Common (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {t : ℕ} (A : Prefix n t) (b : Bool) : Prop :=
  ∀ q, A.exec.stop q = none →
    ∃ d, (simBlock P T C A.exec t q).loc.latched = some d ∧ d.value = b

private theorem common_of_deadline (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {f : ℕ} (hn : f + 2 ≤ n)
    (agreement : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
      ∀ i j, e.stop i = none → e.stop j = none →
      ∀ d₁ d₂, DecisionEvent P T C e i d₁ → DecisionEvent P T C e j d₂ →
        d₁.value = d₂.value)
    (deadline : ∀ (e : Execution n), Reachable f e → (stopped e.stop).length ≤ f →
      ∀ q, e.stop q = none → (simBlock P T C e f q).loc.latched ≠ none)
    (A : Prefix n f) : ∃ b, Common P T C A b := by
  have has (q : Fin n) (hq : A.exec.stop q = none) :
      ∃ d, (simBlock P T C A.exec f q).loc.latched = some d := by
    cases h : (simBlock P T C A.exec f q).loc.latched with
    | none => exact False.elim (deadline A.exec A.reachable A.reachable.budget q hq h)
    | some d => exact ⟨d, rfl⟩
  obtain ⟨i, _, hi⟩ := survivor_away A hn ⟨0, by omega⟩
  obtain ⟨dᵢ, hdᵢ⟩ := has i hi
  obtain ⟨rᵢ, _, heᵢ, _⟩ := latched_witness P T C A.exec f i hi hdᵢ
  refine ⟨dᵢ.value, ?_⟩
  intro j hj
  obtain ⟨dⱼ, hdⱼ⟩ := has j hj
  obtain ⟨rⱼ, _, heⱼ, _⟩ := latched_witness P T C A.exec f j hj hdⱼ
  have hval := agreement A.exec A.reachable.budget j i hj hi dⱼ dᵢ ⟨rⱼ, heⱼ⟩ ⟨rᵢ, heᵢ⟩
  exact ⟨dⱼ, hdⱼ, hval⟩

theorem transfer_chain (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {f : ℕ} {A B : Prefix n f} (hn : f + 2 ≤ n)
    (bits : ∀ D : Prefix n f, ∃ b, Common P T C D b) (path : Chain P T C A B) (a : Bool) :
    Common P T C A a → Common P T C B a := by
  induction path with
  | refl => exact id
  | @edge X Y p h =>
    intro left
    obtain ⟨b, right⟩ := bits Y
    obtain ⟨q, _, hx, hy, same⟩ := shared_observer P T C hn h
    obtain ⟨d₁, hd₁, hv₁⟩ := left q hx
    obtain ⟨d₂, hd₂, hv₂⟩ := right q hy
    have heq : some d₁ = some d₂ :=
      hd₁.symm.trans ((congrArg (fun r => r.loc.latched) same).trans hd₂)
    have hd : d₁ = d₂ := Option.some.inj heq
    have hab : a = b := hv₁.symm.trans ((congrArg DecisionRecord.value hd).trans hv₂)
    exact hab ▸ right
  | trans _ _ ih₁ ih₂ => exact fun left => ih₂ (ih₁ left)

private theorem endpoint_bit (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T)
    {f : ℕ} (hn : f + 2 ≤ n)
    (validity : ∀ (e : Execution n) (a : Bool),
      (∀ i, e.input i = a) → (∀ i, e.stop i = none) →
      ∀ i d, DecisionEvent P T C e i d → d.value = a)
    (x b : Bool) (h : Common P T C (quiet (fun _ => x) f) b) : b = x := by
  let q : Fin n := ⟨0, by omega⟩
  have hq : (quiet (fun _ => x) f).exec.stop q = none := by simp [Execution.initial]
  obtain ⟨d, hd, hval⟩ := h q hq
  obtain ⟨r, _, hev, _⟩ := latched_witness P T C _ f q hq hd
  rw [quiet_exec] at hev
  have hvalid := validity (Execution.initial (fun _ => x)) x (fun _ => rfl) (fun _ => rfl)
    q d ⟨r, hev⟩
  exact hval.symm.trans hvalid

/-- Safety-only form of the ADLS §4 / Lynch §25.3.2 basic `(f + 1) * d` lower bound:
    under agreement and failure-free unanimity alone, for `f + 2 ≤ n` and any legal cadence `C`,
    there exists a reachable admissible execution with at most `f` crashes and a permanent
    survivor that emits no decision strictly before `(f + 1) * d`. -/
theorem timed_consensus_no_early_decision
    (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) {f : ℕ} (hn : f + 2 ≤ n)
    (agreement : ∀ (e : Execution n), (stopped e.stop).length ≤ f →
      ∀ i j, e.stop i = none → e.stop j = none →
      ∀ d₁ d₂, DecisionEvent P T C e i d₁ → DecisionEvent P T C e j d₂ →
        d₁.value = d₂.value)
    (validity : ∀ (e : Execution n) (a : Bool),
      (∀ i, e.input i = a) → (∀ i, e.stop i = none) →
      ∀ i d, DecisionEvent P T C e i d → d.value = a) :
    ∃ (e : Execution n) (i : Fin n),
      Reachable f e ∧
      (stopped e.stop).length ≤ f ∧
      e.stop i = none ∧
      (∀ d, DecisionEvent P T C e i d → ((f + 1 : ℕ) : ℝ) * T.d ≤ d.time) := by
  have hex : ∃ (e : Execution n) (i : Fin n),
      Reachable f e ∧ (stopped e.stop).length ≤ f ∧ e.stop i = none ∧
        (simBlock P T C e f i).loc.latched = none := by
    apply Classical.byContradiction
    intro neg
    have deadline : ∀ (e : Execution n), Reachable f e → (stopped e.stop).length ≤ f →
        ∀ q, e.stop q = none → (simBlock P T C e f q).loc.latched ≠ none :=
      fun e hr hb q hq hnone => neg ⟨e, q, hr, hb, hq, hnone⟩
    have bits := common_of_deadline P T C hn agreement deadline
    obtain ⟨a, left⟩ := bits (quiet (fun _ => false) f)
    have zero := endpoint_bit P T C hn validity false a left
    have right := transfer_chain P T C hn bits (block_chain P T C f) a left
    have one := endpoint_bit P T C hn validity true a right
    exact Bool.noConfusion (zero.symm.trans one)
  obtain ⟨e, i, hr, hb, hi, hnone⟩ := hex
  exact ⟨e, i, hr, hb, hi,
    (latched_none_iff_no_decision_before_time P T C e f i hi).mp hnone⟩

/-- Full ADLS §4 / Lynch §25.3.2 basic `(f + 1) * d` lower bound witness:
    for any deterministic local step program solving `f`-resilient consensus among `n ≥ f + 2`
    processes under timing `T` and any legal cadence `C`, there exists a reachable admissible
    infinite execution with at most `f` crashes and a permanent survivor that never decides
    before `(f + 1) * d` and reaches its decision at some timestamp `≥ (f + 1) * d`. -/
theorem timed_consensus_lower_bound
    (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) {f : ℕ}
    (hn : f + 2 ≤ n) (solves : Solves P T C f) :
    ∃ (e : Execution n) (i : Fin n),
      Reachable f e ∧
      (stopped e.stop).length ≤ f ∧
      e.stop i = none ∧
      (∀ d, DecisionEvent P T C e i d → ((f + 1 : ℕ) : ℝ) * T.d ≤ d.time) ∧
      (∃ d, DecisionEvent P T C e i d ∧ ((f + 1 : ℕ) : ℝ) * T.d ≤ d.time) := by
  obtain ⟨e, i, hr, hb, hi, hge⟩ :=
    timed_consensus_no_early_decision P T C hn solves.agreement solves.validity
  obtain ⟨d, hd⟩ := solves.termination e hb i hi
  exact ⟨e, i, hr, hb, hi, hge, ⟨d, hd, hge d hd⟩⟩

/-- Strict-deadline impossibility: no deterministic local step program can guarantee every
    permanent survivor decides strictly before `(f + 1) * d`. -/
theorem no_strict_deadline_before_f_plus_one_d
    (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) {f : ℕ}
    (hn : f + 2 ≤ n) (solves : Solves P T C f) :
    ¬ (∀ (e : Execution n), (stopped e.stop).length ≤ f →
        ∀ i, e.stop i = none →
          ∃ d, DecisionEvent P T C e i d ∧ d.time < ((f + 1 : ℕ) : ℝ) * T.d) := by
  intro hdead
  obtain ⟨e, i, _, hb, hi, hge, _⟩ := timed_consensus_lower_bound P T C hn solves
  obtain ⟨d, hd, hlt⟩ := hdead e hb i hi
  linarith [hge d hd]

/-- No fixed real deadline `D < (f + 1) * d` is achievable for `f`-resilient consensus. -/
theorem no_deadline_lt_f_plus_one_d
    (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) {f : ℕ} {D : ℝ}
    (hn : f + 2 ≤ n) (hD : D < ((f + 1 : ℕ) : ℝ) * T.d) (solves : Solves P T C f) :
    ¬ (∀ (e : Execution n), (stopped e.stop).length ≤ f →
        ∀ i, e.stop i = none →
          ∃ d, DecisionEvent P T C e i d ∧ d.time ≤ D) := by
  intro hdead
  apply no_strict_deadline_before_f_plus_one_d P T C hn solves
  intro e hb i hi
  obtain ⟨d, hd, hle⟩ := hdead e hb i hi
  exact ⟨d, hd, lt_of_le_of_lt hle hD⟩

/-- Specialization of the lower bound to the upper-endpoint legal cadence `step = c₂`. -/
theorem timed_consensus_lower_bound_upper_cadence
    (P : LocalProgram n S M) (T : TimingParams) {f : ℕ}
    (hn : f + 2 ≤ n) (solves : Solves P T (Cadence.upperEndpoint T) f) :
    ∃ (e : Execution n) (i : Fin n),
      Reachable f e ∧
      (stopped e.stop).length ≤ f ∧
      e.stop i = none ∧
      (∀ d, DecisionEvent P T (Cadence.upperEndpoint T) e i d →
        ((f + 1 : ℕ) : ℝ) * T.d ≤ d.time) ∧
      (∃ d, DecisionEvent P T (Cadence.upperEndpoint T) e i d ∧
        ((f + 1 : ℕ) : ℝ) * T.d ≤ d.time) :=
  timed_consensus_lower_bound P T (Cadence.upperEndpoint T) hn solves

end

end DistributedAlgorithms.IOA.TimedConsensusLowerBound

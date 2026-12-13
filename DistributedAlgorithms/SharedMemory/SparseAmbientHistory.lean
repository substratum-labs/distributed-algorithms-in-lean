import Std
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.AtomicHistorySafety

/-!
Supporting ambient-time history lemmas for replaying a concrete crash-tolerant
SWMR ABD register inside a turn-restricted client's register bank.

Rather than padding hidden actions with synthetic calls and erasing them later,
we work directly on a sparse ambient-time stream `ev : Nat → Option (Event Input Output)`
(where `none` models internal/network/stop steps and quiescent tails after a finite
execution) and feed the ambient-time finite prefix predicate `AmbientNode` directly
into `AtomicHistorySafety.exists_blockSchedule_of_prefixes`.

This yields:
1. Exact physical windows `[cutLow ev N c, cutHigh ev N c]` for every history cut `c`.
2. A coherent ambient-time infinite block schedule `AmbientInfiniteWitness` of actual
   invocations with uniquely determined replay outputs for both completed responses
   and already-effective pending writes, including finite quiescent projections.
-/

namespace DistributedAlgorithms.SharedMemory.SparseAmbientHistory

open DistributedAlgorithms.SharedMemory.AtomicHistory

variable {Input Output State : Type}

/-! ### 1. List and `Nodup` Helpers -/

private theorem sublist_mem {α : Type} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    ∀ {a}, a ∈ l₁ → a ∈ l₂ := by
  induction h with
  | slnil => intro _ ha; cases ha
  | cons _ _ ih => intro _ ha; exact List.mem_cons_of_mem _ (ih ha)
  | cons_cons _ _ ih =>
    intro _ ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact List.mem_cons_of_mem _ (ih ha)

private theorem nodup_of_map {α β : Type} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail⟩
    intro b hb eq
    exact hhead (f b) (List.mem_map.mpr ⟨b, hb, rfl⟩) (congrArg f eq)

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (inj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail⟩
    intro y hy eq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact hhead b hb (inj a b eq)

private theorem not_mem_of_nodup_append {α : Type} {xs ys : List α} {a : α}
    (h : (xs ++ ys).Nodup) (hxs : a ∈ xs) (hys : a ∈ ys) : False := by
  induction xs with
  | nil => cases hxs
  | cons x rest ih =>
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hxs with rfl | hrestMem
    · exact hx _ (List.mem_append.mpr (Or.inr hys)) rfl
    · exact ih hrest hrestMem

private theorem prefix_of_sublist_monotone {m : Nat} {ys xs : List (Nat × Nat)}
    (hsub : ys.Sublist xs)
    (hmem : ∀ p, p ∈ ys ↔ p ∈ xs ∧ p.2 ≤ m)
    (hnodup : xs.Nodup)
    (hord : xs.Pairwise (fun a b => a.2 ≤ b.2)) :
    ∃ rest, xs = ys ++ rest := by
  induction hsub with
  | slnil => exact ⟨[], rfl⟩
  | @cons l₁ l₂ a hsub' _ =>
    obtain ⟨haNotIn, _⟩ := List.pairwise_cons.mp hnodup
    obtain ⟨hhead, _⟩ := List.pairwise_cons.mp hord
    cases l₁ with
    | nil => exact ⟨a :: l₂, rfl⟩
    | cons b bs =>
      have hbMem : b ∈ b :: bs := by simp
      have hbLe : b.2 ≤ m := ((hmem b).mp hbMem).2
      have hbInL2 : b ∈ l₂ := sublist_mem hsub' hbMem
      have haLe : a.2 ≤ m := Nat.le_trans (hhead b hbInL2) hbLe
      have haInY : a ∈ b :: bs := (hmem a).mpr ⟨by simp, haLe⟩
      have haInL2 : a ∈ l₂ := sublist_mem hsub' haInY
      exact (haNotIn a haInL2 rfl).elim
  | @cons_cons l₁ l₂ a hsub' ih =>
    obtain ⟨haNotIn, hnodup'⟩ := List.pairwise_cons.mp hnodup
    obtain ⟨_, hord'⟩ := List.pairwise_cons.mp hord
    have hmem' : ∀ p, p ∈ l₁ ↔ p ∈ l₂ ∧ p.2 ≤ m := by
      intro p
      constructor
      · intro hp
        exact ⟨sublist_mem hsub' hp, ((hmem p).mp (List.mem_cons_of_mem _ hp)).2⟩
      · rintro ⟨hpL2, hpLe⟩
        have hpA : p ∈ a :: l₁ := (hmem p).mpr ⟨List.mem_cons_of_mem _ hpL2, hpLe⟩
        rcases List.mem_cons.mp hpA with rfl | hp
        · exact (haNotIn _ hpL2 rfl).elim
        · exact hp
    obtain ⟨rest, hrest⟩ := ih hmem' hnodup' hord'
    exact ⟨rest, by simp [hrest]⟩

/-! ### 2. Sparse Event Streams and Fixed Increasing History Clock -/

/-- Ambient-time external event stream: `some e` at external invoke/respond steps,
`none` at internal/network/stop steps or after a finite quiescent execution ends. -/
abbrev SparseStream (Input Output : Type) := Nat → Option (Event Input Output)

def historyAt (ev : SparseStream Input Output) (k : Nat) : History Input Output :=
  match ev k with
  | some e => [e]
  | none => []

def sparsePrefix (ev : SparseStream Input Output) : Nat → History Input Output
  | 0 => []
  | n + 1 => sparsePrefix ev n ++ historyAt ev n

def stepsAt (ev : SparseStream Input Output) (k : Nat) : List Nat :=
  match ev k with
  | some _ => [k]
  | none => []

def sparseSteps (ev : SparseStream Input Output) : Nat → List Nat
  | 0 => []
  | n + 1 => sparseSteps ev n ++ stepsAt ev n

theorem sparseSteps_length (ev : SparseStream Input Output) (N : Nat) :
    (sparseSteps ev N).length = (sparsePrefix ev N).length := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sparseSteps, sparsePrefix, stepsAt, historyAt, List.length_append]
    cases ev n <;> simp [ih]

/-- Ambient physical step index corresponding to history position `idx` in `sparsePrefix ev N`. -/
def stepOfIdx (ev : SparseStream Input Output) (N : Nat)
    (idx : Fin (sparsePrefix ev N).length) : Nat :=
  (sparseSteps ev N)[idx.val]'(by rw [sparseSteps_length]; exact idx.isLt)

theorem sparsePrefix_length_succ_none (ev : SparseStream Input Output) {n : Nat}
    (he : ev n = none) :
    (sparsePrefix ev (n + 1)).length = (sparsePrefix ev n).length := by
  simp [sparsePrefix, historyAt, he]

theorem sparsePrefix_length_succ_some (ev : SparseStream Input Output) {n : Nat}
    {e : Event Input Output} (he : ev n = some e) :
    (sparsePrefix ev (n + 1)).length = (sparsePrefix ev n).length + 1 := by
  simp [sparsePrefix, historyAt, he]

theorem sparsePrefix_length_le_succ (ev : SparseStream Input Output) (n : Nat) :
    (sparsePrefix ev n).length ≤ (sparsePrefix ev (n + 1)).length := by
  cases he : ev n with
  | none => rw [sparsePrefix_length_succ_none ev he]; exact Nat.le_refl _
  | some e => rw [sparsePrefix_length_succ_some ev he]; exact Nat.le_succ _

theorem sparsePrefix_length_mono (ev : SparseStream Input Output) {m n : Nat} (h : m ≤ n) :
    (sparsePrefix ev m).length ≤ (sparsePrefix ev n).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (sparsePrefix_length_le_succ ev _)

theorem stepOfIdx_succ_of_lt (ev : SparseStream Input Output) (n : Nat)
    {idx : Fin (sparsePrefix ev (n + 1)).length}
    (hlt : idx.val < (sparsePrefix ev n).length) :
    stepOfIdx ev (n + 1) idx = stepOfIdx ev n ⟨idx.val, hlt⟩ := by
  simp only [stepOfIdx, sparseSteps]
  exact List.getElem_append_left (by rw [sparseSteps_length]; exact hlt)

theorem sparsePrefix_succ_get_of_lt (ev : SparseStream Input Output) (n : Nat)
    {idx : Fin (sparsePrefix ev (n + 1)).length}
    (hlt : idx.val < (sparsePrefix ev n).length) :
    (sparsePrefix ev (n + 1)).get idx = (sparsePrefix ev n).get ⟨idx.val, hlt⟩ := by
  simp only [List.get_eq_getElem, sparsePrefix]
  exact List.getElem_append_left hlt

theorem stepOfIdx_succ_last (ev : SparseStream Input Output) {n : Nat}
    {e : Event Input Output} (he : ev n = some e)
    {idx : Fin (sparsePrefix ev (n + 1)).length}
    (heq : idx.val = (sparsePrefix ev n).length) :
    stepOfIdx ev (n + 1) idx = n := by
  simp only [stepOfIdx, sparseSteps, stepsAt, he]
  rw [List.getElem_append_right (by rw [sparseSteps_length]; omega)]
  simp [sparseSteps_length, heq]

theorem sparsePrefix_succ_get_last (ev : SparseStream Input Output) {n : Nat}
    {e : Event Input Output} (he : ev n = some e)
    {idx : Fin (sparsePrefix ev (n + 1)).length}
    (heq : idx.val = (sparsePrefix ev n).length) :
    (sparsePrefix ev (n + 1)).get idx = e := by
  change (sparsePrefix ev (n + 1))[idx.val] = e
  have eq : sparsePrefix ev (n + 1) = sparsePrefix ev n ++ [e] := by
    simp [sparsePrefix, historyAt, he]
  have hit : (sparsePrefix ev (n + 1))[(sparsePrefix ev n).length]? = some e := by
    rw [eq]
    simp
  rw [← heq, List.getElem?_eq_getElem idx.isLt] at hit
  exact Option.some.inj hit

theorem stepOfIdx_lt (ev : SparseStream Input Output) (N : Nat)
    (idx : Fin (sparsePrefix ev N).length) : stepOfIdx ev N idx < N := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ idx.isLt).elim
  | succ n ih =>
    cases he : ev n with
    | none =>
      have hlen := sparsePrefix_length_succ_none ev he
      have hlt : idx.val < (sparsePrefix ev n).length := hlen ▸ idx.isLt
      rw [stepOfIdx_succ_of_lt ev n hlt]
      exact Nat.lt_succ_of_lt (ih ⟨idx.val, hlt⟩)
    | some e =>
      have hlen := sparsePrefix_length_succ_some ev he
      by_cases hlt : idx.val < (sparsePrefix ev n).length
      · rw [stepOfIdx_succ_of_lt ev n hlt]
        exact Nat.lt_succ_of_lt (ih ⟨idx.val, hlt⟩)
      · have heq : idx.val = (sparsePrefix ev n).length := by omega
        rw [stepOfIdx_succ_last ev he heq]
        exact Nat.lt_succ_self n

theorem stepOfIdx_strictMono (ev : SparseStream Input Output) (N : Nat)
    {i j : Fin (sparsePrefix ev N).length} (h : i < j) :
    stepOfIdx ev N i < stepOfIdx ev N j := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ j.isLt).elim
  | succ n ih =>
    cases he : ev n with
    | none =>
      have hlen := sparsePrefix_length_succ_none ev he
      have hi : i.val < (sparsePrefix ev n).length := hlen ▸ i.isLt
      have hj : j.val < (sparsePrefix ev n).length := hlen ▸ j.isLt
      rw [stepOfIdx_succ_of_lt ev n hi, stepOfIdx_succ_of_lt ev n hj]
      exact ih (i := ⟨i.val, hi⟩) (j := ⟨j.val, hj⟩) h
    | some e =>
      have hlen := sparsePrefix_length_succ_some ev he
      by_cases hj : j.val < (sparsePrefix ev n).length
      · have hi : i.val < (sparsePrefix ev n).length := Nat.lt_trans h hj
        rw [stepOfIdx_succ_of_lt ev n hi, stepOfIdx_succ_of_lt ev n hj]
        exact ih (i := ⟨i.val, hi⟩) (j := ⟨j.val, hj⟩) h
      · have hjEq : j.val = (sparsePrefix ev n).length := by omega
        have hi : i.val < (sparsePrefix ev n).length := by omega
        rw [stepOfIdx_succ_of_lt ev n hi, stepOfIdx_succ_last ev he hjEq]
        exact stepOfIdx_lt ev n ⟨i.val, hi⟩

theorem stepOfIdx_lt_iff (ev : SparseStream Input Output) (N : Nat)
    {i j : Fin (sparsePrefix ev N).length} :
    stepOfIdx ev N i < stepOfIdx ev N j ↔ i < j := by
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy i.val j.val with h | heq | h
    · exact h
    · have : i = j := Fin.ext heq
      rw [this] at hlt
      exact (Nat.lt_irrefl _ hlt).elim
    · exact (Nat.lt_asymm hlt (stepOfIdx_strictMono ev N h)).elim
  · exact stepOfIdx_strictMono ev N

theorem stepOfIdx_le_iff (ev : SparseStream Input Output) (N : Nat)
    {i j : Fin (sparsePrefix ev N).length} :
    stepOfIdx ev N i ≤ stepOfIdx ev N j ↔ i.val ≤ j.val := by
  constructor
  · intro hle
    exact Nat.le_of_not_gt fun hgt =>
      Nat.not_lt_of_ge hle (stepOfIdx_strictMono ev N hgt)
  · intro hle
    exact Nat.le_of_not_gt fun hgt =>
      Nat.not_lt_of_ge hle ((stepOfIdx_lt_iff ev N).mp hgt)

theorem stepOfIdx_injective (ev : SparseStream Input Output) (N : Nat)
    {i j : Fin (sparsePrefix ev N).length}
    (h : stepOfIdx ev N i = stepOfIdx ev N j) : i = j := by
  apply Fin.ext
  exact Nat.le_antisymm
    ((stepOfIdx_le_iff ev N).mp (Nat.le_of_eq h))
    ((stepOfIdx_le_iff ev N).mp (Nat.le_of_eq h.symm))

theorem ev_stepOfIdx (ev : SparseStream Input Output) (N : Nat)
    (idx : Fin (sparsePrefix ev N).length) :
    ev (stepOfIdx ev N idx) = some ((sparsePrefix ev N).get idx) := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ idx.isLt).elim
  | succ n ih =>
    cases he : ev n with
    | none =>
      have hlen := sparsePrefix_length_succ_none ev he
      have hlt : idx.val < (sparsePrefix ev n).length := hlen ▸ idx.isLt
      rw [stepOfIdx_succ_of_lt ev n hlt, sparsePrefix_succ_get_of_lt ev n hlt]
      exact ih ⟨idx.val, hlt⟩
    | some e =>
      have hlen := sparsePrefix_length_succ_some ev he
      by_cases hlt : idx.val < (sparsePrefix ev n).length
      · rw [stepOfIdx_succ_of_lt ev n hlt, sparsePrefix_succ_get_of_lt ev n hlt]
        exact ih ⟨idx.val, hlt⟩
      · have heq : idx.val = (sparsePrefix ev n).length := by omega
        rw [stepOfIdx_succ_last ev he heq, sparsePrefix_succ_get_last ev he heq]
        exact he

theorem exists_idx_of_ev (ev : SparseStream Input Output) {N k : Nat}
    (hk : k < N) {e : Event Input Output} (he : ev k = some e) :
    ∃ idx : Fin (sparsePrefix ev N).length,
      stepOfIdx ev N idx = k ∧ (sparsePrefix ev N).get idx = e := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    by_cases hkn : k < n
    · obtain ⟨idx, hstep, hget⟩ := ih hkn
      have hlt : idx.val < (sparsePrefix ev (n + 1)).length :=
        Nat.lt_of_lt_of_le idx.isLt (sparsePrefix_length_le_succ ev n)
      refine ⟨⟨idx.val, hlt⟩, ?_, ?_⟩
      · rw [stepOfIdx_succ_of_lt ev n idx.isLt]; exact hstep
      · rw [sparsePrefix_succ_get_of_lt ev n idx.isLt]; exact hget
    · have hEq : k = n := by omega
      subst hEq
      have hlt : (sparsePrefix ev k).length < (sparsePrefix ev (k + 1)).length := by
        rw [sparsePrefix_length_succ_some ev he]; exact Nat.lt_succ_self _
      refine ⟨⟨(sparsePrefix ev k).length, hlt⟩, ?_, ?_⟩
      · exact stepOfIdx_succ_last ev he rfl
      · exact sparsePrefix_succ_get_last ev he rfl

theorem stepOfIdx_of_le (ev : SparseStream Input Output) {m n : Nat} (h : m ≤ n)
    (idx : Fin (sparsePrefix ev m).length) :
    stepOfIdx ev n ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (sparsePrefix_length_mono ev h)⟩ =
      stepOfIdx ev m idx := by
  induction h with
  | refl => rfl
  | step hle ih =>
    rw [stepOfIdx_succ_of_lt ev _ (Nat.lt_of_lt_of_le idx.isLt (sparsePrefix_length_mono ev hle))]
    exact ih

theorem stepOfIdx_lt_iff_lt_prefix_length (ev : SparseStream Input Output) {t N : Nat}
    (htN : t ≤ N) (idx : Fin (sparsePrefix ev N).length) :
    stepOfIdx ev N idx < t ↔ idx.val < (sparsePrefix ev t).length := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ idx.isLt).elim
  | succ n ih =>
    by_cases hEq : t = n + 1
    · subst hEq
      exact ⟨fun _ => idx.isLt, fun _ => stepOfIdx_lt ev (n + 1) idx⟩
    · have htn : t ≤ n := by omega
      cases he : ev n with
      | none =>
        have hlen := sparsePrefix_length_succ_none ev he
        have hlt : idx.val < (sparsePrefix ev n).length := hlen ▸ idx.isLt
        rw [stepOfIdx_succ_of_lt ev n hlt]
        exact ih htn ⟨idx.val, hlt⟩
      | some e =>
        have hlen := sparsePrefix_length_succ_some ev he
        by_cases hlt : idx.val < (sparsePrefix ev n).length
        · rw [stepOfIdx_succ_of_lt ev n hlt]
          exact ih htn ⟨idx.val, hlt⟩
        · have hidx : idx.val = (sparsePrefix ev n).length := by omega
          rw [stepOfIdx_succ_last ev he hidx]
          have hmono := sparsePrefix_length_mono ev htn
          constructor
          · intro hlt'; omega
          · intro hlt'; omega

theorem sparsePrefix_quiescent (ev : SparseStream Input Output) {L N : Nat}
    (hLN : L ≤ N) (quiet : ∀ k ≥ L, ev k = none) :
    sparsePrefix ev N = sparsePrefix ev L := by
  induction hLN with
  | refl => rfl
  | @step m hLm ih =>
    simp [sparsePrefix, historyAt, quiet m hLm, ih]

/-! ### 3. Mapping Selected Real History Cuts Back to Physical Windows -/

/-- Earliest ambient physical cut realizing history cut `c` within prefix `N`.
`cutLow ev N 0 = 0`; for `0 < c ≤ (sparsePrefix ev N).length`, it is one step
after the `(c - 1)`-th external event. -/
def cutLow (ev : SparseStream Input Output) (N c : Nat) : Nat :=
  match c with
  | 0 => 0
  | c' + 1 =>
    if h : c' < (sparsePrefix ev N).length then
      stepOfIdx ev N ⟨c', h⟩ + 1
    else
      N

/-- Latest ambient physical cut realizing history cut `c` within prefix `N`.
For `c < (sparsePrefix ev N).length`, it is the step of the `c`-th external event;
for `c ≥ (sparsePrefix ev N).length`, it is `N`. -/
def cutHigh (ev : SparseStream Input Output) (N c : Nat) : Nat :=
  if h : c < (sparsePrefix ev N).length then
    stepOfIdx ev N ⟨c, h⟩
  else
    N

theorem cutHigh_le (ev : SparseStream Input Output) (N c : Nat) :
    cutHigh ev N c ≤ N := by
  unfold cutHigh
  split
  · exact Nat.le_of_lt (stepOfIdx_lt ev N _)
  · exact Nat.le_refl N

theorem cutLow_le_cutHigh (ev : SparseStream Input Output) (N c : Nat) :
    cutLow ev N c ≤ cutHigh ev N c := by
  cases c with
  | zero => exact Nat.zero_le _
  | succ c' =>
    by_cases h1 : c' + 1 < (sparsePrefix ev N).length
    · have h0 : c' < (sparsePrefix ev N).length := Nat.lt_trans (Nat.lt_succ_self c') h1
      simp only [cutLow, cutHigh, dite_eq_left h0, dite_eq_left h1]
      exact stepOfIdx_strictMono ev N (i := ⟨c', h0⟩) (j := ⟨c' + 1, h1⟩) (Nat.lt_succ_self c')
    · by_cases h0 : c' < (sparsePrefix ev N).length
      · simp only [cutLow, cutHigh, dite_eq_left h0, dite_eq_right h1]
        exact stepOfIdx_lt ev N ⟨c', h0⟩
      · simp only [cutLow, cutHigh, dite_eq_right h0, dite_eq_right h1]
        exact Nat.le_refl N

theorem cutLow_le (ev : SparseStream Input Output) (N c : Nat) :
    cutLow ev N c ≤ N :=
  Nat.le_trans (cutLow_le_cutHigh ev N c) (cutHigh_le ev N c)

theorem cutLow_mono (ev : SparseStream Input Output) (N : Nat) {c₁ c₂ : Nat} (h : c₁ ≤ c₂) :
    cutLow ev N c₁ ≤ cutLow ev N c₂ := by
  cases c₁ with
  | zero => exact Nat.zero_le _
  | succ a =>
    cases c₂ with
    | zero => omega
    | succ b =>
      have hab : a ≤ b := Nat.le_of_succ_le_succ h
      by_cases hb : b < (sparsePrefix ev N).length
      · have ha : a < (sparsePrefix ev N).length := Nat.lt_of_le_of_lt hab hb
        simp only [cutLow, dite_eq_left ha, dite_eq_left hb]
        exact Nat.succ_le_succ ((stepOfIdx_le_iff ev N).mpr hab)
      · simp only [cutLow, dite_eq_right hb]
        exact cutLow_le ev N (a + 1)

theorem cutHigh_mono (ev : SparseStream Input Output) (N : Nat) {c₁ c₂ : Nat} (h : c₁ ≤ c₂) :
    cutHigh ev N c₁ ≤ cutHigh ev N c₂ := by
  by_cases h2 : c₂ < (sparsePrefix ev N).length
  · have h1 : c₁ < (sparsePrefix ev N).length := Nat.lt_of_le_of_lt h h2
    simp only [cutHigh, dite_eq_left h1, dite_eq_left h2]
    exact (stepOfIdx_le_iff ev N).mpr h
  · simp only [cutHigh, dite_eq_right h2]
    exact cutHigh_le ev N c₁

/-- Any ambient cut `t` chosen inside the physical window `[cutLow ev N c, cutHigh ev N c]`
of a valid history placement `(a, c)` lies inside `a`'s physical invoke–response window. -/
theorem physical_window_of_inWindow (ev : SparseStream Input Output) {N c t : Nat}
    {a : Chosen (sparsePrefix ev N)} (hw : InWindow (a, c))
    (ht : cutLow ev N c ≤ t ∧ t ≤ cutHigh ev N c) :
    stepOfIdx ev N a.invocation < t ∧
      match a.response with
      | some r => t ≤ stepOfIdx ev N r
      | none => t ≤ N := by
  constructor
  · have hlow : cutLow ev N a.lower ≤ t := Nat.le_trans (cutLow_mono ev N hw.1) ht.1
    simp only [Chosen.lower, cutLow, dite_eq_left a.invocation.isLt] at hlow
    exact hlow
  · cases hr : a.response with
    | none => exact Nat.le_trans ht.2 (cutHigh_le ev N c)
    | some r =>
      have hup : c ≤ r.val := by simpa [Chosen.upper, hr] using hw.2
      have hhigh : t ≤ cutHigh ev N r.val := Nat.le_trans ht.2 (cutHigh_mono ev N hup)
      simpa [cutHigh, dite_eq_left r.isLt] using hhigh

theorem cutLow_of_le (ev : SparseStream Input Output) {m n c : Nat} (h : m ≤ n)
    (hc : c ≤ (sparsePrefix ev m).length) :
    cutLow ev n c = cutLow ev m c := by
  cases c with
  | zero => rfl
  | succ c' =>
    have hm : c' < (sparsePrefix ev m).length := Nat.lt_of_succ_le hc
    have hn : c' < (sparsePrefix ev n).length :=
      Nat.lt_of_lt_of_le hm (sparsePrefix_length_mono ev h)
    simp only [cutLow, dite_eq_left hm, dite_eq_left hn]
    exact congrArg (· + 1) (stepOfIdx_of_le ev h ⟨c', hm⟩)

/-! ### 4. Sparse Deterministic Replay and Well-Formedness -/

/-- Replay ambient invocation indices in order against a sparse stream, recording
each invocation's ambient step index paired with its deterministic output. -/
def sparseReplayIndices (step : State → Input → Output × State)
    (ev : SparseStream Input Output) (state : State) : List Nat → List (Nat × Output) × State
  | [] => ([], state)
  | i :: rest =>
    match ev i with
    | none => sparseReplayIndices step ev state rest
    | some (.respond ..) => sparseReplayIndices step ev state rest
    | some (.invoke _ input) =>
      let (output, next) := step state input
      let (tail, final) := sparseReplayIndices step ev next rest
      ((i, output) :: tail, final)

/-- Deterministic sequential replay of all ambient blocks through physical cut `n`. -/
def sparseReplayThrough (step : State → Input → Output × State)
    (ev : SparseStream Input Output) (initial : State)
    (blocks : Nat → List Nat) (n : Nat) : List (Nat × Output) × State :=
  sparseReplayIndices step ev initial ((blockSchedule blocks n).map Prod.fst)

theorem sparseReplayIndices_append (step : State → Input → Output × State)
    (ev : SparseStream Input Output) (initial : State) (xs ys : List Nat) :
    sparseReplayIndices step ev initial (xs ++ ys) =
      let before := sparseReplayIndices step ev initial xs
      let after := sparseReplayIndices step ev before.2 ys
      (before.1 ++ after.1, after.2) := by
  induction xs generalizing initial with
  | nil => simp [sparseReplayIndices]
  | cons x xs ih =>
    cases hx : ev x with
    | none =>
      simp only [List.cons_append, sparseReplayIndices, hx]
      exact ih initial
    | some e =>
      cases e with
      | respond k o =>
        simp only [List.cons_append, sparseReplayIndices, hx]
        exact ih initial
      | invoke k inp =>
        simp only [List.cons_append, sparseReplayIndices, hx]
        rw [ih (step initial inp).2]

theorem blockSchedule_map_fst_succ (blocks : Nat → List Nat) (n : Nat) :
    (blockSchedule blocks (n + 1)).map Prod.fst =
      (blockSchedule blocks n).map Prod.fst ++ blocks (n + 1) := by
  simp only [blockSchedule, List.map_append, List.map_map]
  rw [show (blocks (n + 1)).map (Prod.fst ∘ fun i => (i, n + 1)) = blocks (n + 1)
    from List.map_id _]

theorem blockSchedule_prefix (blocks : Nat → List Nat) {m n : Nat} (h : m ≤ n) :
    ∃ rest, blockSchedule blocks n = blockSchedule blocks m ++ rest := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step k _ ih =>
    obtain ⟨rest, hr⟩ := ih
    exact ⟨rest ++ (blocks (k + 1)).map (fun i => (i, k + 1)), by
      simp [blockSchedule, hr, List.append_assoc]⟩

theorem sparseReplayThrough_succ (step : State → Input → Output × State)
    (ev : SparseStream Input Output) (initial : State)
    (blocks : Nat → List Nat) (n : Nat) :
    sparseReplayThrough step ev initial blocks (n + 1) =
      let before := sparseReplayThrough step ev initial blocks n
      let after := sparseReplayIndices step ev before.2 (blocks (n + 1))
      (before.1 ++ after.1, after.2) := by
  unfold sparseReplayThrough
  rw [blockSchedule_map_fst_succ]
  exact sparseReplayIndices_append step ev initial _ _

theorem sparseReplayThrough_prefix (step : State → Input → Output × State)
    (ev : SparseStream Input Output) (initial : State)
    (blocks : Nat → List Nat) {m n : Nat} (h : m ≤ n) :
    ∃ rest, (sparseReplayThrough step ev initial blocks n).1 =
      (sparseReplayThrough step ev initial blocks m).1 ++ rest := by
  obtain ⟨tail, htail⟩ := blockSchedule_prefix blocks h
  unfold sparseReplayThrough
  rw [htail, List.map_append, sparseReplayIndices_append]
  exact ⟨_, rfl⟩

theorem mem_fst_of_mem_sparseReplayIndices {step : State → Input → Output × State}
    {ev : SparseStream Input Output} {state : State} {xs : List Nat} {i : Nat} {out : Output}
    (h : (i, out) ∈ (sparseReplayIndices step ev state xs).1) : i ∈ xs := by
  induction xs generalizing state with
  | nil => simp [sparseReplayIndices] at h
  | cons x rest ih =>
    cases hx : ev x with
    | none =>
      simp only [sparseReplayIndices, hx] at h
      exact List.mem_cons_of_mem _ (ih h)
    | some e =>
      cases e with
      | respond k o =>
        simp only [sparseReplayIndices, hx] at h
        exact List.mem_cons_of_mem _ (ih h)
      | invoke k inp =>
        simp only [sparseReplayIndices, hx] at h
        rcases List.mem_cons.mp h with heq | htail
        · have hix : i = x := (Prod.mk.inj heq).1
          subst hix
          simp
        · exact List.mem_cons_of_mem _ (ih htail)

theorem exists_output_of_mem_sparseReplayIndices {step : State → Input → Output × State}
    {ev : SparseStream Input Output} {state : State} {xs : List Nat} {i : Nat}
    {key : Key} {inp : Input}
    (hmem : i ∈ xs) (hev : ev i = some (.invoke key inp)) :
    ∃ out, (i, out) ∈ (sparseReplayIndices step ev state xs).1 := by
  induction xs generalizing state with
  | nil => cases hmem
  | cons x rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [sparseReplayIndices, hev]
      exact ⟨(step state inp).1, by simp⟩
    · cases hx : ev x with
      | none =>
        simp only [sparseReplayIndices, hx]
        exact ih hrest
      | some e =>
        cases e with
        | respond k o =>
          simp only [sparseReplayIndices, hx]
          exact ih hrest
        | invoke k inp' =>
          simp only [sparseReplayIndices, hx]
          obtain ⟨out, hout⟩ := ih (state := (step state inp').2) hrest
          exact ⟨out, List.mem_cons_of_mem _ hout⟩

theorem sparseReplayIndices_unique_output {step : State → Input → Output × State}
    {ev : SparseStream Input Output} {state : State} {xs : List Nat}
    (hnodup : xs.Nodup) {i : Nat} {o₁ o₂ : Output}
    (h₁ : (i, o₁) ∈ (sparseReplayIndices step ev state xs).1)
    (h₂ : (i, o₂) ∈ (sparseReplayIndices step ev state xs).1) : o₁ = o₂ := by
  induction xs generalizing state with
  | nil => simp [sparseReplayIndices] at h₁
  | cons x rest ih =>
    obtain ⟨hxNotIn, hrestNodup⟩ := List.pairwise_cons.mp hnodup
    cases hx : ev x with
    | none =>
      simp only [sparseReplayIndices, hx] at h₁ h₂
      exact ih hrestNodup h₁ h₂
    | some e =>
      cases e with
      | respond k o =>
        simp only [sparseReplayIndices, hx] at h₁ h₂
        exact ih hrestNodup h₁ h₂
      | invoke k inp =>
        simp only [sparseReplayIndices, hx] at h₁ h₂
        rcases List.mem_cons.mp h₁ with heq₁ | h₁' <;>
        rcases List.mem_cons.mp h₂ with heq₂ | h₂'
        · exact (Prod.mk.inj heq₁).2.trans (Prod.mk.inj heq₂).2.symm
        · have hix : i = x := (Prod.mk.inj heq₁).1
          exact (hxNotIn i (mem_fst_of_mem_sparseReplayIndices h₂') hix.symm).elim
        · have hix : i = x := (Prod.mk.inj heq₂).1
          exact (hxNotIn i (mem_fst_of_mem_sparseReplayIndices h₁') hix.symm).elim
        · exact ih hrestNodup h₁' h₂'

theorem mem_sparseReplayIndices_of_append_left {step : State → Input → Output × State}
    {ev : SparseStream Input Output} {state : State} {xs ys : List Nat}
    (hnodup : (xs ++ ys).Nodup) {i : Nat} {out : Output} (hxs : i ∈ xs)
    (hmem : (i, out) ∈ (sparseReplayIndices step ev state (xs ++ ys)).1) :
    (i, out) ∈ (sparseReplayIndices step ev state xs).1 := by
  rw [sparseReplayIndices_append] at hmem
  rcases List.mem_append.mp hmem with hleft | hright
  · exact hleft
  · exact (not_mem_of_nodup_append hnodup hxs (mem_fst_of_mem_sparseReplayIndices hright)).elim

private theorem sparseReplay_matches
    {stepRel : State → Input → Output → State → Prop}
    {step : State → Input → Output × State}
    (det : ∀ s inp out s', stepRel s inp out s' → step s inp = (out, s'))
    {ev : SparseStream Input Output} {N : Nat}
    {state : State} {ops : List (Chosen (sparsePrefix ev N))}
    (valid : ∀ a ∈ ops, a.Valid)
    (replay : Replay stepRel state ops) :
    (sparseReplayIndices step ev state (ops.map fun a => stepOfIdx ev N a.invocation)).1 =
      ops.map (fun a => (stepOfIdx ev N a.invocation, a.output)) := by
  induction ops generalizing state with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨next, hs, hr⟩ := replay
    have hv := (valid a (by simp)).1
    have hev : ev (stepOfIdx ev N a.invocation) = some (.invoke a.key a.input) := by
      rw [ev_stepOfIdx ev N, hv]
    simp only [List.map_cons, sparseReplayIndices, hev, det state a.input a.output next hs]
    have ht := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb)) hr
    exact congrArg ((stepOfIdx ev N a.invocation, a.output) :: ·) ht

/-- Well-formedness stated directly on ambient indices of a sparse stream. -/
def SparseWellFormed (ev : SparseStream Input Output) : Prop :=
  (∀ i j e₁ e₂, ev i = some e₁ → ev j = some e₂ →
    e₁.key = e₂.key → e₁.isInvocation = e₂.isInvocation → i = j) ∧
  (∀ r e, ev r = some e → e.isInvocation = false →
    ∃ i e', i < r ∧ ev i = some e' ∧ e'.key = e.key ∧ e'.isInvocation = true) ∧
  (∀ i j e₁ e₂, i < j → ev i = some e₁ → ev j = some e₂ →
    e₁.isInvocation = true → e₂.isInvocation = true →
    e₁.key.process = e₂.key.process →
    ∃ r er, i < r ∧ r < j ∧ ev r = some er ∧ er.key = e₁.key ∧ er.isInvocation = false)

theorem sparseWellFormed_of_prefixes {ev : SparseStream Input Output}
    (wf : ∀ N, WellFormed (sparsePrefix ev N)) : SparseWellFormed ev := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j e₁ e₂ hi hj hk ht
    let N := max i j + 1
    obtain ⟨a, haStep, haGet⟩ := exists_idx_of_ev ev (N := N)
      (Nat.lt_succ_of_le (Nat.le_max_left i j)) hi
    obtain ⟨b, hbStep, hbGet⟩ := exists_idx_of_ev ev (N := N)
      (Nat.lt_succ_of_le (Nat.le_max_right i j)) hj
    have hEq : a = b := (wf N).1 a b (by simpa only [haGet, hbGet] using hk)
      (by simpa only [haGet, hbGet] using ht)
    exact haStep.symm.trans ((congrArg (stepOfIdx ev N) hEq).trans hbStep)
  · intro r e hr hresp
    obtain ⟨b, hbStep, hbGet⟩ := exists_idx_of_ev ev (Nat.lt_succ_self r) hr
    obtain ⟨a, hab, hk, hinv⟩ := (wf (r + 1)).2.1 b (by rw [hbGet]; exact hresp)
    refine ⟨stepOfIdx ev (r + 1) a, (sparsePrefix ev (r + 1)).get a, ?_, ev_stepOfIdx ev (r + 1) a,
      ?_, hinv⟩
    · exact lt_of_lt_of_eq (stepOfIdx_strictMono ev (r + 1) hab) hbStep
    · rw [← hbGet]; exact hk
  · intro i j e₁ e₂ hij hi hj hinv₁ hinv₂ hproc
    obtain ⟨a, haStep, haGet⟩ := exists_idx_of_ev ev (Nat.lt_succ_of_lt hij) hi
    obtain ⟨b, hbStep, hbGet⟩ := exists_idx_of_ev ev (Nat.lt_succ_self j) hj
    have hab : a < b := (stepOfIdx_lt_iff ev (j + 1)).mp (by simpa only [haStep, hbStep] using hij)
    obtain ⟨c, hac, hcb, hobs⟩ := (wf (j + 1)).2.2 a b
      ⟨hab, by rw [haGet]; exact hinv₁, by rw [hbGet]; exact hinv₂,
        by rw [haGet, hbGet]; exact hproc⟩
    refine ⟨stepOfIdx ev (j + 1) c, (sparsePrefix ev (j + 1)).get c, ?_, ?_,
      ev_stepOfIdx ev (j + 1) c, ?_, hobs.2⟩
    · exact lt_of_eq_of_lt haStep.symm (stepOfIdx_strictMono ev (j + 1) hac)
    · exact lt_of_lt_of_eq (stepOfIdx_strictMono ev (j + 1) hcb) hbStep
    · rw [← haGet]; exact hobs.1

/-! ### 5. Ambient-Time Compactness via `AtomicHistorySafety.exists_blockSchedule_of_prefixes` -/

/-- Valid finite ambient-time placement schedule through physical cut `N`,
optionally constrained by a pointwise placement predicate `allowed : Nat × Nat → Prop`.
Every entry `(i, c) ∈ xs` is an actual invocation at step `i` placed at ambient cut
`c` with `i < c ≤ N`. Every observed response at `r < N` must be scheduled at some
`c ≤ r` with matching deterministic replay output. Pending calls may either appear
with their replay-determined result or be omitted. -/
def AmbientNode (step : State → Input → Output × State) (initial : State)
    (ev : SparseStream Input Output) (allowed : Nat × Nat → Prop)
    (N : Nat) (xs : List (Nat × Nat)) : Prop :=
  (∀ p ∈ xs, p.1 < p.2 ∧ p.2 ≤ N ∧ allowed p ∧
    ∃ key input, ev p.1 = some (.invoke key input)) ∧
  (xs.map Prod.fst).Nodup ∧
  xs.Pairwise (fun a b => a.2 ≤ b.2) ∧
  (∀ r key output, r < N → ev r = some (.respond key output) →
    ∃ i c input, (i, c) ∈ xs ∧ c ≤ r ∧
      ev i = some (.invoke key input) ∧
      (i, output) ∈ (sparseReplayIndices step ev initial (xs.map Prod.fst)).1)

theorem ambientNode_scheduleThrough {step : State → Input → Output × State} {initial : State}
    {ev : SparseStream Input Output} {allowed : Nat × Nat → Prop}
    {m n : Nat} {xs : List (Nat × Nat)} (hmn : m ≤ n)
    (hn : AmbientNode step initial ev allowed n xs) :
    AmbientNode step initial ev allowed m (scheduleThrough m xs) := by
  have hsub := scheduleThrough_sublist m xs
  have hxsNodup : xs.Nodup := nodup_of_map Prod.fst hn.2.1
  obtain ⟨rest, hsplit⟩ := prefix_of_sublist_monotone hsub
    (fun _ => mem_scheduleThrough) hxsNodup hn.2.2.1
  refine ⟨?_, ?_, hn.2.2.1.sublist hsub, ?_⟩
  · intro p hp
    obtain ⟨hpXs, hpLe⟩ := mem_scheduleThrough.mp hp
    obtain ⟨hlt, _, hall, hinv⟩ := hn.1 p hpXs
    exact ⟨hlt, hpLe, hall, hinv⟩
  · exact hn.2.1.sublist (hsub.map Prod.fst)
  · intro r key output hrm hrEv
    obtain ⟨i, c, inp, hic, hcr, hiEv, hrep⟩ :=
      hn.2.2.2 r key output (Nat.lt_of_lt_of_le hrm hmn) hrEv
    have hcm : c ≤ m := Nat.le_of_lt (Nat.lt_of_le_of_lt hcr hrm)
    have hicMem : (i, c) ∈ scheduleThrough m xs := mem_scheduleThrough.mpr ⟨hic, hcm⟩
    have hiMem : i ∈ (scheduleThrough m xs).map Prod.fst :=
      List.mem_map.mpr ⟨(i, c), hicMem, rfl⟩
    have hnodupApp : ((scheduleThrough m xs).map Prod.fst ++ rest.map Prod.fst).Nodup := by
      have h := hn.2.1
      rw [hsplit, List.map_append] at h
      exact h
    rw [hsplit, List.map_append] at hrep
    exact ⟨i, c, inp, hicMem, hcr, hiEv,
      mem_sparseReplayIndices_of_append_left hnodupApp hiMem hrep⟩

/-- Lift a finite history `IntervalWitness` into ambient physical time using any
monotone cut selector `sel` staying inside `[cutLow ev N c, cutHigh ev N c]`. -/
def ambientPlacementWith (ev : SparseStream Input Output) (N : Nat) (sel : Nat → Nat)
    (points : List (Placed (sparsePrefix ev N))) : List (Nat × Nat) :=
  points.map (fun p => (stepOfIdx ev N p.1.invocation, sel p.2))

/-- Canonical earliest-in-window ambient lift using `cutLow`. -/
def ambientPlacement (ev : SparseStream Input Output) (N : Nat)
    (points : List (Placed (sparsePrefix ev N))) : List (Nat × Nat) :=
  ambientPlacementWith ev N (cutLow ev N) points

theorem ambientNode_of_intervalWitness_with
    {stepRel : State → Input → Output → State → Prop}
    {step : State → Input → Output × State}
    (det : ∀ s inp out s', stepRel s inp out s' → step s inp = (out, s'))
    {initial : State} {ev : SparseStream Input Output} {allowed : Nat × Nat → Prop}
    {N : Nat} {sel : Nat → Nat}
    (selWin : ∀ c ≤ (sparsePrefix ev N).length, cutLow ev N c ≤ sel c ∧ sel c ≤ cutHigh ev N c)
    (selMono : ∀ c₁ c₂, c₁ ≤ c₂ → sel c₁ ≤ sel c₂)
    {points : List (Placed (sparsePrefix ev N))}
    (witness : IntervalWitness stepRel initial (sparsePrefix ev N) points)
    (hallow : ∀ p ∈ points, allowed (stepOfIdx ev N p.1.invocation, sel p.2)) :
    AmbientNode step initial ev allowed N (ambientPlacementWith ev N sel points) := by
  have hmapFst : (ambientPlacementWith ev N sel points).map Prod.fst =
      (points.map Prod.fst).map (fun a => stepOfIdx ev N a.invocation) := by
    simp [ambientPlacementWith, List.map_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hw := witness.2.2.1 p hp
    have hupperLe : p.1.upper ≤ (sparsePrefix ev N).length := by
      cases hr : p.1.response with
      | none => simp [Chosen.upper, hr]
      | some r => simp [Chosen.upper, hr]
    have hpLe : p.2 ≤ (sparsePrefix ev N).length := Nat.le_trans hw.2 hupperLe
    have hphys := physical_window_of_inWindow ev hw (selWin p.2 hpLe)
    have hv := (witness.1.2.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)).1
    refine ⟨hphys.1, Nat.le_trans (selWin p.2 hpLe).2 (cutHigh_le ev N p.2), hallow p hp,
      p.1.key, p.1.input, ?_⟩
    rw [ev_stepOfIdx ev N, hv]
  · rw [hmapFst]
    have hinvNodup : ((points.map Prod.fst).map Chosen.invocation).Nodup := witness.1.2.2.1
    rw [show ((points.map Prod.fst).map fun a => stepOfIdx ev N a.invocation) =
        ((points.map Prod.fst).map Chosen.invocation).map (stepOfIdx ev N) by
      simp [List.map_map]]
    exact nodup_map_of_inj (fun _ _ h => stepOfIdx_injective ev N h) hinvNodup
  · unfold ambientPlacementWith
    exact List.pairwise_map.mpr (witness.2.2.2.imp fun h => selMono _ _ h)
  · intro r key output hrN hrEv
    obtain ⟨ri, hriStep, hriGet⟩ := exists_idx_of_ev ev hrN hrEv
    have hcov := witness.1.2.2.2 ri (by rw [hriGet]; rfl)
    obtain ⟨a, haMem, haResp⟩ := List.mem_map.mp hcov
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp haMem
    have hvalid := witness.1.2.1 p.1 haMem
    have hinvGet := hvalid.1
    have hrespValid := hvalid.2
    rw [haResp] at hrespValid
    have hkeyOut := Event.respond.inj (hrespValid.2.symm.trans hriGet)
    have hw := witness.2.2.1 p hp
    have hpLe : p.2 ≤ (sparsePrefix ev N).length := by
      have hup : p.2 ≤ ri.val := by simpa [Chosen.upper, haResp] using hw.2
      exact Nat.le_trans hup (Nat.le_of_lt ri.isLt)
    have hphys := physical_window_of_inWindow ev hw (selWin p.2 hpLe)
    have hcutLe : sel p.2 ≤ r := by
      have htmp := hphys.2
      exact hriStep ▸ (show sel p.2 ≤ stepOfIdx ev N ri by simpa only [haResp] using htmp)
    refine ⟨stepOfIdx ev N p.1.invocation, sel p.2, p.1.input,
      List.mem_map.mpr ⟨p, hp, rfl⟩, hcutLe, ?_, ?_⟩
    · rw [ev_stepOfIdx ev N, hinvGet, hkeyOut.1]
    · rw [hmapFst, sparseReplay_matches det witness.1.2.1 witness.2.1, ← hkeyOut.2]
      exact List.mem_map.mpr ⟨p.1, haMem, rfl⟩

theorem ambientNode_of_intervalWitness
    {stepRel : State → Input → Output → State → Prop}
    {step : State → Input → Output × State}
    (det : ∀ s inp out s', stepRel s inp out s' → step s inp = (out, s'))
    {initial : State} {ev : SparseStream Input Output} {N : Nat}
    {points : List (Placed (sparsePrefix ev N))}
    (witness : IntervalWitness stepRel initial (sparsePrefix ev N) points) :
    AmbientNode step initial ev (fun _ => True) N (ambientPlacement ev N points) :=
  ambientNode_of_intervalWitness_with det
    (fun c _ => ⟨Nat.le_refl _, cutLow_le_cutHigh ev N c⟩)
    (fun _ _ h => cutLow_mono ev N h)
    witness (fun _ _ => trivial)

/-- Coherent ambient-time infinite interval witness for a sparse event stream.
`blocks k` lists the actual invocation step indices linearized at ambient cut `k`,
in replay order. Completed responses match replay at their response step; already-effective
pending invocations appear in a unique block with a uniquely determined coherent output. -/
structure AmbientInfiniteWitness (step : State → Input → Output × State)
    (initial : State) (ev : SparseStream Input Output) where
  wellFormed : SparseWellFormed ev
  blocks : Nat → List Nat
  blocksZero : ∀ i, i ∈ blocks 0 → False
  invocation : ∀ k i, i ∈ blocks k → i < k ∧ ∃ key input, ev i = some (.invoke key input)
  distinct : ∀ N, ((blockSchedule blocks N).map Prod.fst).Nodup
  response : ∀ r key output, ev r = some (.respond key output) →
    ∃ i c input, (i, c) ∈ blockSchedule blocks r ∧
      ev i = some (.invoke key input) ∧
      (i, output) ∈ (sparseReplayThrough step ev initial blocks r).1

theorem mem_blockSchedule_of_mem_blocks {blocks : Nat → List Nat} {k i : Nat}
    (hk : 0 < k) (hi : i ∈ blocks k) :
    (i, k) ∈ blockSchedule blocks k := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k' =>
    simp only [blockSchedule, List.mem_append, List.mem_map]
    exact Or.inr ⟨i, hi, rfl⟩

theorem mem_blocks_of_mem_blockSchedule {blocks : Nat → List Nat} {N i k : Nat}
    (h : (i, k) ∈ blockSchedule blocks N) : k ≤ N ∧ i ∈ blocks k := by
  induction N with
  | zero => simp [blockSchedule] at h
  | succ n ih =>
    simp only [blockSchedule, List.mem_append, List.mem_map] at h
    rcases h with hpre | ⟨j, hj, heq⟩
    · obtain ⟨hle, hmem⟩ := ih hpre
      exact ⟨Nat.le_succ_of_le hle, hmem⟩
    · cases heq
      exact ⟨Nat.le_refl _, hj⟩

/-- Compactness theorem: if every finite ambient prefix `N` admits a valid `AmbientNode`
respecting a pointwise predicate `allowed`, then `AtomicHistorySafety.exists_blockSchedule_of_prefixes`
produces a single coherent `AmbientInfiniteWitness` satisfying `allowed` at every block entry. -/
theorem ambientInfiniteWitness_of_allowed_nodes
    {step : State → Input → Output × State} {initial : State}
    {ev : SparseStream Input Output} {allowed : Nat × Nat → Prop}
    (wf : SparseWellFormed ev)
    (existsNode : ∀ N, ∃ xs, AmbientNode step initial ev allowed N xs) :
    ∃ w : AmbientInfiniteWitness step initial ev,
      (∀ N, AmbientNode step initial ev allowed N (blockSchedule w.blocks N)) ∧
      (∀ k i, i ∈ w.blocks k → allowed (i, k)) := by
  obtain ⟨blocks, hzero, hnodes⟩ := exists_blockSchedule_of_prefixes
    (node := AmbientNode step initial ev allowed)
    (fun hmn hn => ambientNode_scheduleThrough hmn hn)
    (fun hn p hp => ⟨(hn.1 p hp).1, (hn.1 p hp).2.1⟩)
    (fun hn => hn.2.1)
    (fun hn => hn.2.2.1)
    existsNode
  have hinv : ∀ k i, i ∈ blocks k →
      i < k ∧ allowed (i, k) ∧ ∃ key input, ev i = some (.invoke key input) := by
    intro k i hi
    have hkPos : 0 < k := by
      cases k with
      | zero => exact (hzero i hi).elim
      | succ _ => exact Nat.succ_pos _
    have hmem : (i, k) ∈ blockSchedule blocks k := mem_blockSchedule_of_mem_blocks hkPos hi
    obtain ⟨hlt, _, hall, hinvEv⟩ := (hnodes k).1 (i, k) hmem
    exact ⟨hlt, hall, hinvEv⟩
  let w : AmbientInfiniteWitness step initial ev :=
    { wellFormed := wf
      blocks := blocks
      blocksZero := hzero
      invocation := fun k i hi => ⟨(hinv k i hi).1, (hinv k i hi).2.2⟩
      distinct := fun N => (hnodes N).2.1
      response := by
        intro r key output hrEv
        obtain ⟨i, c, inp, hic, hcr, hiEv, hrep⟩ :=
          (hnodes (r + 1)).2.2.2 r key output (Nat.lt_succ_self r) hrEv
        have hicR : (i, c) ∈ blockSchedule blocks r := by
          rw [← scheduleThrough_blockSchedule blocks (Nat.le_succ r)]
          exact mem_scheduleThrough.mpr ⟨hic, hcr⟩
        have hiR : i ∈ (blockSchedule blocks r).map Prod.fst :=
          List.mem_map.mpr ⟨(i, c), hicR, rfl⟩
        have hnodup : ((blockSchedule blocks r).map Prod.fst ++ blocks (r + 1)).Nodup := by
          rw [← blockSchedule_map_fst_succ]
          exact (hnodes (r + 1)).2.1
        unfold sparseReplayThrough
        rw [blockSchedule_map_fst_succ] at hrep
        exact ⟨i, c, inp, hicR, hiEv,
          mem_sparseReplayIndices_of_append_left hnodup hiR hrep⟩ }
  exact ⟨w, hnodes, fun k i hi => (hinv k i hi).2.1⟩

/-- Direct lift from finite-prefix `IntervalWitness` (such as `abd_swmr_crash_prefix_interval`)
to a coherent ambient-time `AmbientInfiniteWitness`. -/
theorem ambientInfiniteWitness_of_prefixes
    {stepRel : State → Input → Output → State → Prop}
    {step : State → Input → Output × State}
    (det : ∀ s inp out s', stepRel s inp out s' → step s inp = (out, s'))
    {initial : State} {ev : SparseStream Input Output}
    (prefixes : ∀ N, ∃ points : List (Placed (sparsePrefix ev N)),
      IntervalWitness stepRel initial (sparsePrefix ev N) points) :
    Nonempty (AmbientInfiniteWitness step initial ev) := by
  have wf : SparseWellFormed ev := sparseWellFormed_of_prefixes fun N => by
    obtain ⟨_, hw⟩ := prefixes N
    exact hw.1.1
  obtain ⟨w, _, _⟩ := ambientInfiniteWitness_of_allowed_nodes (allowed := fun _ => True) wf fun N => by
    obtain ⟨points, hw⟩ := prefixes N
    exact ⟨ambientPlacement ev N points, ambientNode_of_intervalWitness det hw⟩
  exact ⟨w⟩

theorem AmbientInfiniteWitness.unique_cut
    {step : State → Input → Output × State} {initial : State} {ev : SparseStream Input Output}
    (w : AmbientInfiniteWitness step initial ev) {i k₁ k₂ : Nat}
    (h₁ : i ∈ w.blocks k₁) (h₂ : i ∈ w.blocks k₂) : k₁ = k₂ := by
  have hk₁Pos : 0 < k₁ := by
    cases k₁ with
    | zero => exact (w.blocksZero i h₁).elim
    | succ _ => exact Nat.succ_pos _
  have hk₂Pos : 0 < k₂ := by
    cases k₂ with
    | zero => exact (w.blocksZero i h₂).elim
    | succ _ => exact Nat.succ_pos _
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · cases k₂ with
    | zero => exact (Nat.lt_irrefl 0 hk₂Pos).elim
    | succ m =>
      have hle : k₁ ≤ m := Nat.le_of_lt_succ hlt
      obtain ⟨rest, hpre⟩ := blockSchedule_prefix w.blocks hle
      have hiM : i ∈ (blockSchedule w.blocks m).map Prod.fst := by
        rw [hpre]
        exact List.mem_map.mpr ⟨(i, k₁),
          List.mem_append.mpr (Or.inl (mem_blockSchedule_of_mem_blocks hk₁Pos h₁)), rfl⟩
      have hnodup : ((blockSchedule w.blocks m).map Prod.fst ++ w.blocks (m + 1)).Nodup := by
        rw [← blockSchedule_map_fst_succ]
        exact w.distinct (m + 1)
      exact (not_mem_of_nodup_append hnodup hiM h₂).elim
  · exact heq
  · cases k₁ with
    | zero => exact (Nat.lt_irrefl 0 hk₁Pos).elim
    | succ m =>
      have hle : k₂ ≤ m := Nat.le_of_lt_succ hgt
      obtain ⟨rest, hpre⟩ := blockSchedule_prefix w.blocks hle
      have hiM : i ∈ (blockSchedule w.blocks m).map Prod.fst := by
        rw [hpre]
        exact List.mem_map.mpr ⟨(i, k₂),
          List.mem_append.mpr (Or.inl (mem_blockSchedule_of_mem_blocks hk₂Pos h₂)), rfl⟩
      have hnodup : ((blockSchedule w.blocks m).map Prod.fst ++ w.blocks (m + 1)).Nodup := by
        rw [← blockSchedule_map_fst_succ]
        exact w.distinct (m + 1)
      exact (not_mem_of_nodup_append hnodup hiM h₁).elim

/-- If a scheduled invocation `i ∈ w.blocks c` receives a matching response at step `r`,
then its ambient cut satisfies `c ≤ r` and its replay output equals the observed response. -/
theorem AmbientInfiniteWitness.scheduled_response_agreement
    {step : State → Input → Output × State} {initial : State} {ev : SparseStream Input Output}
    (w : AmbientInfiniteWitness step initial ev) {c i r : Nat} {key : Key}
    {input : Input} {outReplay outObs : Output}
    (hi : i ∈ w.blocks c)
    (hiEv : ev i = some (.invoke key input))
    (hrep : (i, outReplay) ∈ (sparseReplayThrough step ev initial w.blocks c).1)
    (hrEv : ev r = some (.respond key outObs)) :
    c ≤ r ∧ outObs = outReplay := by
  obtain ⟨i', c', inp', hic', hi'Ev, hrRep⟩ := w.response r key outObs hrEv
  have hiEq : i' = i := w.wellFormed.1 i' i _ _ hi'Ev hiEv rfl rfl
  subst i'
  obtain ⟨hc'r, hiInC'⟩ := mem_blocks_of_mem_blockSchedule hic'
  have hcEq : c = c' := w.unique_cut hi hiInC'
  subst c'
  obtain ⟨rest, hpre⟩ := sparseReplayThrough_prefix step ev initial w.blocks hc'r
  have hrepR : (i, outReplay) ∈ (sparseReplayThrough step ev initial w.blocks r).1 := by
    rw [hpre]
    exact List.mem_append.mpr (Or.inl hrep)
  exact ⟨hc'r, sparseReplayIndices_unique_output (w.distinct r) hrRep hrepR⟩

end DistributedAlgorithms.SharedMemory.SparseAmbientHistory

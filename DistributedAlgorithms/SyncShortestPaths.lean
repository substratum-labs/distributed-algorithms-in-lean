import DistributedAlgorithms.Synchronous
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Synchronous Single-Source Shortest Paths (Bellman–Ford)

Exact synchronous one-source Bellman–Ford over a finite reliable directed graph on `Fin n`
with nonnegative real edge weights `w : Fin n → Fin n → ℝ`, using the common
`Synchronous.Protocol` / `Synchronous.run` execution model.

* Distances are represented in `Option ℝ` (`some d` for finite estimate, `none` for `+∞`).
* `Message` is `Option ℝ`; the outer `Option` in `Protocol.send` / `Synchronous.delivery`
  distinguishes physical delivery (including sending `+∞`, i.e., `some none`) from silence
  (`none`).
* Each node maintains a local round counter `round`, sends its current estimate on every
  outgoing edge while `round < n - 1`, relaxes incoming estimates keeping its prior parent
  on ties and choosing the first minimizer in `Fin n` order on strict improvements, and
  freezes completely once `round = n - 1`.
-/

namespace DistributedAlgorithms.SyncShortestPaths

/-! ## Extended real order on `Option ℝ` (`none = +∞`) -/

/-- Extended real ordering `a ≤ b` on `Option ℝ` where `none` represents `+∞`. -/
def optLe : Option ℝ → Option ℝ → Prop
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

/-- Strict extended real ordering `a < b` on `Option ℝ` where `none` represents `+∞`. -/
def optLt : Option ℝ → Option ℝ → Prop
  | none, _ => False
  | some _, none => True
  | some x, some y => x < y

theorem optLe_refl (a : Option ℝ) : optLe a a := by
  cases a with
  | none => trivial
  | some x => exact le_refl x

theorem optLe_trans {a b c : Option ℝ} (h1 : optLe a b) (h2 : optLe b c) : optLe a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe] at h1 h2 ⊢
  exact le_trans h1 h2

theorem optLe_antisymm {a b : Option ℝ} (h1 : optLe a b) (h2 : optLe b a) : a = b := by
  cases a <;> cases b <;> simp [optLe] at h1 h2 ⊢
  exact le_antisymm h1 h2

theorem optLe_of_optLt {a b : Option ℝ} (h : optLt a b) : optLe a b := by
  cases a <;> cases b <;> simp [optLe, optLt] at h ⊢
  exact le_of_lt h

theorem optLt_irrefl (a : Option ℝ) : ¬ optLt a a := by
  cases a <;> simp [optLt]

theorem optLt_of_optLt_of_optLe {a b c : Option ℝ} (h1 : optLt a b) (h2 : optLe b c) :
    optLt a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe, optLt] at h1 h2 ⊢
  exact lt_of_lt_of_le h1 h2

theorem optLt_of_optLe_of_optLt {a b c : Option ℝ} (h1 : optLe a b) (h2 : optLt b c) :
    optLt a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe, optLt] at h1 h2 ⊢
  exact lt_of_le_of_lt h1 h2

theorem optLt_trans {a b c : Option ℝ} (h1 : optLt a b) (h2 : optLt b c) : optLt a c :=
  optLt_of_optLt_of_optLe h1 (optLe_of_optLt h2)

theorem not_optLt_iff_optLe (a b : Option ℝ) : ¬ optLt a b ↔ optLe b a := by
  cases a <;> cases b <;> simp [optLe, optLt, not_lt]

/-- Classical boolean strict comparison on `ℝ`, isolated so `Bool`/`Nat` decidability stays standard. -/
noncomputable def ltReal (x y : ℝ) : Bool :=
  match Classical.propDecidable (x < y) with
  | isTrue _ => true
  | isFalse _ => false

theorem ltReal_eq_true {x y : ℝ} : ltReal x y = true ↔ x < y := by
  unfold ltReal
  cases Classical.propDecidable (x < y) with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hf => Bool.noConfusion hf, fun hx => False.elim (h hx)⟩

theorem ltReal_eq_false {x y : ℝ} : ltReal x y = false ↔ y ≤ x := by
  unfold ltReal
  cases Classical.propDecidable (x < y) with
  | isTrue h => exact ⟨fun hf => Bool.noConfusion hf, fun hy => False.elim (by linarith)⟩
  | isFalse h =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases lt_or_ge x y with hlt | hge
    · exact False.elim (h hlt)
    · exact hge

theorem ltReal_of_lt {x y : ℝ} (h : x < y) : ltReal x y = true :=
  ltReal_eq_true.mpr h

theorem ltReal_of_le {x y : ℝ} (h : y ≤ x) : ltReal x y = false :=
  ltReal_eq_false.mpr h

/-! ## Protocol definition and local relaxation -/

/-- Local node state for synchronous Bellman–Ford. -/
structure State (n : Nat) where
  dist : Option ℝ
  parent : Option (Fin n)
  round : Nat

/-- Candidate finite distance offered to `v` by incoming message from `u`. -/
noncomputable def candidateDist {n : Nat} (w : Fin n → Fin n → ℝ) (v : Fin n)
    (inbox : Fin n → Option (Option ℝ)) (u : Fin n) : Option ℝ :=
  match inbox u with
  | some (some d) => some (d + w u v)
  | _ => none

/-- Strict-improvement selection step: updates distance and parent iff `cand` is strictly lower. -/
noncomputable def chooseBetter {n : Nat}
    (acc : Option ℝ × Option (Fin n)) (u : Fin n) (cand : Option ℝ) :
    Option ℝ × Option (Fin n) :=
  match acc.1, cand with
  | _, none => acc
  | none, some d => (some d, some u)
  | some cur, some d => if ltReal d cur then (some d, some u) else acc

/-- Local Bellman–Ford relaxation over all senders in `Fin n` order. -/
noncomputable def relax {n : Nat} (w : Fin n → Fin n → ℝ) (v : Fin n)
    (initDist : Option ℝ) (initParent : Option (Fin n))
    (inbox : Fin n → Option (Option ℝ)) : Option ℝ × Option (Fin n) :=
  (List.finRange n).foldl (fun acc u => chooseBetter acc u (candidateDist w v inbox u))
    (initDist, initParent)

/-- Exact synchronous single-source Bellman–Ford protocol with local freeze at `n - 1`. -/
noncomputable def protocol {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) :
    Synchronous.Protocol n Unit (State n) (Option ℝ) where
  edge := edge
  init := fun v _ =>
    { dist := if v = root then some 0 else none
      parent := none
      round := 0 }
  send := fun _ s _ =>
    if s.round < n - 1 then some s.dist else none
  update := fun v s inbox =>
    if s.round < n - 1 then
      let best := relax w v s.dist s.parent inbox
      { dist := best.1, parent := best.2, round := s.round + 1 }
    else
      s

/-- State of node `v` after `t` synchronous rounds. -/
noncomputable def stateAt {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (t : Nat) (v : Fin n) : State n :=
  Synchronous.run (protocol edge w root) (fun _ => ()) t v

/-- Delivered inbox of node `v` during round `t`. -/
noncomputable def inboxAt {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (t : Nat) (v : Fin n) :
    Fin n → Option (Option ℝ) :=
  fun u => Synchronous.delivery (protocol edge w root)
    (Synchronous.run (protocol edge w root) (fun _ => ()) t) u v

/-- All ordered node pairs, matching `Synchronous.roundMessages`. -/
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

/-- Exact number of directed edges `u → v` in the graph. -/
def directedEdgeCount {n : Nat} (edge : Fin n → Fin n → Bool) : Nat :=
  Synchronous.occupied (allPairs n) (fun uv => edge uv.1 uv.2)

/-! ## Selection and fold lemmas -/

theorem chooseBetter_none {n : Nat} (acc : Option ℝ × Option (Fin n)) (u : Fin n) :
    chooseBetter acc u none = acc := by
  rcases acc with ⟨d, p⟩
  cases d <;> rfl

theorem chooseBetter_none_some {n : Nat} (p : Option (Fin n)) (u : Fin n) (c : ℝ) :
    chooseBetter (none, p) u (some c) = (some c, some u) := rfl

theorem chooseBetter_some_some_of_lt {n : Nat} (cur c : ℝ) (p : Option (Fin n))
    (u : Fin n) (h : c < cur) :
    chooseBetter (some cur, p) u (some c) = (some c, some u) := by
  unfold chooseBetter
  simp [ltReal_of_lt h]

theorem chooseBetter_some_some_of_le {n : Nat} (cur c : ℝ) (p : Option (Fin n))
    (u : Fin n) (h : cur ≤ c) :
    chooseBetter (some cur, p) u (some c) = (some cur, p) := by
  unfold chooseBetter
  simp [ltReal_of_le h]

theorem chooseBetter_le_left {n : Nat} (acc : Option ℝ × Option (Fin n))
    (u : Fin n) (cand : Option ℝ) :
    optLe (chooseBetter acc u cand).1 acc.1 := by
  rcases acc with ⟨d, p⟩
  cases d with
  | none => trivial
  | some cur =>
    cases cand with
    | none => simp [chooseBetter, optLe]
    | some c =>
      unfold chooseBetter
      cases h : ltReal c cur
      · simp [h, optLe]
      · have hlt : c < cur := ltReal_eq_true.mp h
        simp [h, optLe, le_of_lt hlt]

theorem chooseBetter_le_right {n : Nat} (acc : Option ℝ × Option (Fin n))
    (u : Fin n) (cand : Option ℝ) :
    optLe (chooseBetter acc u cand).1 cand := by
  rcases acc with ⟨d, p⟩
  cases d with
  | none =>
    cases cand <;> simp [chooseBetter, optLe]
  | some cur =>
    cases cand with
    | none => trivial
    | some c =>
      unfold chooseBetter
      cases h : ltReal c cur
      · have hle : cur ≤ c := ltReal_eq_false.mp h
        simp [h, optLe, hle]
      · simp [h, optLe]

theorem chooseBetter_cases {n : Nat} (acc : Option ℝ × Option (Fin n))
    (u : Fin n) (cand : Option ℝ) :
    chooseBetter acc u cand = acc ∨
    (optLt (chooseBetter acc u cand).1 acc.1 ∧
      (chooseBetter acc u cand).2 = some u ∧
      cand = (chooseBetter acc u cand).1) := by
  rcases acc with ⟨d, p⟩
  cases d with
  | none =>
    cases cand with
    | none => exact Or.inl rfl
    | some c => exact Or.inr ⟨trivial, rfl, rfl⟩
  | some cur =>
    cases cand with
    | none => exact Or.inl rfl
    | some c =>
      unfold chooseBetter
      cases h : ltReal c cur
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨by simp [h, optLt, ltReal_eq_true.mp h], by simp [h], by simp [h]⟩

theorem foldl_chooseBetter_le_init {n : Nat} (f : Fin n → Option ℝ)
    (xs : List (Fin n)) (init : Option ℝ × Option (Fin n)) :
    optLe (xs.foldl (fun acc u => chooseBetter acc u (f u)) init).1 init.1 := by
  induction xs generalizing init with
  | nil => exact optLe_refl init.1
  | cons x tl ih =>
    exact optLe_trans (ih (chooseBetter init x (f x))) (chooseBetter_le_left init x (f x))

theorem foldl_chooseBetter_le_mem {n : Nat} (f : Fin n → Option ℝ)
    (xs : List (Fin n)) (init : Option ℝ × Option (Fin n))
    {u : Fin n} (hu : u ∈ xs) :
    optLe (xs.foldl (fun acc x => chooseBetter acc x (f x)) init).1 (f u) := by
  induction xs generalizing init with
  | nil => cases hu
  | cons x tl ih =>
    rcases List.mem_cons.mp hu with rfl | htl
    · exact optLe_trans (foldl_chooseBetter_le_init f tl _) (chooseBetter_le_right init u (f u))
    · exact ih (chooseBetter init x (f x)) htl

theorem foldl_chooseBetter_cases {n : Nat} (f : Fin n → Option ℝ)
    (xs : List (Fin n)) (init : Option ℝ × Option (Fin n)) :
    xs.foldl (fun acc u => chooseBetter acc u (f u)) init = init ∨
    (optLt (xs.foldl (fun acc u => chooseBetter acc u (f u)) init).1 init.1 ∧
      ∃ u ∈ xs,
        (xs.foldl (fun acc u => chooseBetter acc u (f u)) init).2 = some u ∧
        f u = (xs.foldl (fun acc u => chooseBetter acc u (f u)) init).1) := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rcases ih (chooseBetter init x (f x)) with hEq | ⟨hLt, u, hu, hPar, hVal⟩
    · rw [hEq]
      rcases chooseBetter_cases init x (f x) with hInit | ⟨hLt, hPar, hVal⟩
      · exact Or.inl hInit
      · exact Or.inr ⟨hLt, x, List.mem_cons.mpr (Or.inl rfl), hPar, hVal⟩
    · exact Or.inr ⟨optLt_of_optLt_of_optLe hLt (chooseBetter_le_left init x (f x)),
        u, List.mem_cons.mpr (Or.inr hu), hPar, hVal⟩

/-- On a strict improvement, the selected sender is the first minimizer in list order. -/
theorem foldl_chooseBetter_first_minimizer {n : Nat} (f : Fin n → Option ℝ)
    (xs : List (Fin n)) (init : Option ℝ × Option (Fin n))
    (hStrict : optLt (xs.foldl (fun acc u => chooseBetter acc u (f u)) init).1 init.1) :
    ∃ l1 u l2, xs = l1 ++ u :: l2 ∧
      (xs.foldl (fun acc x => chooseBetter acc x (f x)) init).2 = some u ∧
      f u = (xs.foldl (fun acc x => chooseBetter acc x (f x)) init).1 ∧
      ∀ u' ∈ l1, optLt (f u) (f u') := by
  induction xs generalizing init with
  | nil => exact False.elim (optLt_irrefl init.1 hStrict)
  | cons x tl ih =>
    change optLt (tl.foldl (fun acc u => chooseBetter acc u (f u))
      (chooseBetter init x (f x))).1 init.1 at hStrict
    rcases foldl_chooseBetter_cases f tl (chooseBetter init x (f x)) with
      hEq | ⟨hLt, _, _, _, _⟩
    · rw [hEq] at hStrict
      rcases chooseBetter_cases init x (f x) with hInit | ⟨_, hPar, hVal⟩
      · rw [hInit] at hStrict
        exact False.elim (optLt_irrefl init.1 hStrict)
      · refine ⟨[], x, tl, rfl, ?_, ?_, fun _ hmem => by cases hmem⟩
        · change (tl.foldl (fun acc u => chooseBetter acc u (f u))
            (chooseBetter init x (f x))).2 = some x
          rw [hEq]
          exact hPar
        · change f x = (tl.foldl (fun acc u => chooseBetter acc u (f u))
            (chooseBetter init x (f x))).1
          rw [hEq]
          exact hVal
    · obtain ⟨l1, u, l2, hSplit, hPar, hVal, hBefore⟩ := ih (chooseBetter init x (f x)) hLt
      refine ⟨x :: l1, u, l2, by simp [hSplit], hPar, hVal, fun u' hu' => ?_⟩
      rcases List.mem_cons.mp hu' with hx | hmem
      · subst u'
        rw [hVal]
        exact optLt_of_optLt_of_optLe hLt (chooseBetter_le_right init x (f x))
      · exact hBefore u' hmem

/-! ## Local clock, freeze behavior, and exact message complexity -/

theorem run_eq_stateAt {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit) (t : Nat) (v : Fin n) :
    Synchronous.run (protocol edge w root) input t v = stateAt edge w root t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hfun : Synchronous.run (protocol edge w root) input t =
        Synchronous.run (protocol edge w root) (fun _ => ()) t := funext ih
    change Synchronous.step (protocol edge w root)
        (Synchronous.run (protocol edge w root) input t) v =
      Synchronous.step (protocol edge w root)
        (Synchronous.run (protocol edge w root) (fun _ => ()) t) v
    rw [hfun]

theorem stateAt_zero {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (v : Fin n) :
    stateAt edge w root 0 v =
      { dist := if v = root then some 0 else none, parent := none, round := 0 } := rfl

theorem round_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (t : Nat) (v : Fin n) :
    (stateAt edge w root t v).round = min t (n - 1) := by
  induction t with
  | zero => simp [stateAt, protocol]
  | succ t ih =>
    change ((protocol edge w root).update v (stateAt edge w root t v)
      (inboxAt edge w root t v)).round = min (t + 1) (n - 1)
    unfold protocol
    dsimp only
    by_cases ht : t < n - 1
    · have hlt : (stateAt edge w root t v).round < n - 1 := by
        rw [ih, Nat.min_eq_left (Nat.le_of_lt ht)]
        exact ht
      rw [ite_eq_left hlt]
      change (stateAt edge w root t v).round + 1 = min (t + 1) (n - 1)
      rw [ih, Nat.min_eq_left (Nat.le_of_lt ht), Nat.min_eq_left ht]
    · have hge : n - 1 ≤ t := by omega
      have hnlt : ¬ ((stateAt edge w root t v).round < n - 1) := by
        rw [ih, Nat.min_eq_right hge]
        exact Nat.lt_irrefl (n - 1)
      rw [ite_eq_right hnlt, ih, Nat.min_eq_right hge,
          Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ t))]

theorem stateAt_succ_of_lt {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t : Nat} (ht : t < n - 1) (v : Fin n) :
    stateAt edge w root (t + 1) v =
      { dist := (relax w v (stateAt edge w root t v).dist
          (stateAt edge w root t v).parent (inboxAt edge w root t v)).1
        parent := (relax w v (stateAt edge w root t v).dist
          (stateAt edge w root t v).parent (inboxAt edge w root t v)).2
        round := t + 1 } := by
  have hlt : (stateAt edge w root t v).round < n - 1 := by
    rw [round_eq, Nat.min_eq_left (Nat.le_of_lt ht)]
    exact ht
  change (if (stateAt edge w root t v).round < n - 1 then
    { dist := (relax w v (stateAt edge w root t v).dist
        (stateAt edge w root t v).parent (inboxAt edge w root t v)).1
      parent := (relax w v (stateAt edge w root t v).dist
        (stateAt edge w root t v).parent (inboxAt edge w root t v)).2
      round := (stateAt edge w root t v).round + 1 }
    else stateAt edge w root t v) = _
  rw [ite_eq_left hlt, round_eq, Nat.min_eq_left (Nat.le_of_lt ht)]

theorem stateAt_succ_of_ge {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    stateAt edge w root (t + 1) v = stateAt edge w root t v := by
  have hnlt : ¬ ((stateAt edge w root t v).round < n - 1) := by
    rw [round_eq, Nat.min_eq_right ht]
    exact Nat.lt_irrefl (n - 1)
  change (if (stateAt edge w root t v).round < n - 1 then _ else stateAt edge w root t v) = _
  rw [ite_eq_right hnlt]

theorem stateAt_eq_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    stateAt edge w root t v = stateAt edge w root (n - 1) v := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (stateAt_succ_of_ge edge w root hk v).trans ih

theorem stateAt_eq_min {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (t : Nat) (v : Fin n) :
    stateAt edge w root t v = stateAt edge w root (min t (n - 1)) v := by
  by_cases ht : t ≤ n - 1
  · rw [Nat.min_eq_left ht]
  · have hge : n - 1 ≤ t := by omega
    rw [Nat.min_eq_right hge]
    exact stateAt_eq_deadline edge w root hge v

theorem delivery_before_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit)
    {t : Nat} (ht : t < n - 1) (u v : Fin n) :
    Synchronous.delivery (protocol edge w root)
      (Synchronous.run (protocol edge w root) input t) u v =
    if edge u v then some (stateAt edge w root t u).dist else none := by
  unfold Synchronous.delivery
  rw [run_eq_stateAt]
  change (if edge u v = true then
    (if (stateAt edge w root t u).round < n - 1 then some (stateAt edge w root t u).dist else none)
    else none) = _
  rw [round_eq, Nat.min_eq_left (Nat.le_of_lt ht), ite_eq_left ht]

theorem delivery_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit)
    {t : Nat} (ht : n - 1 ≤ t) (u v : Fin n) :
    Synchronous.delivery (protocol edge w root)
      (Synchronous.run (protocol edge w root) input t) u v = none := by
  unfold Synchronous.delivery
  rw [run_eq_stateAt]
  change (if edge u v = true then
    (if (stateAt edge w root t u).round < n - 1 then some (stateAt edge w root t u).dist else none)
    else none) = none
  rw [round_eq, Nat.min_eq_right ht, ite_eq_right (Nat.lt_irrefl (n - 1))]
  cases edge u v <;> rfl

/-- Sending `+∞` (`none`) on an outgoing edge before `n - 1` is delivered as `some none`
and counts as a physical message distinct from silence (`none`). -/
theorem delivery_infinity_isSome {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit)
    {t : Nat} (ht : t < n - 1) {u v : Fin n} (he : edge u v = true)
    (hinf : (stateAt edge w root t u).dist = none) :
    Synchronous.delivery (protocol edge w root)
      (Synchronous.run (protocol edge w root) input t) u v = some none ∧
    (Synchronous.delivery (protocol edge w root)
      (Synchronous.run (protocol edge w root) input t) u v).isSome = true := by
  rw [delivery_before_deadline edge w root input ht u v, he, ite_eq_left rfl, hinf]
  exact ⟨rfl, rfl⟩

theorem inboxAt_before_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t : Nat} (ht : t < n - 1) (u v : Fin n) :
    inboxAt edge w root t v u =
      if edge u v then some (stateAt edge w root t u).dist else none :=
  delivery_before_deadline edge w root (fun _ => ()) ht u v

theorem candidateDist_inboxAt_before_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t : Nat} (ht : t < n - 1) (u v : Fin n) :
    candidateDist w v (inboxAt edge w root t v) u =
      if edge u v then
        match (stateAt edge w root t u).dist with
        | some du => some (du + w u v)
        | none => none
      else none := by
  unfold candidateDist
  rw [inboxAt_before_deadline edge w root ht u v]
  cases edge u v <;> cases (stateAt edge w root t u).dist <;> rfl

private theorem occupied_congr {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) :
    Synchronous.occupied xs f = Synchronous.occupied xs g := by
  unfold Synchronous.occupied
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : f a = g a := h a (List.mem_cons.mpr (Or.inl rfl))
    have htl : ∀ x ∈ tl, f x = g x := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    cases hga : g a
    · have hfa : f a = false := ha.trans hga
      simp [hfa, hga, ih htl]
    · have hfa : f a = true := ha.trans hga
      simp [hfa, hga, ih htl]

private theorem occupied_eq_zero {α : Type} (xs : List α) (f : α → Bool)
    (h : ∀ x ∈ xs, f x = false) :
    Synchronous.occupied xs f = 0 := by
  unfold Synchronous.occupied
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : f a = false := h a (List.mem_cons.mpr (Or.inl rfl))
    have htl : ∀ x ∈ tl, f x = false := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    simp [ha, ih htl]

theorem roundMessages_before_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit)
    {t : Nat} (ht : t < n - 1) :
    Synchronous.roundMessages (protocol edge w root)
      (Synchronous.run (protocol edge w root) input t) = directedEdgeCount edge := by
  apply occupied_congr (allPairs n)
  intro uv _
  rw [delivery_before_deadline edge w root input ht uv.1 uv.2]
  cases edge uv.1 uv.2 <;> rfl

theorem roundMessages_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit)
    {t : Nat} (ht : n - 1 ≤ t) :
    Synchronous.roundMessages (protocol edge w root)
      (Synchronous.run (protocol edge w root) input t) = 0 := by
  apply occupied_eq_zero (allPairs n)
  intro uv _
  rw [delivery_after_deadline edge w root input ht uv.1 uv.2]
  rfl

/-- Exact cumulative message count: one message per directed edge for each round before `n - 1`
(including `+∞` messages), and zero messages thereafter. -/
theorem messages_exact {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (input : Fin n → Unit) (t : Nat) :
    Synchronous.messages (protocol edge w root) input t =
      min t (n - 1) * directedEdgeCount edge := by
  induction t with
  | zero =>
    simp only [Synchronous.messages, Nat.min_eq_left (Nat.zero_le (n - 1)), Nat.zero_mul]
  | succ t ih =>
    change Synchronous.messages (protocol edge w root) input t +
        Synchronous.roundMessages (protocol edge w root)
          (Synchronous.run (protocol edge w root) input t) =
      min (t + 1) (n - 1) * directedEdgeCount edge
    rw [ih]
    by_cases ht : t < n - 1
    · rw [roundMessages_before_deadline edge w root input ht,
          Nat.min_eq_left (Nat.le_of_lt ht),
          Nat.min_eq_left ht,
          Nat.succ_mul]
    · have hge : n - 1 ≤ t := by omega
      rw [roundMessages_after_deadline edge w root input hge,
          Nat.min_eq_right hge,
          Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ t)),
          Nat.add_zero]

/-! ## Weighted directed walks and cycle removal -/

/-- Directed walk of `len` hops and total real weight `cost` from `u` to `v`. -/
inductive WWalk {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℝ) :
    Nat → ℝ → Fin n → Fin n → Prop where
  | zero (u : Fin n) : WWalk edge w 0 0 u u
  | step {len : Nat} {cost : ℝ} {u x v : Fin n}
      (hw : WWalk edge w len cost u x) (he : edge x v = true) :
      WWalk edge w (len + 1) (cost + w x v) u v

/-- Directed reachability from `root` to `v`. -/
def Reachable {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℝ)
    (root v : Fin n) : Prop :=
  ∃ len cost, WWalk edge w len cost root v

theorem wwalk_cost_nonneg {n : Nat} {edge : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℝ}
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {len : Nat} {cost : ℝ} {u v : Fin n} (walk : WWalk edge w len cost u v) :
    0 ≤ cost := by
  induction walk with
  | zero _ => exact le_refl 0
  | @step _ cost' _ x v' _ he ih =>
    have hwx := hw x v' he
    linarith

theorem wwalk_append {n : Nat} {edge : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℝ}
    {l1 l2 : Nat} {c1 c2 : ℝ} {a b d : Fin n}
    (ha : WWalk edge w l1 c1 a b) (hb : WWalk edge w l2 c2 b d) :
    WWalk edge w (l1 + l2) (c1 + c2) a d := by
  induction hb with
  | zero => simpa using ha
  | step _ he ih =>
    rw [← Nat.add_assoc, ← add_assoc]
    exact .step (ih ha) he

private theorem wwalk_to_seq {n : Nat} {edge : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℝ}
    {m : Nat} {c : ℝ} {a b : Fin n} (walk : WWalk edge w m c a b) :
    ∃ (vs : Fin (m + 1) → Fin n) (cs : Fin (m + 1) → ℝ),
      vs ⟨0, Nat.zero_lt_succ m⟩ = a ∧
      vs ⟨m, Nat.lt_succ_self m⟩ = b ∧
      cs ⟨0, Nat.zero_lt_succ m⟩ = 0 ∧
      cs ⟨m, Nat.lt_succ_self m⟩ = c ∧
      ∀ (p : Fin m),
        edge (vs p.castSucc) (vs p.succ) = true ∧
        cs p.succ = cs p.castSucc + w (vs p.castSucc) (vs p.succ) := by
  induction walk with
  | zero a =>
    exact ⟨fun _ => a, fun _ => 0, rfl, rfl, rfl, rfl, fun p => Fin.elim0 p⟩
  | @step m' c' a' x' b' _ he' ih =>
    obtain ⟨vs, cs, hv0, hvm, hc0, hcm, hst⟩ := ih
    refine ⟨fun p => if hp : p.val ≤ m' then vs ⟨p.val, by omega⟩ else b',
            fun p => if hp : p.val ≤ m' then cs ⟨p.val, by omega⟩ else c' + w x' b',
            (dite_eq_left (Nat.zero_le m')).trans hv0,
            dite_eq_right (Nat.not_succ_le_self _),
            (dite_eq_left (Nat.zero_le m')).trans hc0,
            dite_eq_right (Nat.not_succ_le_self _),
            fun p => ?_⟩
    by_cases hp : p.val < m'
    · have hp1 : p.castSucc.val ≤ m' := Nat.le_of_lt hp
      have hp2 : p.succ.val ≤ m' := hp
      simp only [dite_eq_left hp1, dite_eq_left hp2]
      exact hst ⟨p.val, hp⟩
    · have hpEq : p.val = m' := by have := p.isLt; omega
      have hp1 : p.castSucc.val ≤ m' := by simp [Fin.val_castSucc, hpEq]
      have hp2 : ¬ (p.succ.val ≤ m') := by simp [Fin.val_succ, hpEq]
      simp only [dite_eq_left hp1, dite_eq_right hp2]
      have hFin : (⟨p.castSucc.val, by omega⟩ : Fin (m' + 1)) = ⟨m', Nat.lt_succ_self m'⟩ :=
        Fin.ext (by simp [Fin.val_castSucc, hpEq])
      rw [hFin, hvm, hcm]
      exact ⟨he', rfl⟩

/-- Any walk in a finite graph with nonnegative edge weights can be shortened to `< n` hops
without increasing total cost. -/
theorem wwalk_shorten {n : Nat} {edge : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℝ}
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {len : Nat} {cost : ℝ} {u v : Fin n} (walk : WWalk edge w len cost u v) :
    ∃ len' < n, ∃ cost' ≤ cost, WWalk edge w len' cost' u v := by
  have hStrong : ∀ L, ∀ {len : Nat} {cost : ℝ} {u v : Fin n},
      len ≤ L → WWalk edge w len cost u v →
      ∃ len' < n, ∃ cost' ≤ cost, WWalk edge w len' cost' u v := by
    intro L
    induction L with
    | zero =>
      intro len cost u v hle walk
      have h0 : len = 0 := Nat.eq_zero_of_le_zero hle
      subst h0
      cases walk with
      | zero u => exact ⟨0, Nat.zero_lt_of_lt u.isLt, 0, le_refl 0, .zero u⟩
    | succ L' ih =>
      intro len cost u v hle walk
      by_cases hLt : len < n
      · exact ⟨len, hLt, cost, le_refl cost, walk⟩
      · have hCardLt : Fintype.card (Fin n) < Fintype.card (Fin (len + 1)) := by
          simp
          omega
        obtain ⟨vs, cs, hv0, hvm, hc0, hcm, hst⟩ := wwalk_to_seq walk
        obtain ⟨p, q, hnePQ, hEqPQ⟩ := Fintype.exists_ne_map_eq_of_card_lt vs hCardLt
        have hOrd : ∃ p1 q1 : Fin (len + 1), p1.val < q1.val ∧ vs p1 = vs q1 := by
          rcases lt_or_gt_of_ne (fun h => hnePQ (Fin.ext h)) with h | h
          · exact ⟨p, q, h, hEqPQ⟩
          · exact ⟨q, p, h, hEqPQ.symm⟩
        obtain ⟨p1, q1, hLtPQ, hEqV⟩ := hOrd
        have hBuild : ∀ (a b : Nat) (ha : a ≤ b) (hb : b ≤ len),
            cs ⟨a, by omega⟩ ≤ cs ⟨b, by omega⟩ ∧
            WWalk edge w (b - a) (cs ⟨b, by omega⟩ - cs ⟨a, by omega⟩)
              (vs ⟨a, by omega⟩) (vs ⟨b, by omega⟩) := by
          intro a b ha hb
          induction b, ha using Nat.le_induction with
          | base =>
            simp only [Nat.sub_self, sub_self]
            exact ⟨le_refl _, .zero _⟩
          | succ b' hab ihb =>
            obtain ⟨hCLe, hW⟩ := ihb (Nat.le_of_succ_le hb)
            obtain ⟨hEb, hCb⟩ := hst ⟨b', by omega⟩
            have hWNonneg : 0 ≤ w (vs ⟨b', by omega⟩) (vs ⟨b' + 1, by omega⟩) :=
              hw _ _ hEb
            have hCb' : cs ⟨b' + 1, by omega⟩ =
                cs ⟨b', by omega⟩ + w (vs ⟨b', by omega⟩) (vs ⟨b' + 1, by omega⟩) := hCb
            have hSub : b' + 1 - a = (b' - a) + 1 := by omega
            have hCSub : cs ⟨b' + 1, by omega⟩ - cs ⟨a, by omega⟩ =
                (cs ⟨b', by omega⟩ - cs ⟨a, by omega⟩) +
                  w (vs ⟨b', by omega⟩) (vs ⟨b' + 1, by omega⟩) := by
              linarith
            refine ⟨by linarith, ?_⟩
            rw [hSub, hCSub]
            exact .step hW hEb
        obtain ⟨_, hWPre⟩ := hBuild 0 p1.val (Nat.zero_le _) (by omega)
        obtain ⟨hMidLe, _⟩ := hBuild p1.val q1.val (Nat.le_of_lt hLtPQ) (by omega)
        obtain ⟨_, hWSuf⟩ := hBuild q1.val len (by omega) (le_refl len)
        rw [hv0, hc0, Nat.sub_zero, sub_zero] at hWPre
        rw [hvm, hcm] at hWSuf
        have hWPre' : WWalk edge w p1.val (cs p1) u (vs p1) := hWPre
        have hWSuf' : WWalk edge w (len - q1.val) (cost - cs q1) (vs p1) v := by
          rw [hEqV]
          exact hWSuf
        have hWShort : WWalk edge w (p1.val + (len - q1.val)) (cs p1 + (cost - cs q1)) u v :=
          wwalk_append hWPre' hWSuf'
        have hLenShort : p1.val + (len - q1.val) ≤ L' := by
          have := p1.isLt
          have := q1.isLt
          omega
        have hCostShort : cs p1 + (cost - cs q1) ≤ cost := by
          have hMidLe' : cs p1 ≤ cs q1 := hMidLe
          linarith
        obtain ⟨len', hlt', cost', hc', walk'⟩ := ih hLenShort hWShort
        exact ⟨len', hlt', cost', le_trans hc' hCostShort, walk'⟩
  exact hStrong len (le_refl len) walk

/-! ## Monotonicity, parent dynamics, optimality, and parent chains -/

theorem dist_succ_le {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (t : Nat) (v : Fin n) :
    optLe (stateAt edge w root (t + 1) v).dist (stateAt edge w root t v).dist := by
  by_cases ht : t < n - 1
  · rw [stateAt_succ_of_lt edge w root ht v]
    unfold relax
    exact foldl_chooseBetter_le_init _ _ _
  · have hge : n - 1 ≤ t := by omega
    rw [stateAt_succ_of_ge edge w root hge v]
    exact optLe_refl _

theorem dist_mono {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t1 t2 : Nat} (h : t1 ≤ t2) (v : Fin n) :
    optLe (stateAt edge w root t2 v).dist (stateAt edge w root t1 v).dist := by
  induction t2, h using Nat.le_induction with
  | base => exact optLe_refl _
  | succ k _ ih => exact optLe_trans (dist_succ_le edge w root k v) ih

theorem parent_preserved_of_dist_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (t : Nat) (v : Fin n)
    (heq : (stateAt edge w root (t + 1) v).dist = (stateAt edge w root t v).dist) :
    (stateAt edge w root (t + 1) v).parent = (stateAt edge w root t v).parent := by
  by_cases ht : t < n - 1
  · rw [stateAt_succ_of_lt edge w root ht v] at heq ⊢
    unfold relax at heq ⊢
    dsimp only at heq
    rcases foldl_chooseBetter_cases
        (candidateDist w v (inboxAt edge w root t v))
        (List.finRange n) ((stateAt edge w root t v).dist, (stateAt edge w root t v).parent) with
      hEq | ⟨hLt, _⟩
    · exact congrArg Prod.snd hEq
    · rw [heq] at hLt
      exact False.elim (optLt_irrefl _ hLt)
  · have hge : n - 1 ≤ t := by omega
    rw [stateAt_succ_of_ge edge w root hge v]

theorem parent_preserved_between {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t1 t2 : Nat} (hle : t1 ≤ t2) (v : Fin n)
    (heq : (stateAt edge w root t2 v).dist = (stateAt edge w root t1 v).dist) :
    (stateAt edge w root t2 v).parent = (stateAt edge w root t1 v).parent := by
  induction t2, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h1 : optLe (stateAt edge w root (k + 1) v).dist (stateAt edge w root k v).dist :=
      dist_succ_le edge w root k v
    have h2 : optLe (stateAt edge w root k v).dist (stateAt edge w root t1 v).dist :=
      dist_mono edge w root hk v
    rw [heq] at h1
    have hkEq : (stateAt edge w root k v).dist = (stateAt edge w root t1 v).dist :=
      optLe_antisymm h2 h1
    have hStepEq : (stateAt edge w root (k + 1) v).dist = (stateAt edge w root k v).dist :=
      heq.trans hkEq.symm
    exact (parent_preserved_of_dist_eq edge w root k v hStepEq).trans (ih hkEq)

theorem step_strict_parent {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {t : Nat} (v : Fin n)
    (hne : (stateAt edge w root (t + 1) v).dist ≠ (stateAt edge w root t v).dist) :
    t < n - 1 ∧
    ∃ (u : Fin n) (du : ℝ),
      (stateAt edge w root (t + 1) v).parent = some u ∧
      edge u v = true ∧
      (stateAt edge w root t u).dist = some du ∧
      (stateAt edge w root (t + 1) v).dist = some (du + w u v) := by
  by_cases ht : t < n - 1
  · refine ⟨ht, ?_⟩
    rw [stateAt_succ_of_lt edge w root ht v] at hne ⊢
    unfold relax at hne ⊢
    rcases foldl_chooseBetter_cases
        (candidateDist w v (inboxAt edge w root t v))
        (List.finRange n) ((stateAt edge w root t v).dist, (stateAt edge w root t v).parent) with
      hEq | ⟨hLt, u, _, hPar, hCand⟩
    · exact False.elim (hne (congrArg Prod.fst hEq))
    · rw [candidateDist_inboxAt_before_deadline edge w root ht u v] at hCand
      cases hE : edge u v with
      | false =>
        rw [hE, ite_eq_right Bool.false_ne_true] at hCand
        rw [← hCand] at hLt
        exact False.elim hLt
      | true =>
        rw [hE, ite_eq_left rfl] at hCand
        cases hU : (stateAt edge w root t u).dist with
        | none =>
          rw [hU] at hCand
          change none = _ at hCand
          rw [← hCand] at hLt
          exact False.elim hLt
        | some du =>
          rw [hU] at hCand
          change some (du + w u v) = _ at hCand
          exact ⟨u, du, hPar, hE, hU, hCand.symm⟩
  · have hge : n - 1 ≤ t := by omega
    exact False.elim (hne (congrArg State.dist (stateAt_succ_of_ge edge w root hge v)))

private theorem dist_le_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    {len : Nat} {cost : ℝ} {v : Fin n}
    (walk : WWalk edge w len cost root v) {t : Nat} (hlen : len ≤ t) (ht : t ≤ n - 1) :
    optLe (stateAt edge w root t v).dist (some cost) := by
  have hAux : ∀ {len : Nat} {cost : ℝ} {u v : Fin n},
      WWalk edge w len cost u v → u = root →
      ∀ t, len ≤ t → t ≤ n - 1 → optLe (stateAt edge w root t v).dist (some cost) := by
    intro len cost u v walk
    induction walk with
    | zero u =>
      intro hu t _ _
      subst hu
      have h0 : (stateAt edge w u 0 u).dist = some 0 := by
        simp [stateAt, protocol]
      have hm := dist_mono edge w u (Nat.zero_le t) u
      rw [h0] at hm
      exact hm
    | @step len' cost' u x v' _ he ih =>
      intro hu t hle' ht'
      cases t with
      | zero => omega
      | succ t' =>
        have htLt : t' < n - 1 := by omega
        have hPrev := ih hu t' (by omega) (by omega)
        cases hX : (stateAt edge w root t' x).dist with
        | none =>
          rw [hX] at hPrev
          exact False.elim hPrev
        | some dx =>
          rw [hX] at hPrev
          have hdxLe : dx ≤ cost' := hPrev
          have hStep : optLe (stateAt edge w root (t' + 1) v').dist (some (dx + w x v')) := by
            rw [stateAt_succ_of_lt edge w root htLt v']
            unfold relax
            have hMem := foldl_chooseBetter_le_mem
              (candidateDist w v' (inboxAt edge w root t' v'))
              (List.finRange n)
              ((stateAt edge w root t' v').dist, (stateAt edge w root t' v').parent)
              (List.mem_finRange x)
            have hCandX : candidateDist w v' (inboxAt edge w root t' v') x =
                some (dx + w x v') := by
              rw [candidateDist_inboxAt_before_deadline edge w root htLt x v', he, ite_eq_left rfl, hX]
            rw [hCandX] at hMem
            exact hMem
          exact optLe_trans hStep (by change dx + w x v' ≤ cost' + w x v'; linarith)
  exact hAux walk rfl t hlen ht

private theorem witness_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) (t : Nat) (v : Fin n) {d : ℝ}
    (h : (stateAt edge w root t v).dist = some d) :
    ∃ len ≤ min t (n - 1), WWalk edge w len d root v := by
  induction t generalizing v d with
  | zero =>
    simp only [stateAt, Synchronous.run, protocol] at h
    by_cases hv : v = root
    · subst hv
      rw [ite_eq_left rfl] at h
      have hd : 0 = d := Option.some.inj h
      subst hd
      exact ⟨0, Nat.zero_le _, .zero v⟩
    · rw [ite_eq_right hv] at h
      cases h
  | succ t ih =>
    by_cases hEq : (stateAt edge w root (t + 1) v).dist = (stateAt edge w root t v).dist
    · rw [hEq] at h
      obtain ⟨len, hle, walk⟩ := ih v h
      have hMin : min t (n - 1) ≤ min (t + 1) (n - 1) := by
        by_cases ht : t < n - 1
        · rw [Nat.min_eq_left (Nat.le_of_lt ht), Nat.min_eq_left ht]
          exact Nat.le_succ t
        · have hge : n - 1 ≤ t := by omega
          rw [Nat.min_eq_right hge, Nat.min_eq_right (Nat.le_trans hge (Nat.le_succ t))]
      exact ⟨len, Nat.le_trans hle hMin, walk⟩
    · obtain ⟨ht, u, du, _, hE, hU, hDist⟩ := step_strict_parent edge w root v hEq
      rw [h] at hDist
      have hd : d = du + w u v := Option.some.inj hDist
      subst hd
      obtain ⟨len, hle, walk⟩ := ih u hU
      rw [Nat.min_eq_left (Nat.le_of_lt ht)] at hle
      rw [Nat.min_eq_left ht]
      exact ⟨len + 1, Nat.succ_le_succ hle, .step walk hE⟩

/-- **Exact Bounded-Hop Optimality** (for every `t ≤ n - 1`):
1. Every walk of at most `t` hops from `root` to `v` has cost `≥ dist(t, v)`.
2. Every finite `dist(t, v) = some d` is attained by an actual walk of at most `t` hops. -/
theorem bounded_walk_minimum {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    {t : Nat} (ht : t ≤ n - 1) (v : Fin n) :
    (∀ len cost, len ≤ t → WWalk edge w len cost root v →
      optLe (stateAt edge w root t v).dist (some cost)) ∧
    (∀ d, (stateAt edge w root t v).dist = some d →
      ∃ len ≤ t, WWalk edge w len d root v) := by
  refine ⟨fun len cost hlen walk => dist_le_walk edge w root walk hlen ht, fun d hd => ?_⟩
  obtain ⟨len, hle, walk⟩ := witness_walk edge w root t v hd
  rw [Nat.min_eq_left ht] at hle
  exact ⟨len, hle, walk⟩

/-- **Exact Global Shortest-Path Optimality** (at every round `t ≥ n - 1`):
1. Every walk of arbitrary length from `root` to `v` has cost `≥ dist(t, v)`.
2. Every finite `dist(t, v) = some d` is attained by an actual walk of length `≤ n - 1`. -/
theorem final_shortest {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    (∀ len cost, WWalk edge w len cost root v →
      optLe (stateAt edge w root t v).dist (some cost)) ∧
    (∀ d, (stateAt edge w root t v).dist = some d →
      ∃ len ≤ n - 1, WWalk edge w len d root v) := by
  rw [stateAt_eq_deadline edge w root ht v]
  refine ⟨fun len cost walk => ?_, (bounded_walk_minimum edge w root (le_refl (n - 1)) v).2⟩
  obtain ⟨len', hlt', cost', hcle, walk'⟩ := wwalk_shorten hw walk
  have hBound := (bounded_walk_minimum edge w root (le_refl (n - 1)) v).1
    len' cost' (by omega) walk'
  exact optLe_trans hBound hcle

/-- Root always holds distance `0` and no parent under nonnegative edge weights. -/
theorem root_state {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v) (t : Nat) :
    (stateAt edge w root t root).dist = some 0 ∧
    (stateAt edge w root t root).parent = none := by
  have h0Dist : (stateAt edge w root 0 root).dist = some 0 := by
    simp [stateAt, protocol]
  have h0Par : (stateAt edge w root 0 root).parent = none := by
    simp [stateAt, protocol]
  have hDist : (stateAt edge w root t root).dist = some 0 := by
    have hm := dist_mono edge w root (Nat.zero_le t) root
    rw [h0Dist] at hm
    cases hd : (stateAt edge w root t root).dist with
    | none =>
      rw [hd] at hm
      exact False.elim hm
    | some d =>
      rw [hd] at hm
      have hle0 : d ≤ 0 := hm
      obtain ⟨_, _, walk⟩ := witness_walk edge w root t root hd
      have hge0 : 0 ≤ d := wwalk_cost_nonneg hw walk
      have heq : d = 0 := le_antisymm hle0 hge0
      rw [heq]
  have hPar : (stateAt edge w root t root).parent = none :=
    (parent_preserved_between edge w root (Nat.zero_le t) root (hDist.trans h0Dist.symm)).trans h0Par
  exact ⟨hDist, hPar⟩

theorem root_state_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v) (t : Nat) :
    stateAt edge w root t root =
      { dist := some 0, parent := none, round := min t (n - 1) } := by
  obtain ⟨hd, hp⟩ := root_state edge w root hw t
  have hr := round_eq edge w root t root
  cases hs : stateAt edge w root t root with
  | mk dist parent round =>
    rw [hs] at hd hp hr
    subst hd; subst hp; subst hr
    rfl

/-- Unreachable vertices always remain at `+∞` (`none`) with no parent. -/
theorem unreachable_state {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {v : Fin n}
    (hunreach : ¬ Reachable edge w root v) (t : Nat) :
    (stateAt edge w root t v).dist = none ∧
    (stateAt edge w root t v).parent = none := by
  have hDistAll : ∀ k, (stateAt edge w root k v).dist = none := by
    intro k
    cases hd : (stateAt edge w root k v).dist with
    | none => rfl
    | some d =>
      obtain ⟨len, _, walk⟩ := witness_walk edge w root k v hd
      exact False.elim (hunreach ⟨len, d, walk⟩)
  have h0Par : (stateAt edge w root 0 v).parent = none := by
    simp [stateAt, protocol]
  have hPar : (stateAt edge w root t v).parent = none :=
    (parent_preserved_between edge w root (Nat.zero_le t) v
      ((hDistAll t).trans (hDistAll 0).symm)).trans h0Par
  exact ⟨hDistAll t, hPar⟩

theorem unreachable_state_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n) {v : Fin n}
    (hunreach : ¬ Reachable edge w root v) (t : Nat) :
    stateAt edge w root t v =
      { dist := none, parent := none, round := min t (n - 1) } := by
  obtain ⟨hd, hp⟩ := unreachable_state edge w root hunreach t
  have hr := round_eq edge w root t v
  cases hs : stateAt edge w root t v with
  | mk dist parent round =>
    rw [hs] at hd hp hr
    subst hd; subst hp; subst hr
    rfl

theorem final_isSome_iff_reachable {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    (stateAt edge w root t v).dist.isSome = true ↔ Reachable edge w root v := by
  constructor
  · intro h
    cases hd : (stateAt edge w root t v).dist with
    | none =>
      rw [hd] at h
      exact Bool.noConfusion h
    | some d =>
      obtain ⟨len, _, walk⟩ := (final_shortest edge w root hw ht v).2 d hd
      exact ⟨len, d, walk⟩
  · intro ⟨len, cost, walk⟩
    have hle := (final_shortest edge w root hw ht v).1 len cost walk
    cases hd : (stateAt edge w root t v).dist with
    | none =>
      rw [hd] at hle
      exact False.elim hle
    | some _ => rfl

theorem final_eq_none_iff_not_reachable {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    (stateAt edge w root t v).dist = none ↔ ¬ Reachable edge w root v := by
  constructor
  · intro hNone hReach
    have hSome := (final_isSome_iff_reachable edge w root hw ht v).mpr hReach
    rw [hNone] at hSome
    exact Bool.noConfusion hSome
  · intro hNotReach
    exact (unreachable_state edge w root hNotReach t).1

/-- Singleton `n = 1` graphs freeze immediately at round `0` with `dist = some 0`, `parent = none`. -/
theorem singleton_state (edge : Fin 1 → Fin 1 → Bool)
    (w : Fin 1 → Fin 1 → ℝ) (root : Fin 1) (t : Nat) (v : Fin 1) :
    stateAt edge w root t v = { dist := some 0, parent := none, round := 0 } := by
  rw [stateAt_eq_deadline edge w root (Nat.zero_le t) v]
  have hv : v = root := Fin.ext (by have := v.isLt; have := root.isLt; omega)
  subst hv
  simp [stateAt, protocol]

/-- Inductive chain following actual stored `parent` pointers in snapshot `snap` from `root` to `v`,
recording hop count `len` and cumulative edge weight `cost` with telescoping distance equalities. -/
inductive ParentChain {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℝ)
    (root : Fin n) (snap : Fin n → State n) : Nat → ℝ → Fin n → Prop where
  | root :
      (snap root).dist = some 0 →
      (snap root).parent = none →
      ParentChain edge w root snap 0 0 root
  | step {len : Nat} {cost : ℝ} {u v : Fin n}
      (prev : ParentChain edge w root snap len cost u)
      (hparent : (snap v).parent = some u)
      (hedge : edge u v = true)
      (hvdist : (snap v).dist = some (cost + w u v)) :
      ParentChain edge w root snap (len + 1) (cost + w u v) v

theorem ParentChain.toWWalk {n : Nat} {edge : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℝ}
    {root : Fin n} {snap : Fin n → State n} {len : Nat} {cost : ℝ} {v : Fin n}
    (chain : ParentChain edge w root snap len cost v) :
    WWalk edge w len cost root v := by
  induction chain with
  | root _ _ => exact .zero root
  | step _ _ hedge _ ih => exact .step ih hedge

theorem ParentChain.dist_eq {n : Nat} {edge : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℝ}
    {root : Fin n} {snap : Fin n → State n} {len : Nat} {cost : ℝ} {v : Fin n}
    (chain : ParentChain edge w root snap len cost v) :
    (snap v).dist = some cost := by
  induction chain with
  | root hdist _ => exact hdist
  | step _ _ _ hvdist _ => exact hvdist

/-- **Exact Final Parent Chain**: at any round `t ≥ n - 1`, for every vertex `v` with finite
output `dist = some d`, the actual stored `parent` pointers in the snapshot `stateAt ... t`
form a shortest weighted directed chain of at most `n - 1` edges from `root` to `v` (including
under zero-weight edges and ties). -/
theorem final_parent_chain {n : Nat} (edge : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℝ) (root : Fin n)
    (hw : ∀ u v, edge u v = true → 0 ≤ w u v)
    {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) {d : ℝ}
    (hdist : (stateAt edge w root t v).dist = some d) :
    ∃ len ≤ n - 1,
      ParentChain edge w root (stateAt edge w root t) len d v ∧
      ∀ len' cost', WWalk edge w len' cost' root v → d ≤ cost' := by
  have hSnapEq : stateAt edge w root t = stateAt edge w root (n - 1) :=
    funext (fun x => stateAt_eq_deadline edge w root ht x)
  rw [hSnapEq] at hdist ⊢
  have hChainAt : ∀ (k : Nat), k ≤ n - 1 → ∀ (x : Fin n) (dx : ℝ),
      (stateAt edge w root (n - 1) x).dist = some dx →
      (stateAt edge w root k x).dist = some dx →
      ∃ len ≤ k, ParentChain edge w root (stateAt edge w root (n - 1)) len dx x := by
    intro k
    induction k with
    | zero =>
      intro _ x dx _ h0
      simp only [stateAt, Synchronous.run, protocol] at h0
      by_cases hx : x = root
      · subst hx
        rw [ite_eq_left rfl] at h0
        have hdx : 0 = dx := Option.some.inj h0
        subst hdx
        obtain ⟨hrDist, hrPar⟩ := root_state edge w x hw (n - 1)
        exact ⟨0, le_refl 0, ParentChain.root hrDist hrPar⟩
      · rw [ite_eq_right hx] at h0
        cases h0
    | succ k' ih =>
      intro hk x dx hFin hAt
      by_cases hPrev : (stateAt edge w root k' x).dist = some dx
      · obtain ⟨len, hle, hc⟩ := ih (Nat.le_of_succ_le hk) x dx hFin hPrev
        exact ⟨len, Nat.le_succ_of_le hle, hc⟩
      · have hne : (stateAt edge w root (k' + 1) x).dist ≠ (stateAt edge w root k' x).dist := by
          rw [hAt]
          exact fun heq => hPrev heq.symm
        obtain ⟨_, u, du, hParAt, hEdge, hUAt, hXAt⟩ := step_strict_parent edge w root x hne
        rw [hAt] at hXAt
        have hdx : dx = du + w u x := Option.some.inj hXAt
        have hParFin : (stateAt edge w root (n - 1) x).parent = some u :=
          (parent_preserved_between edge w root hk x (hFin.trans hAt.symm)).trans hParAt
        have hUFin : (stateAt edge w root (n - 1) u).dist = some du := by
          have hMonoU := dist_mono edge w root (Nat.le_of_succ_le hk) u
          rw [hUAt] at hMonoU
          cases hUF : (stateAt edge w root (n - 1) u).dist with
          | none =>
            rw [hUF] at hMonoU
            exact False.elim hMonoU
          | some duFin =>
            rw [hUF] at hMonoU
            have hLe1 : duFin ≤ du := hMonoU
            obtain ⟨lu, _, walkU⟩ :=
              (final_shortest edge w root hw (le_refl (n - 1)) u).2 duFin hUF
            have hLe2 := (final_shortest edge w root hw (le_refl (n - 1)) x).1
              (lu + 1) (duFin + w u x) (.step walkU hEdge)
            rw [hFin] at hLe2
            have hLe2' : dx ≤ duFin + w u x := hLe2
            have hEqU : duFin = du := by linarith
            rw [hEqU]
        obtain ⟨len, hle, hc⟩ := ih (Nat.le_of_succ_le hk) u du hUFin hUAt
        have hXFin' : (stateAt edge w root (n - 1) x).dist = some (du + w u x) := by
          rw [← hdx]
          exact hFin
        refine ⟨len + 1, Nat.succ_le_succ hle, ?_⟩
        rw [hdx]
        exact ParentChain.step hc hParFin hEdge hXFin'
  obtain ⟨len, hle, hChain⟩ := hChainAt (n - 1) (le_refl (n - 1)) v d hdist hdist
  refine ⟨len, hle, hChain, fun len' cost' walk' => ?_⟩
  have hOpt := (final_shortest edge w root hw (le_refl (n - 1)) v).1 len' cost' walk'
  rw [hdist] at hOpt
  exact hOpt

end DistributedAlgorithms.SyncShortestPaths

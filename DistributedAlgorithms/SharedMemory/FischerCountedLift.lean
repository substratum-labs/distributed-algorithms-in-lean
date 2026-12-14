import DistributedAlgorithms.SharedMemory.FischerTimedCheck

namespace DistributedAlgorithms.SharedMemory.FischerTimedCheck

open DistributedAlgorithms.SharedMemory
open DistributedAlgorithms.SharedMemory.Fischer
  (Params PC LocalAction CoreState State Event localAction pureStep pureStep_pc_ne)

/-!
# Backward Lift from Timer-Check Executions to Counted Fischer Executions

Every admissible (time-divergent) execution `E : FischerTimedCheck.Exec P n`
lifts to an admissible execution `E' : Fischer.Exec P n` over the same
parameters `P` (with no safety inequality or fairness assumption), together
with a strictly increasing boundary embedding `φ : ℕ → ℕ` such that:
- `φ 0 = 0`,
- `normCore (E'.state (φ m)).core = (E.state m).core`,
- `(E'.state (φ m)).now = (E.state m).now`,
- `(E'.state (φ m)).core.pc i = .crit ↔ (E.state m).core.pc i = .crit`,
- `actionPrefix E'.state E'.event (φ N) = actionPrefix E.state E.event N`,
- `visiblePrefix E'.state E'.event (φ N) = visiblePrefix E.state E.event N`.
-/

section LiftHelpers

private lemma coreState_ext {n : ℕ} {c₁ c₂ : CoreState n}
    (hx : c₁.x = c₂.x) (hpc : ∀ i, c₁.pc i = c₂.pc i) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only at hx hpc
  rw [hx, funext hpc]

private lemma exists_least_nat_aux {Q : ℕ → Prop} :
    ∀ N, (∃ r ≤ N, Q r) → ∃ r, Q r ∧ ∀ u < r, ¬ Q u := by
  intro N
  induction N with
  | zero =>
    rintro ⟨r, hr0, hQr⟩
    have hr : r = 0 := by omega
    subst hr
    exact ⟨0, hQr, fun u hu => by omega⟩
  | succ N ih =>
    rintro ⟨r, hrN, hQr⟩
    by_cases hle : ∃ u ≤ N, Q u
    · exact ih hle
    · have hr : r = N + 1 := by
        by_contra hne
        exact hle ⟨r, by omega, hQr⟩
      subst hr
      exact ⟨N + 1, hQr, fun u hu hQu => hle ⟨u, by omega, hQu⟩⟩

private lemma exists_least_nat {Q : ℕ → Prop} (h : ∃ r, Q r) :
    ∃ r, Q r ∧ ∀ u < r, ¬ Q u := by
  rcases h with ⟨r, hr⟩
  exact exists_least_nat_aux r ⟨r, le_refl r, hr⟩

private lemma least_nat_unique {Q : ℕ → Prop} {r₁ r₂ : ℕ}
    (h1 : Q r₁ ∧ ∀ u < r₁, ¬ Q u) (h2 : Q r₂ ∧ ∀ u < r₂, ¬ Q u) :
    r₁ = r₂ := by
  by_cases hlt : r₁ < r₂
  · exact False.elim (h2.2 r₁ hlt h1.1)
  · by_cases hgt : r₂ < r₁
    · exact False.elim (h1.2 r₂ hgt h2.1)
    · omega

private lemma exists_min_fin :
    ∀ {n : ℕ} (Q : Fin n → Prop) (f : Fin n → ℝ),
      (∃ i, Q i) → ∃ i, Q i ∧ ∀ j, Q j → f i ≤ f j
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, Q, f, hne => by
    by_cases htail : ∃ i : Fin n, Q i.succ
    · rcases exists_min_fin (fun i => Q i.succ) (fun i => f i.succ) htail with
        ⟨i, hQi, hmin⟩
      by_cases h0 : Q 0
      · rcases le_total (f 0) (f i.succ) with hle | hle
        · refine ⟨0, h0, fun j hQj => ?_⟩
          revert hQj
          refine Fin.cases ?_ ?_ j
          · intro _; exact le_refl _
          · intro k hQk; exact le_trans hle (hmin k hQk)
        · refine ⟨i.succ, hQi, fun j hQj => ?_⟩
          revert hQj
          refine Fin.cases ?_ ?_ j
          · intro _; exact hle
          · intro k hQk; exact hmin k hQk
      · refine ⟨i.succ, hQi, fun j hQj => ?_⟩
        revert hQj
        refine Fin.cases ?_ ?_ j
        · intro hQ0; exact False.elim (h0 hQ0)
        · intro k hQk; exact hmin k hQk
    · have h0 : Q 0 := by
        rcases hne with ⟨j, hQj⟩
        revert hQj
        refine Fin.cases ?_ ?_ j
        · intro hQ0; exact hQ0
        · intro k hQk; exact False.elim (htail ⟨k, hQk⟩)
      refine ⟨0, h0, fun j hQj => ?_⟩
      revert hQj
      refine Fin.cases ?_ ?_ j
      · intro _; exact le_refl _
      · intro k hQk; exact False.elim (htail ⟨k, hQk⟩)

/-- Remaining counted no-op steps stored in a local PC. -/
private def pcDelay : PC → ℕ
  | .delay d => d
  | _ => 0

/-- Finite sum over `Fin n → ℕ`. -/
private def sumFin : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

private lemma sumFin_update_lt {n : ℕ} (f : Fin n → ℕ) (p : Fin n) (v : ℕ) (hv : v < f p) :
    sumFin (Function.update f p v) < sumFin f := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    revert hv
    refine Fin.cases ?_ ?_ p
    · intro hv0
      change Function.update f 0 v 0 +
          sumFin (fun i : Fin n => Function.update f 0 v i.succ) <
        f 0 + sumFin (fun i : Fin n => f i.succ)
      have h0 : Function.update f 0 v 0 = v := by simp
      have htail :
          (fun i : Fin n => Function.update f 0 v i.succ) = (fun i : Fin n => f i.succ) := by
        funext i
        have hne : i.succ ≠ (0 : Fin (n + 1)) := fun h =>
          Nat.succ_ne_zero i.val (congrArg Fin.val h)
        simp [hne]
      rw [h0, htail]
      omega
    · intro q hvq
      change Function.update f q.succ v 0 +
          sumFin (fun i : Fin n => Function.update f q.succ v i.succ) <
        f 0 + sumFin (fun i : Fin n => f i.succ)
      have h0 : Function.update f q.succ v 0 = f 0 := by
        have hne : (0 : Fin (n + 1)) ≠ q.succ := fun h =>
          Nat.succ_ne_zero q.val (congrArg Fin.val h.symm)
        simp [hne]
      have htail :
          (fun i : Fin n => Function.update f q.succ v i.succ) =
            Function.update (fun i : Fin n => f i.succ) q v := by
        funext i
        by_cases hiq : i = q
        · subst hiq; simp
        · have hne : i.succ ≠ q.succ := fun h =>
            hiq (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [hiq, hne]
      rw [h0, htail]
      have hlt := ih (fun i => f i.succ) q hvq
      omega

/-- Total remaining no-op count across all processes in a core state. -/
private def totalDelay {n : ℕ} (c : CoreState n) : ℕ :=
  sumFin (fun i => pcDelay (c.pc i))

private lemma filterMap_map_eq {α β γ : Type*} (f : β → Option γ) (g : α → β) (xs : List α) :
    (xs.map g).filterMap f = xs.filterMap (fun a => f (g a)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f (g x) <;> simp [h, ih]

private lemma filterMap_range_succ_none {α : Type*} (f : ℕ → Option α) (L : ℕ) (h0 : f 0 = none) :
    (List.range (L + 1)).filterMap f =
      (List.range L).filterMap (fun j => f (j + 1)) := by
  rw [List.range_succ_eq_map]
  have hcons :
      (0 :: (List.range L).map Nat.succ).filterMap f =
        ((List.range L).map Nat.succ).filterMap f := by
    simp [h0]
  rw [hcons]
  exact filterMap_map_eq f Nat.succ (List.range L)

private lemma filterMap_range_one {α : Type*} (f : ℕ → Option α) :
    (List.range 1).filterMap f = (f 0).toList := by
  cases h : f 0 <;> simp [h]

private lemma list_range_add (A B : ℕ) :
    List.range (A + B) = List.range A ++ (List.range B).map (fun j => A + j) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

private lemma filterMap_range_add {α : Type*} (f : ℕ → Option α) (A B : ℕ) :
    (List.range (A + B)).filterMap f =
      (List.range A).filterMap f ++ (List.range B).filterMap (fun j => f (A + j)) := by
  rw [list_range_add, List.filterMap_append, filterMap_map_eq]

private lemma filterMap_range_succ_end {α : Type*} (f : ℕ → Option α) (N : ℕ) :
    (List.range (N + 1)).filterMap f =
      (List.range N).filterMap f ++ (f N).toList := by
  rw [List.range_succ, List.filterMap_append]
  cases h : f N <;> simp [h]

private lemma filterMap_congr {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : f x = g x := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    cases hfx : f x with
    | none =>
      have hgx : g x = none := hx.symm.trans hfx
      simp [hfx, hgx, hxs]
    | some b =>
      have hgx : g x = some b := hx.symm.trans hfx
      simp [hfx, hgx, hxs]

private lemma phaseLower_non_delay (P : Params) {pc : PC} (h : ∀ d, pc ≠ .delay d) :
    phaseLower P pc = P.a := by
  cases pc with
  | delay d => exact False.elim (h d rfl)
  | rem | poll | poised | ready | crit | releasing | returning => rfl

private lemma phaseUpper_non_delay (P : Params) {pc : PC} (h : ∀ d, pc ≠ .delay d) :
    phaseUpper P pc = P.b := by
  cases pc with
  | delay d => exact False.elim (h d rfl)
  | rem | poll | poised | ready | crit | releasing | returning => rfl

private lemma eq_of_normPC_eq_non_delay {p q : PC} (heq : normPC p = q) (hnd : ∀ d, q ≠ .delay d) :
    p = q := by
  cases p with
  | delay d => exact False.elim (hnd 0 heq.symm)
  | rem | poll | poised | ready | crit | releasing | returning => exact heq

private lemma localAction_congr {n : ℕ} {c₁ c₂ : CoreState n} {i : Fin n}
    (hx : c₁.x = c₂.x) (hpc : c₁.pc i = c₂.pc i) :
    localAction c₁ i = localAction c₂ i := by
  unfold localAction
  rw [hx, hpc]

private lemma poised_of_pureStep_one_delay {n : ℕ} {c : CoreState n} {p : Fin n}
    (h : (pureStep 1 c p).pc p = .delay 0) (hnd : ∀ d, c.pc p ≠ .delay (d + 1)) :
    c.pc p = .poised := by
  cases hpc : c.pc p with
  | rem => simp [pureStep, hpc] at h
  | poll => cases hx : c.x <;> simp [pureStep, hpc, hx] at h
  | poised => rfl
  | delay d =>
    cases d with
    | zero => by_cases hx : c.x = some p <;> simp [pureStep, hpc, hx] at h
    | succ d => exact False.elim (hnd d hpc)
  | ready => simp [pureStep, hpc] at h
  | crit => simp [pureStep, hpc] at h
  | releasing => simp [pureStep, hpc] at h
  | returning => simp [pureStep, hpc] at h

private lemma normCore_pureStep {n : ℕ} (k : ℕ) (c : CoreState n) (p : Fin n)
    (hnd : ∀ d, c.pc p ≠ .delay (d + 1)) :
    normCore (pureStep k c p) = pureStep 1 (normCore c) p := by
  cases hpc : c.pc p with
  | rem =>
    apply coreState_ext
    · simp [pureStep, hpc]
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp [pureStep, hpc]
      · simp [pureStep, hpc, hjp]
  | poll =>
    cases hx : c.x with
    | none =>
      apply coreState_ext
      · simp [pureStep, hpc, hx]
      · intro j
        by_cases hjp : j = p
        · subst hjp; simp [pureStep, hpc, hx]
        · simp [pureStep, hpc, hx, hjp]
    | some _ =>
      apply coreState_ext
      · simp [pureStep, hpc, hx]
      · intro j; simp [pureStep, hpc, hx]
  | poised =>
    apply coreState_ext
    · simp [pureStep, hpc]
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp [pureStep, hpc]
      · simp [pureStep, hpc, hjp]
  | delay d =>
    cases d with
    | zero =>
      by_cases hx : c.x = some p
      · apply coreState_ext
        · simp [pureStep, hpc, hx]
        · intro j
          by_cases hjp : j = p
          · subst hjp; simp [pureStep, hpc, hx]
          · simp [pureStep, hpc, hx, hjp]
      · apply coreState_ext
        · simp [pureStep, hpc, hx]
        · intro j
          by_cases hjp : j = p
          · subst hjp; simp [pureStep, hpc, hx]
          · simp [pureStep, hpc, hx, hjp]
    | succ d => exact False.elim (hnd d hpc)
  | ready =>
    apply coreState_ext
    · simp [pureStep, hpc]
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp [pureStep, hpc]
      · simp [pureStep, hpc, hjp]
  | crit =>
    apply coreState_ext
    · simp [pureStep, hpc]
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp [pureStep, hpc]
      · simp [pureStep, hpc, hjp]
  | releasing =>
    apply coreState_ext
    · simp [pureStep, hpc]
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp [pureStep, hpc]
      · simp [pureStep, hpc, hjp]
  | returning =>
    apply coreState_ext
    · simp [pureStep, hpc]
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp [pureStep, hpc]
      · simp [pureStep, hpc, hjp]

end LiftHelpers

section TimedCheckExecLemmas

private lemma step_tick_inv {P : Params} {n : ℕ} {s s' : State n} {t : ℝ}
    (h : Step P s (.tick t) s') :
    s.now ≤ t ∧
    (∀ j, (s.core.pc j).isControlled → t ≤ s.last j + phaseUpper P (s.core.pc j)) ∧
    s' = { s with now := t } := by
  cases h with
  | tick _ hmono hupper => exact ⟨hmono, hupper, rfl⟩

private lemma step_proc_inv {P : Params} {n : ℕ} {s s' : State n} {i : Fin n}
    (h : Step P s (.proc i) s') :
    ((s.core.pc i).isControlled → s.last i + phaseLower P (s.core.pc i) ≤ s.now) ∧
    s' = { core := pureStep 1 s.core i, now := s.now, last := Function.update s.last i s.now } := by
  cases h with
  | proc _ hlower => exact ⟨hlower, rfl⟩

private lemma step_now_le {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (hstep : Step P s e s') : s.now ≤ s'.now := by
  cases hstep with
  | tick _ hmono _ => exact hmono
  | proc => exact le_refl _

private lemma Exec.time_mono {P : Params} {n : ℕ} (E : Exec P n) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    (E.state m₁).now ≤ (E.state m₂).now := by
  have aux : ∀ d, (E.state m₁).now ≤ (E.state (m₁ + d)).now := by
    intro d
    induction d with
    | zero => exact le_refl _
    | succ d ih => exact le_trans ih (step_now_le (E.step_valid (m₁ + d)))
  have hm : m₂ = m₁ + (m₂ - m₁) := by omega
  rw [hm]
  exact aux (m₂ - m₁)

private lemma Exec.normalized {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    Normalized (E.state m) :=
  reachable_normalized (E.reachable m)

private lemma Exec.timingInv {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    TimingInv P (E.state m) :=
  reachable_timingInv (E.reachable m)

private lemma step_pc_last_of_ne_proc {P : Params} {n : ℕ} {s s' : State n} {e : Event n} {i : Fin n}
    (hstep : Step P s e s') (hne : e ≠ .proc i) :
    s'.core.pc i = s.core.pc i ∧ s'.last i = s.last i := by
  cases hstep with
  | tick => exact ⟨rfl, rfl⟩
  | proc p _ =>
    have hip : i ≠ p := by
      intro h
      exact hne (by rw [h])
    refine ⟨pureStep_pc_ne 1 s.core p i hip, ?_⟩
    simp [hip]

private lemma exec_pc_last_const {P : Params} {n : ℕ} (E : Exec P n) (i : Fin n) {m u : ℕ}
    (hle : m ≤ u) (hno : ∀ t, m ≤ t → t < u → E.event t ≠ .proc i) :
    (E.state u).core.pc i = (E.state m).core.pc i ∧
    (E.state u).last i = (E.state m).last i := by
  have aux : ∀ d, (∀ t, m ≤ t → t < m + d → E.event t ≠ .proc i) →
      (E.state (m + d)).core.pc i = (E.state m).core.pc i ∧
      (E.state (m + d)).last i = (E.state m).last i := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hno'
      have hprev := ih (fun t h1 h2 => hno' t h1 (by omega))
      have hstep := step_pc_last_of_ne_proc (E.step_valid (m + d))
        (hno' (m + d) (by omega) (by omega))
      exact ⟨hstep.1.trans hprev.1, hstep.2.trans hprev.2⟩
  have hu : u = m + (u - m) := by omega
  rw [hu]
  exact aux (u - m) (fun t h1 h2 => hno t h1 (by omega))

/-- Every controlled process in a time-divergent timer-check execution must take a
future `.proc` step. -/
private lemma exists_future_proc_of_controlled {P : Params} {n : ℕ} (E : Exec P n)
    (m : ℕ) (i : Fin n) (hctrl : ((E.state m).core.pc i).isControlled) :
    ∃ r, m ≤ r ∧ E.event r = .proc i := by
  by_contra hno
  have hall : ∀ t, m ≤ t → E.event t ≠ .proc i := by
    intro t ht heq
    exact hno ⟨t, ht, heq⟩
  rcases E.time_diverges ((E.state m).last i + phaseUpper P ((E.state m).core.pc i)) with
    ⟨m₁, hm₁⟩
  let m₂ := max m m₁
  have hm_le : m ≤ m₂ := le_max_left m m₁
  have hm₁_le : m₁ ≤ m₂ := le_max_right m m₁
  have hconst := exec_pc_last_const E i hm_le (fun t ht _ => hall t ht)
  have hdead := (E.timingInv m₂).deadline i (by rw [hconst.1]; exact hctrl)
  rw [hconst.1, hconst.2] at hdead
  have hmono : (E.state m₁).now ≤ (E.state m₂).now := E.time_mono hm₁_le
  exact lt_irrefl _ (lt_of_lt_of_le hm₁ (le_trans hmono hdead))

/-- Least index `r ≥ m` where process `i` executes `.proc i` (defaulting to `m` if absent). -/
private noncomputable def nextProc {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n) : ℕ := by
  classical
  exact if h : ∃ r, m ≤ r ∧ E.event r = .proc i then
    Classical.choose (exists_least_nat h)
  else
    m

private lemma nextProc_spec {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n)
    (h : ∃ r, m ≤ r ∧ E.event r = .proc i) :
    m ≤ nextProc E m i ∧
    E.event (nextProc E m i) = .proc i ∧
    ∀ u, m ≤ u → u < nextProc E m i → E.event u ≠ .proc i := by
  unfold nextProc
  rw [dite_eq_left h]
  have hspec := Classical.choose_spec (exists_least_nat h)
  refine ⟨hspec.1.1, hspec.1.2, ?_⟩
  intro u hmu hlt heq
  exact hspec.2 u hlt ⟨hmu, heq⟩

private lemma nextProc_eq_of_spec {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n) {r : ℕ}
    (hmr : m ≤ r) (he : E.event r = .proc i)
    (hmin : ∀ u, m ≤ u → u < r → E.event u ≠ .proc i) :
    nextProc E m i = r := by
  have hex : ∃ r', m ≤ r' ∧ E.event r' = .proc i := ⟨r, hmr, he⟩
  have hspec := nextProc_spec E m i hex
  apply least_nat_unique (Q := fun u => m ≤ u ∧ E.event u = .proc i)
  · exact ⟨⟨hspec.1, hspec.2.1⟩, fun u hlt hu => hspec.2.2 u hu.1 hlt hu.2⟩
  · exact ⟨⟨hmr, he⟩, fun u hlt hu => hmin u hu.1 hlt hu.2⟩

private lemma nextProc_eq_self {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n)
    (he : E.event m = .proc i) :
    nextProc E m i = m :=
  nextProc_eq_of_spec E m i (le_refl m) he (fun _ h1 h2 => by omega)

private lemma nextProc_succ_of_ne {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n)
    (h : ∃ r, m ≤ r ∧ E.event r = .proc i) (hne : E.event m ≠ .proc i) :
    nextProc E (m + 1) i = nextProc E m i := by
  have hspec := nextProc_spec E m i h
  have hne_idx : nextProc E m i ≠ m := by
    intro heq
    exact hne (by rw [← heq]; exact hspec.2.1)
  have hm1 : m + 1 ≤ nextProc E m i := by omega
  exact nextProc_eq_of_spec E (m + 1) i hm1 hspec.2.1
    (fun u h1 h2 => hspec.2.2 u (by omega) h2)

/-- Timestamp of process `i`'s next `.proc` event at or after `m`. -/
private noncomputable def checkTime {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n) : ℝ :=
  (E.state (nextProc E m i)).now

private lemma delay_checkTime_bounds {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n)
    (hdel : (E.state m).core.pc i = .delay 0) :
    m ≤ nextProc E m i ∧
    (E.state m).now ≤ checkTime E m i ∧
    (P.k : ℝ) * P.a ≤ checkTime E m i - (E.state m).last i ∧
    checkTime E m i - (E.state m).last i ≤ (P.k : ℝ) * P.b := by
  have hctrl : ((E.state m).core.pc i).isControlled := by rw [hdel]; trivial
  have hex : ∃ r, m ≤ r ∧ E.event r = .proc i :=
    exists_future_proc_of_controlled E m i hctrl
  have hspec := nextProc_spec E m i hex
  set r := nextProc E m i
  have hconst := exec_pc_last_const E i hspec.1 hspec.2.2
  have hstep_r : Step P (E.state r) (.proc i) (E.state (r + 1)) := by
    rw [← hspec.2.1]
    exact E.step_valid r
  have hlow := (step_proc_inv hstep_r).1 (by rw [hconst.1, hdel]; trivial)
  rw [hconst.1, hconst.2, hdel] at hlow
  simp only [phaseLower] at hlow
  have hhi := (E.timingInv r).deadline i (by rw [hconst.1, hdel]; trivial)
  rw [hconst.1, hconst.2, hdel] at hhi
  simp only [phaseUpper] at hhi
  refine ⟨hspec.1, E.time_mono hspec.1, ?_, ?_⟩
  · rw [add_comm] at hlow
    exact le_sub_iff_add_le.mpr hlow
  · rw [add_comm] at hhi
    exact sub_le_iff_le_add.mpr hhi

private lemma tick_le_checkTime {P : Params} {n : ℕ} (E : Exec P n) {m : ℕ} {t : ℝ}
    (he : E.event m = .tick t) (j : Fin n) (hdel : (E.state m).core.pc j = .delay 0) :
    t ≤ checkTime E m j ∧ checkTime E (m + 1) j = checkTime E m j := by
  have hctrl : ((E.state m).core.pc j).isControlled := by rw [hdel]; trivial
  have hex := exists_future_proc_of_controlled E m j hctrl
  have hne : E.event m ≠ .proc j := by
    rw [he]
    intro h
    cases h
  have hnp : nextProc E (m + 1) j = nextProc E m j := nextProc_succ_of_ne E m j hex hne
  have hspec := nextProc_spec E m j hex
  have hne_idx : nextProc E m j ≠ m := by
    intro heq
    exact hne (by rw [← heq]; exact hspec.2.1)
  have hm1 : m + 1 ≤ nextProc E m j := by omega
  have hstep : Step P (E.state m) (.tick t) (E.state (m + 1)) := by
    rw [← he]
    exact E.step_valid m
  have hnow : (E.state (m + 1)).now = t := by
    rw [(step_tick_inv hstep).2.2]
  have hmono : t ≤ checkTime E m j := by
    rw [← hnow]
    exact E.time_mono hm1
  have hct : checkTime E (m + 1) j = checkTime E m j := by
    unfold checkTime
    rw [hnp]
  exact ⟨hmono, hct⟩

end TimedCheckExecLemmas

section CalendarSlots

/-- Uniform spacing `(C - W) / k` between consecutive post-write calendar slots. -/
private noncomputable def delta (P : Params) (W C : ℝ) : ℝ :=
  (C - W) / (P.k : ℝ)

/-- The `j`-th calendar timestamp `W + j * (C - W) / k` for a delayed process. -/
private noncomputable def slot (P : Params) (W C : ℝ) (j : ℕ) : ℝ :=
  W + (j : ℝ) * delta P W C

private lemma k_mul_delta (P : Params) (W C : ℝ) :
    (P.k : ℝ) * delta P W C = C - W := by
  unfold delta
  have hk : (P.k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast P.hk)
  rw [div_eq_mul_inv, mul_comm (C - W), ← mul_assoc, ← div_eq_mul_inv, div_self hk, one_mul]

private lemma delta_ge_a (P : Params) {W C : ℝ} (hlo : (P.k : ℝ) * P.a ≤ C - W) :
    P.a ≤ delta P W C := by
  have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.hk
  exact le_of_mul_le_mul_left (by rw [k_mul_delta]; exact hlo) hk

private lemma delta_le_b (P : Params) {W C : ℝ} (hhi : C - W ≤ (P.k : ℝ) * P.b) :
    delta P W C ≤ P.b := by
  have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.hk
  exact le_of_mul_le_mul_left (by rw [k_mul_delta]; exact hhi) hk

private lemma delta_pos (P : Params) {W C : ℝ} (hlo : (P.k : ℝ) * P.a ≤ C - W) :
    0 < delta P W C :=
  lt_of_lt_of_le P.ha (delta_ge_a P hlo)

@[simp] lemma slot_zero (P : Params) (W C : ℝ) : slot P W C 0 = W := by
  simp [slot]

private lemma slot_succ (P : Params) (W C : ℝ) (j : ℕ) :
    slot P W C (j + 1) = slot P W C j + delta P W C := by
  unfold slot
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]

private lemma slot_k (P : Params) (W C : ℝ) : slot P W C P.k = C := by
  unfold slot
  rw [k_mul_delta, add_comm, sub_add_cancel]

private lemma slot_strictMono (P : Params) {W C : ℝ} (hδ : 0 < delta P W C)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂) :
    slot P W C j₁ < slot P W C j₂ := by
  have hj : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hlt
  unfold slot
  exact add_lt_add_right (mul_lt_mul_of_pos_right hj hδ) W

private lemma slot_step_ge_a (P : Params) {W C : ℝ} (hlo : (P.k : ℝ) * P.a ≤ C - W) (j : ℕ) :
    slot P W C j + P.a ≤ slot P W C (j + 1) := by
  rw [slot_succ]
  exact add_le_add_right (delta_ge_a P hlo) _

private lemma slot_step_le_b (P : Params) {W C : ℝ} (hhi : C - W ≤ (P.k : ℝ) * P.b) (j : ℕ) :
    slot P W C (j + 1) ≤ slot P W C j + P.b := by
  rw [slot_succ]
  exact add_le_add_right (delta_le_b P hhi) _

end CalendarSlots

section BlockReplay

/-- Boundary matching invariant relating a counted state `s` to the timer-check state
`E.state m`. Every delayed process `i` sits at `.delay d` (`d ≤ k - 1`) with `s.last i`
at its `k - 1 - d`-th calendar slot and, while `d > 0`, `s.now` strictly before its
next due slot `k - d`. -/
private structure MatchInv {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (s : State n) : Prop where
  core_eq : normCore s.core = (E.state m).core
  now_eq : s.now = (E.state m).now
  non_delay : ∀ i, (∀ d, (E.state m).core.pc i ≠ .delay d) →
    s.core.pc i = (E.state m).core.pc i ∧ s.last i = (E.state m).last i
  delay_spec : ∀ i, (E.state m).core.pc i = .delay 0 →
    ∃ d, d ≤ P.k - 1 ∧
      s.core.pc i = .delay d ∧
      s.last i = slot P ((E.state m).last i) (checkTime E m i) (P.k - 1 - d) ∧
      (0 < d → s.now < slot P ((E.state m).last i) (checkTime E m i) (P.k - d))

private lemma matchInv_init {P : Params} {n : ℕ} (E : Exec P n) :
    MatchInv E 0 (State.init n) where
  core_eq := by
    rw [E.init_eq]
    apply coreState_ext
    · rfl
    · intro i; simp [State.init, CoreState.init]
  now_eq := by rw [E.init_eq]
  non_delay := by
    intro i _
    rw [E.init_eq]
    exact ⟨rfl, rfl⟩
  delay_spec := by
    intro i hdel
    rw [E.init_eq] at hdel
    simp [State.init, CoreState.init] at hdel

/-- Nonempty finite counted-model replay block corresponding to a single transition
`m → m + 1` of `E`, preserving `MatchInv` and exact non-noop / visible emissions. -/
private structure StepBlock {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (s : State n) where
  sNext : State n
  invNext : MatchInv E (m + 1) sNext
  len : ℕ
  len_pos : 0 < len
  st : ℕ → State n
  ev : ℕ → Event n
  st_zero : st 0 = s
  st_end : st len = sNext
  valid : ∀ j < len, Fischer.Step P (st j) (ev j) (st (j + 1))
  actions_eq :
    (List.range len).filterMap (fun j => stepAction (st j) (ev j)) =
      (stepAction (E.state m) (E.event m)).toList
  visible_eq :
    (List.range len).filterMap (fun j => stepVisible (st j) (ev j)) =
      (stepVisible (E.state m) (E.event m)).toList

/-- Intermediate invariant maintained while replaying a `.tick t` transition of `E`. -/
private structure TickInv {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (t : ℝ) (u : State n) : Prop where
  core_eq : normCore u.core = (E.state m).core
  now_le : u.now ≤ t
  non_delay : ∀ i, (∀ d, (E.state m).core.pc i ≠ .delay d) →
    u.core.pc i = (E.state m).core.pc i ∧ u.last i = (E.state m).last i
  delay_spec : ∀ i, (E.state m).core.pc i = .delay 0 →
    ∃ d, d ≤ P.k - 1 ∧
      u.core.pc i = .delay d ∧
      u.last i = slot P ((E.state m).last i) (checkTime E m i) (P.k - 1 - d) ∧
      u.now ≤ slot P ((E.state m).last i) (checkTime E m i) (P.k - d)

private lemma tickInv_of_matchInv {P : Params} {n : ℕ} (E : Exec P n) {m : ℕ} {t : ℝ} {s : State n}
    (he : E.event m = .tick t) (hinv : MatchInv E m s) :
    TickInv E m t s := by
  have hstep : Step P (E.state m) (.tick t) (E.state (m + 1)) := by
    rw [← he]; exact E.step_valid m
  have hmono : (E.state m).now ≤ t := (step_tick_inv hstep).1
  refine ⟨hinv.core_eq, by rw [hinv.now_eq]; exact hmono, hinv.non_delay, ?_⟩
  intro i hdel
  rcases hinv.delay_spec i hdel with ⟨d, hdle, hpc, hlast, hlt⟩
  refine ⟨d, hdle, hpc, hlast, ?_⟩
  cases d with
  | zero =>
    have hb := delay_checkTime_bounds E m i hdel
    simpa [Nat.sub_zero, slot_k, hinv.now_eq] using hb.2.1
  | succ d' =>
    exact le_of_lt (hlt (Nat.succ_pos d'))

/-- Process `i` has a pending counted no-op scheduled at or before `t`. -/
private def IsDue {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (t : ℝ) (u : State n) (i : Fin n) : Prop :=
  (E.state m).core.pc i = .delay 0 ∧
  ∃ d, u.core.pc i = .delay (d + 1) ∧
    slot P ((E.state m).last i) (checkTime E m i) (P.k - (d + 1)) ≤ t

/-- Next scheduled calendar timestamp for process `i` in state `u`. -/
private noncomputable def dueTime {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (u : State n)
    (i : Fin n) : ℝ :=
  slot P ((E.state m).last i) (checkTime E m i) (P.k - pcDelay (u.core.pc i))

/-- Base case of tick replay: when no remaining no-op is due at or before `t`,
a single counted `.tick t` finishes the block and restores strict `MatchInv`. -/
private lemma replayTick_base {P : Params} {n : ℕ} (E : Exec P n) {m : ℕ} {t : ℝ} {u : State n}
    (he : E.event m = .tick t) (hinv : TickInv E m t u)
    (hnone : ¬ ∃ i, IsDue E m t u i) :
    Nonempty (StepBlock E m u) := by
  have hstepE : Step P (E.state m) (.tick t) (E.state (m + 1)) := by
    rw [← he]; exact E.step_valid m
  rcases step_tick_inv hstepE with ⟨_, hupperE, hnextE⟩
  let u' : State n := { u with now := t }
  have htick : Fischer.Step P u (.tick t) u' := by
    refine Fischer.Step.tick u t hinv.now_le ?_
    intro j hj
    have hjE : ((E.state m).core.pc j).isControlled := by
      have hpc : (E.state m).core.pc j = normPC (u.core.pc j) := by
        rw [← hinv.core_eq]; rfl
      rw [hpc, normPC_isControlled]
      exact hj
    by_cases hdel : (E.state m).core.pc j = .delay 0
    · rcases hinv.delay_spec j hdel with ⟨d, hdle, hpc, hlast, _⟩
      have hb := delay_checkTime_bounds E m j hdel
      have htc := tick_le_checkTime E he j hdel
      cases d with
      | zero =>
        rw [hlast]
        have hstepb : slot P ((E.state m).last j) (checkTime E m j) ((P.k - 1) + 1) ≤
            slot P ((E.state m).last j) (checkTime E m j) (P.k - 1) + P.b :=
          slot_step_le_b P hb.2.2.2 (P.k - 1)
        rw [P.k_sub_one_add_one, slot_k] at hstepb
        simpa [Nat.sub_zero] using le_trans htc.1 hstepb
      | succ d' =>
        have hgt : t < slot P ((E.state m).last j) (checkTime E m j) (P.k - (d' + 1)) := by
          rcases le_or_gt (slot P ((E.state m).last j) (checkTime E m j) (P.k - (d' + 1))) t with
            hle | hlt
          · exact False.elim (hnone ⟨j, hdel, d', hpc, hle⟩)
          · exact hlt
        have hidx : (P.k - 1 - (d' + 1)) + 1 = P.k - (d' + 1) := by
          have := P.hk; omega
        have hstepb := slot_step_le_b P hb.2.2.2 (P.k - 1 - (d' + 1))
        rw [hidx, ← hlast] at hstepb
        exact le_trans (le_of_lt hgt) hstepb
    · have hnd : ∀ d, (E.state m).core.pc j ≠ .delay d := by
        intro d hd
        have hd0 : d = 0 := E.normalized m j d hd
        subst hd0
        exact hdel hd
      have hlast : u.last j = (E.state m).last j := (hinv.non_delay j hnd).2
      have hup := hupperE j hjE
      rw [phaseUpper_non_delay P hnd, ← hlast] at hup
      exact hup
  have hinv' : MatchInv E (m + 1) u' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnextE]; exact hinv.core_eq
    · rw [hnextE]
    · intro i hnd
      rw [hnextE] at hnd ⊢
      exact hinv.non_delay i hnd
    · intro i hdel'
      rw [hnextE] at hdel' ⊢
      have hdel : (E.state m).core.pc i = .delay 0 := hdel'
      have htc := tick_le_checkTime E he i hdel
      rcases hinv.delay_spec i hdel with ⟨d, hdle, hpc, hlast, _⟩
      refine ⟨d, hdle, hpc, by rw [htc.2]; exact hlast, ?_⟩
      intro hdpos
      cases d with
      | zero => omega
      | succ d' =>
        rw [htc.2]
        rcases le_or_gt (slot P ((E.state m).last i) (checkTime E m i) (P.k - (d' + 1))) t with
          hle | hlt
        · exact False.elim (hnone ⟨i, hdel, d', hpc, hle⟩)
        · exact hlt
  refine ⟨{
    sNext := u'
    invNext := hinv'
    len := 1
    len_pos := Nat.zero_lt_one
    st := fun j => if j = 0 then u else u'
    ev := fun _ => .tick t
    st_zero := rfl
    st_end := rfl
    valid := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact htick
    actions_eq := by
      rw [filterMap_range_one, he]
      rfl
    visible_eq := by
      rw [filterMap_range_one, he]
      rfl
  }⟩

/-- Inductive step of tick replay: fire an earliest due no-op via `.tick t₁` followed
by `.proc i₀`, preserving `TickInv`, emitting no non-noop action, and strictly
decreasing `totalDelay`. -/
private lemma replayTick_step_one {P : Params} {n : ℕ} (E : Exec P n) {m : ℕ} {t : ℝ} {u : State n}
    (he : E.event m = .tick t) (hinv : TickInv E m t u)
    (hdue : ∃ i, IsDue E m t u i) :
    ∃ (t₁ : ℝ) (i₀ : Fin n) (u₁ u₂ : State n),
      Fischer.Step P u (.tick t₁) u₁ ∧
      Fischer.Step P u₁ (.proc i₀) u₂ ∧
      stepAction u (.tick t₁) = none ∧
      stepAction u₁ (.proc i₀) = none ∧
      stepVisible u (.tick t₁) = none ∧
      stepVisible u₁ (.proc i₀) = none ∧
      TickInv E m t u₂ ∧
      totalDelay u₂.core < totalDelay u.core := by
  have hstepE : Step P (E.state m) (.tick t) (E.state (m + 1)) := by
    rw [← he]; exact E.step_valid m
  rcases step_tick_inv hstepE with ⟨_, hupperE, _⟩
  rcases exists_min_fin (IsDue E m t u) (dueTime E m u) hdue with ⟨i₀, hi₀, hmin⟩
  rcases hi₀ with ⟨hdel₀, d₀, hpc₀, ht₁_le_t⟩
  rcases hinv.delay_spec i₀ hdel₀ with ⟨d_inv, hd_inv_le, hpc_inv, hlast_inv, hnow_inv⟩
  have hd_eq : d_inv = d₀ + 1 := PC.delay.inj (hpc_inv.symm.trans hpc₀)
  subst hd_eq
  have hb₀ := delay_checkTime_bounds E m i₀ hdel₀
  let t₁ : ℝ := dueTime E m u i₀
  have ht₁_eq : t₁ = slot P ((E.state m).last i₀) (checkTime E m i₀) (P.k - (d₀ + 1)) := by
    unfold t₁ dueTime
    rw [hpc₀]
    rfl
  have hnow_le_t₁ : u.now ≤ t₁ := by rw [ht₁_eq]; exact hnow_inv
  have ht₁_le_t' : t₁ ≤ t := by rw [ht₁_eq]; exact ht₁_le_t
  let u₁ : State n := { u with now := t₁ }
  let u₂ : State n :=
    { core := pureStep P.k u.core i₀
      now := t₁
      last := Function.update u.last i₀ t₁ }
  have htick : Fischer.Step P u (.tick t₁) u₁ := by
    refine Fischer.Step.tick u t₁ hnow_le_t₁ ?_
    intro j hj
    have hjE : ((E.state m).core.pc j).isControlled := by
      have hpc : (E.state m).core.pc j = normPC (u.core.pc j) := by
        rw [← hinv.core_eq]; rfl
      rw [hpc, normPC_isControlled]
      exact hj
    by_cases hdel : (E.state m).core.pc j = .delay 0
    · rcases hinv.delay_spec j hdel with ⟨d, hdle, hpc, hlast, _⟩
      have hb := delay_checkTime_bounds E m j hdel
      have htc := tick_le_checkTime E he j hdel
      cases d with
      | zero =>
        rw [hlast]
        have hstepb := slot_step_le_b P hb.2.2.2 (P.k - 1)
        rw [P.k_sub_one_add_one, slot_k] at hstepb
        simpa [Nat.sub_zero] using le_trans ht₁_le_t' (le_trans htc.1 hstepb)
      | succ d' =>
        have ht₁_le_slot :
            t₁ ≤ slot P ((E.state m).last j) (checkTime E m j) (P.k - (d' + 1)) := by
          rcases le_or_gt (slot P ((E.state m).last j) (checkTime E m j) (P.k - (d' + 1))) t with
            hle | hlt
          · have hminj := hmin j ⟨hdel, d', hpc, hle⟩
            have hduej : dueTime E m u j =
                slot P ((E.state m).last j) (checkTime E m j) (P.k - (d' + 1)) := by
              unfold dueTime; rw [hpc]; rfl
            rw [← hduej]
            exact hminj
          · exact le_trans ht₁_le_t' (le_of_lt hlt)
        have hidx : (P.k - 1 - (d' + 1)) + 1 = P.k - (d' + 1) := by
          have := P.hk; omega
        have hstepb := slot_step_le_b P hb.2.2.2 (P.k - 1 - (d' + 1))
        rw [hidx, ← hlast] at hstepb
        exact le_trans ht₁_le_slot hstepb
    · have hnd : ∀ d, (E.state m).core.pc j ≠ .delay d := by
        intro d hd
        have hd0 : d = 0 := E.normalized m j d hd
        subst hd0
        exact hdel hd
      have hlast : u.last j = (E.state m).last j := (hinv.non_delay j hnd).2
      have hup := hupperE j hjE
      rw [phaseUpper_non_delay P hnd, ← hlast] at hup
      exact le_trans ht₁_le_t' hup
  have hproc : Fischer.Step P u₁ (.proc i₀) u₂ := by
    refine Fischer.Step.proc u₁ i₀ ?_
    intro _
    change u.last i₀ + P.a ≤ t₁
    rw [hlast_inv, ht₁_eq]
    have hidx : (P.k - 1 - (d₀ + 1)) + 1 = P.k - (d₀ + 1) := by
      have := P.hk; omega
    have hstepa := slot_step_ge_a P hb₀.2.2.1 (P.k - 1 - (d₀ + 1))
    rw [hidx] at hstepa
    exact hstepa
  have hact₁ : stepAction u₁ (.proc i₀) = none := by
    change (match localAction u.core i₀ with | .noop => none | a => some (t₁, i₀, a)) = none
    simp [localAction, hpc₀]
  have hvis₁ : stepVisible u₁ (.proc i₀) = none := by
    change (match visibleOfLocal (localAction u.core i₀) with
      | some a => some (t₁, i₀, a) | none => none) = none
    simp [localAction, hpc₀]
  have hinv₂ : TickInv E m t u₂ := by
    refine ⟨?_, ht₁_le_t', ?_, ?_⟩
    · have hnorm : normCore u₂.core = normCore u.core := by
        apply coreState_ext
        · simp [u₂, pureStep, hpc₀]
        · intro j
          by_cases hj : j = i₀
          · subst hj; simp [u₂, pureStep, hpc₀]
          · simp [u₂, pureStep, hpc₀, hj]
      exact hnorm.trans hinv.core_eq
    · intro j hnd
      have hjne : j ≠ i₀ := by
        intro heq
        subst heq
        exact hnd 0 hdel₀
      have hpcj : u₂.core.pc j = u.core.pc j := pureStep_pc_ne P.k u.core i₀ j hjne
      have hlastj : u₂.last j = u.last j := by simp [u₂, hjne]
      rw [hpcj, hlastj]
      exact hinv.non_delay j hnd
    · intro j hdel
      by_cases hj : j = i₀
      · subst hj
        refine ⟨d₀, by omega, ?_, ?_, ?_⟩
        · simp [u₂, pureStep, hpc₀]
        · have hidx : P.k - (d₀ + 1) = P.k - 1 - d₀ := by omega
          simp [u₂, ht₁_eq, hidx]
        · change t₁ ≤ slot P ((E.state m).last j) (checkTime E m j) (P.k - d₀)
          have hidx1 : P.k - (d₀ + 1) = P.k - 1 - d₀ := by omega
          have hidx2 : (P.k - 1 - d₀) + 1 = P.k - d₀ := by
            have := P.hk; omega
          rw [ht₁_eq, hidx1, ← hidx2, slot_succ]
          exact le_add_iff_nonneg_right _ |>.mpr (le_of_lt (delta_pos P hb₀.2.2.1))
      · have hpcj : u₂.core.pc j = u.core.pc j := pureStep_pc_ne P.k u.core i₀ j hj
        have hlastj : u₂.last j = u.last j := by simp [u₂, hj]
        rcases hinv.delay_spec j hdel with ⟨d, hdle, hpc, hlast, _⟩
        refine ⟨d, hdle, by rw [hpcj]; exact hpc, by rw [hlastj]; exact hlast, ?_⟩
        change t₁ ≤ slot P ((E.state m).last j) (checkTime E m j) (P.k - d)
        cases d with
        | zero =>
          have htc := tick_le_checkTime E he j hdel
          simpa [Nat.sub_zero, slot_k] using le_trans ht₁_le_t' htc.1
        | succ d' =>
          rcases le_or_gt (slot P ((E.state m).last j) (checkTime E m j) (P.k - (d' + 1))) t with
            hle | hlt
          · have hminj := hmin j ⟨hdel, d', hpc, hle⟩
            have hduej : dueTime E m u j =
                slot P ((E.state m).last j) (checkTime E m j) (P.k - (d' + 1)) := by
              unfold dueTime; rw [hpc]; rfl
            rw [← hduej]
            exact hminj
          · exact le_trans ht₁_le_t' (le_of_lt hlt)
  have hdec : totalDelay u₂.core < totalDelay u.core := by
    have hfun :
        (fun i => pcDelay (u₂.core.pc i)) =
          Function.update (fun i => pcDelay (u.core.pc i)) i₀ d₀ := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [u₂, pureStep, hpc₀, pcDelay]
      · simp [u₂, pureStep, hpc₀, hi]
    have hlt : d₀ < pcDelay (u.core.pc i₀) := by
      rw [hpc₀]
      simp [pcDelay]
    unfold totalDelay
    rw [hfun]
    exact sumFin_update_lt _ i₀ d₀ hlt
  exact ⟨t₁, i₀, u₁, u₂, htick, hproc, rfl, hact₁, rfl, hvis₁, hinv₂, hdec⟩

/-- Prepend two silent (zero-action, zero-visible) transitions to an existing `StepBlock`. -/
private def prependTwoSilent {P : Params} {n : ℕ} {E : Exec P n} {m : ℕ}
    {u u₁ u₂ : State n} {e₀ e₁ : Event n}
    (hstep₀ : Fischer.Step P u e₀ u₁)
    (hstep₁ : Fischer.Step P u₁ e₁ u₂)
    (hact₀ : stepAction u e₀ = none)
    (hact₁ : stepAction u₁ e₁ = none)
    (hvis₀ : stepVisible u e₀ = none)
    (hvis₁ : stepVisible u₁ e₁ = none)
    (blk : StepBlock E m u₂) : StepBlock E m u where
  sNext := blk.sNext
  invNext := blk.invNext
  len := blk.len + 2
  len_pos := by omega
  st := fun j =>
    match j with
    | 0 => u
    | 1 => u₁
    | j' + 2 => blk.st j'
  ev := fun j =>
    match j with
    | 0 => e₀
    | 1 => e₁
    | j' + 2 => blk.ev j'
  st_zero := rfl
  st_end := blk.st_end
  valid := by
    intro j hj
    match j with
    | 0 => exact hstep₀
    | 1 =>
      change Fischer.Step P u₁ e₁ (blk.st 0)
      rw [blk.st_zero]
      exact hstep₁
    | j' + 2 =>
      exact blk.valid j' (by omega)
  actions_eq := by
    rw [filterMap_range_succ_none _ (blk.len + 1) hact₀]
    rw [filterMap_range_succ_none _ blk.len hact₁]
    exact blk.actions_eq
  visible_eq := by
    rw [filterMap_range_succ_none _ (blk.len + 1) hvis₀]
    rw [filterMap_range_succ_none _ blk.len hvis₁]
    exact blk.visible_eq

private lemma exists_replayTick_aux {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (t : ℝ)
    (he : E.event m = .tick t) :
    ∀ N u, totalDelay u.core ≤ N → TickInv E m t u →
      Nonempty (StepBlock E m u) := by
  intro N
  induction N with
  | zero =>
    intro u hle hinv
    by_cases hdue : ∃ i, IsDue E m t u i
    · rcases replayTick_step_one E he hinv hdue with
        ⟨_, _, _, u₂, _, _, _, _, _, _, _, hdec⟩
      omega
    · exact replayTick_base E he hinv hdue
  | succ N ih =>
    intro u hle hinv
    by_cases hdue : ∃ i, IsDue E m t u i
    · rcases replayTick_step_one E he hinv hdue with
        ⟨t₁, i₀, u₁, u₂, hstep₀, hstep₁, hact₀, hact₁, hvis₀, hvis₁, hinv₂, hdec⟩
      rcases ih u₂ (by omega) hinv₂ with ⟨blk⟩
      exact ⟨prependTwoSilent hstep₀ hstep₁ hact₀ hact₁ hvis₀ hvis₁ blk⟩
    · exact replayTick_base E he hinv hdue

private lemma exists_replayTick {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (t : ℝ) (s : State n)
    (he : E.event m = .tick t) (hinv : MatchInv E m s) :
    Nonempty (StepBlock E m s) :=
  exists_replayTick_aux E m t he (totalDelay s.core) s (le_refl _)
    (tickInv_of_matchInv E he hinv)

/-- Replay a `.proc p` transition of `E` as a single counted `.proc p` step. -/
private lemma exists_replayProc {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (p : Fin n) (s : State n)
    (he : E.event m = .proc p) (hinv : MatchInv E m s) :
    Nonempty (StepBlock E m s) := by
  have hstepE : Step P (E.state m) (.proc p) (E.state (m + 1)) := by
    rw [← he]; exact E.step_valid m
  rcases step_proc_inv hstepE with ⟨hlowerE, hnextE⟩
  have hpc_p : s.core.pc p = (E.state m).core.pc p := by
    by_cases hdel : (E.state m).core.pc p = .delay 0
    · rcases hinv.delay_spec p hdel with ⟨d, hdle, hpc, _, hlt⟩
      have hb := delay_checkTime_bounds E m p hdel
      have hnp : nextProc E m p = m := nextProc_eq_self E m p he
      have hct : checkTime E m p = s.now := by
        unfold checkTime
        rw [hnp, hinv.now_eq]
      have hd0 : d = 0 := by
        by_contra hne
        have hdpos : 0 < d := by omega
        have h1 : s.now < slot P ((E.state m).last p) (checkTime E m p) (P.k - d) := hlt hdpos
        have hlt_idx : P.k - d < P.k := by
          have := P.hk; omega
        have h2 : slot P ((E.state m).last p) (checkTime E m p) (P.k - d) <
            slot P ((E.state m).last p) (checkTime E m p) P.k :=
          slot_strictMono P (delta_pos P hb.2.2.1) hlt_idx
        rw [slot_k] at h2
        exact (not_lt_of_ge (le_of_eq hct)) (lt_trans h1 h2)
      subst hd0
      rw [hpc, hdel]
    · have hnd : ∀ d, (E.state m).core.pc p ≠ .delay d := by
        intro d hd
        have hd0 : d = 0 := E.normalized m p d hd
        subst hd0
        exact hdel hd
      exact (hinv.non_delay p hnd).1
  let s' : State n :=
    { core := pureStep P.k s.core p
      now := s.now
      last := Function.update s.last p s.now }
  have hproc : Fischer.Step P s (.proc p) s' := by
    refine Fischer.Step.proc s p ?_
    intro hctrl
    by_cases hdel : (E.state m).core.pc p = .delay 0
    · rcases hinv.delay_spec p hdel with ⟨d, _, hpc, hlast, _⟩
      have hd0 : d = 0 := PC.delay.inj (hpc.symm.trans (hpc_p.trans hdel))
      subst hd0
      have hb := delay_checkTime_bounds E m p hdel
      have hnp : nextProc E m p = m := nextProc_eq_self E m p he
      have hct : checkTime E m p = s.now := by
        unfold checkTime
        rw [hnp, hinv.now_eq]
      rw [hlast]
      have hstepa := slot_step_ge_a P hb.2.2.1 (P.k - 1)
      rw [P.k_sub_one_add_one, slot_k] at hstepa
      rw [Nat.sub_zero, ← hct]
      exact hstepa
    · have hnd : ∀ d, (E.state m).core.pc p ≠ .delay d := by
        intro d hd
        have hd0 : d = 0 := E.normalized m p d hd
        subst hd0
        exact hdel hd
      have hlast : s.last p = (E.state m).last p := (hinv.non_delay p hnd).2
      have hctrlE : ((E.state m).core.pc p).isControlled := by rw [← hpc_p]; exact hctrl
      have hlo := hlowerE hctrlE
      rw [phaseLower_non_delay P hnd, ← hlast, ← hinv.now_eq] at hlo
      exact hlo
  have hnd_s_p : ∀ d, s.core.pc p ≠ .delay (d + 1) := by
    intro d hd
    rw [hpc_p] at hd
    have h0 := E.normalized m p (d + 1) hd
    omega
  have hcore' : normCore s'.core = (E.state (m + 1)).core := by
    rw [hnextE]
    change normCore (pureStep P.k s.core p) = pureStep 1 (E.state m).core p
    rw [normCore_pureStep P.k s.core p hnd_s_p, hinv.core_eq]
  have hnow' : s'.now = (E.state (m + 1)).now := by
    rw [hnextE]
    exact hinv.now_eq
  have hinv' : MatchInv E (m + 1) s' := by
    refine ⟨hcore', hnow', ?_, ?_⟩
    · intro i hnd
      have hpci : s'.core.pc i = (E.state (m + 1)).core.pc i := by
        have hnormi : normPC (s'.core.pc i) = (E.state (m + 1)).core.pc i := by
          rw [← hcore']; rfl
        exact eq_of_normPC_eq_non_delay hnormi hnd
      refine ⟨hpci, ?_⟩
      by_cases hip : i = p
      · subst hip
        rw [hnextE]
        simp [s', hinv.now_eq]
      · rw [hnextE] at hnd ⊢
        have hpc_eq : (pureStep 1 (E.state m).core p).pc i = (E.state m).core.pc i :=
          pureStep_pc_ne 1 (E.state m).core p i hip
        have hnd_prev : ∀ d, (E.state m).core.pc i ≠ .delay d := by
          intro d hd
          exact hnd d (by rw [hpc_eq]; exact hd)
        simp [s', hip]
        exact (hinv.non_delay i hnd_prev).2
    · intro i hdel'
      by_cases hip : i = p
      · subst hip
        have hdel1 : (pureStep 1 (E.state m).core i).pc i = .delay 0 := by
          rw [hnextE] at hdel'; exact hdel'
        have hndE : ∀ d, (E.state m).core.pc i ≠ .delay (d + 1) := by
          intro d hd
          have h0 := E.normalized m i (d + 1) hd
          omega
        have hpoisedE : (E.state m).core.pc i = .poised :=
          poised_of_pureStep_one_delay hdel1 hndE
        have hpoisedS : s.core.pc i = .poised := hpc_p.trans hpoisedE
        have hlast_eq : (E.state (m + 1)).last i = s'.now := by
          rw [hnextE]
          simp [s', hinv.now_eq]
        have hb' := delay_checkTime_bounds E (m + 1) i hdel'
        refine ⟨P.k - 1, le_refl _, ?_, ?_, ?_⟩
        · simp [s', pureStep, hpoisedS]
        · have hidx0 : P.k - 1 - (P.k - 1) = 0 := by omega
          rw [hidx0, slot_zero, hlast_eq]
          simp [s']
        · intro _
          have hidx1 : P.k - (P.k - 1) = 1 := by
            have := P.hk; omega
          rw [hidx1, show (1 : ℕ) = 0 + 1 from rfl, slot_succ, slot_zero, hlast_eq]
          have hdelta := delta_pos P hb'.2.2.1
          rw [hlast_eq] at hdelta
          exact lt_add_of_pos_right s'.now hdelta
      · have hpc_eq : (E.state (m + 1)).core.pc i = (E.state m).core.pc i := by
          rw [hnextE]
          exact pureStep_pc_ne 1 (E.state m).core p i hip
        have hdel : (E.state m).core.pc i = .delay 0 := hpc_eq.symm.trans hdel'
        have hctrl : ((E.state m).core.pc i).isControlled := by rw [hdel]; trivial
        have hex := exists_future_proc_of_controlled E m i hctrl
        have hne_ev : E.event m ≠ .proc i := by
          rw [he]
          intro h
          exact hip (Event.proc.inj h).symm
        have hct : checkTime E (m + 1) i = checkTime E m i := by
          unfold checkTime
          rw [nextProc_succ_of_ne E m i hex hne_ev]
        have hlastE : (E.state (m + 1)).last i = (E.state m).last i := by
          rw [hnextE]; simp [hip]
        have hpcS : s'.core.pc i = s.core.pc i := pureStep_pc_ne P.k s.core p i hip
        have hlastS : s'.last i = s.last i := by simp [s', hip]
        rcases hinv.delay_spec i hdel with ⟨d, hdle, hpc, hlast, hlt⟩
        refine ⟨d, hdle, by rw [hpcS]; exact hpc, ?_, ?_⟩
        · rw [hlastS, hlastE, hct]; exact hlast
        · intro hdpos
          rw [hlastE, hct]
          exact hlt hdpos
  have hx_eq : s.core.x = (E.state m).core.x := by
    rw [← hinv.core_eq]; rfl
  have hloc : localAction s.core p = localAction (E.state m).core p :=
    localAction_congr hx_eq hpc_p
  have hact : stepAction s (.proc p) = stepAction (E.state m) (E.event m) := by
    rw [he]
    simp [stepAction, hloc, hinv.now_eq]
  have hvis : stepVisible s (.proc p) = stepVisible (E.state m) (E.event m) := by
    rw [he]
    simp [stepVisible, hloc, hinv.now_eq]
  refine ⟨{
    sNext := s'
    invNext := hinv'
    len := 1
    len_pos := Nat.zero_lt_one
    st := fun j => if j = 0 then s else s'
    ev := fun _ => .proc p
    st_zero := rfl
    st_end := rfl
    valid := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact hproc
    actions_eq := by
      rw [filterMap_range_one]
      exact congrArg Option.toList hact
    visible_eq := by
      rw [filterMap_range_one]
      exact congrArg Option.toList hvis
  }⟩

private lemma exists_stepBlock {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (s : State n)
    (hinv : MatchInv E m s) :
    Nonempty (StepBlock E m s) := by
  cases he : E.event m with
  | tick t => exact exists_replayTick E m t s he hinv
  | proc p => exact exists_replayProc E m p s he hinv

private noncomputable def chooseStepBlock {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (s : State n)
    (hinv : MatchInv E m s) : StepBlock E m s :=
  Classical.choice (exists_stepBlock E m s hinv)

/-- Sequence of counted-model boundary states matching `E.state m` for every `m`. -/
private noncomputable def boundary {P : Params} {n : ℕ} (E : Exec P n) :
    (m : ℕ) → { s : State n // MatchInv E m s }
  | 0 => ⟨State.init n, matchInv_init E⟩
  | m + 1 =>
    let prev := boundary E m
    let blk := chooseStepBlock E m prev.1 prev.2
    ⟨blk.sNext, blk.invNext⟩

/-- Finite replacement block chosen for transition `m → m + 1` of `E`. -/
private noncomputable def blockOf {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    StepBlock E m (boundary E m).1 :=
  chooseStepBlock E m (boundary E m).1 (boundary E m).2

end BlockReplay

section FlatteningAndLift

/-- Strictly increasing boundary index embedding mapping timed-check index `m`
into the flattened counted-model execution. -/
noncomputable def liftEmbed {P : Params} {n : ℕ} (E : Exec P n) : ℕ → ℕ
  | 0 => 0
  | m + 1 => liftEmbed E m + (blockOf E m).len

@[simp] lemma liftEmbed_zero {P : Params} {n : ℕ} (E : Exec P n) :
    liftEmbed E 0 = 0 := rfl

private lemma liftEmbed_succ {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    liftEmbed E (m + 1) = liftEmbed E m + (blockOf E m).len := rfl

private lemma liftEmbed_lt_succ {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    liftEmbed E m < liftEmbed E (m + 1) := by
  have hpos := (blockOf E m).len_pos
  rw [liftEmbed_succ]
  omega

private lemma liftEmbed_strictMono {P : Params} {n : ℕ} (E : Exec P n) :
    StrictMono (liftEmbed E) := by
  intro a b hab
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst h; exact liftEmbed_lt_succ E a
    · exact lt_trans (ih (by omega)) (liftEmbed_lt_succ E b)

private lemma liftEmbed_mono {P : Params} {n : ℕ} (E : Exec P n) {a b : ℕ} (hle : a ≤ b) :
    liftEmbed E a ≤ liftEmbed E b := by
  by_cases h : a = b
  · subst h; exact le_refl _
  · exact le_of_lt (liftEmbed_strictMono E (by omega))

private lemma liftEmbed_le_self {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    m ≤ liftEmbed E m := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih =>
    have hlt := liftEmbed_lt_succ E m
    omega

private lemma exists_block_idx {P : Params} {n : ℕ} (E : Exec P n) (k : ℕ) :
    ∃ m, liftEmbed E m ≤ k ∧ k < liftEmbed E (m + 1) := by
  have hex : ∃ m, k < liftEmbed E (m + 1) := ⟨k, by
    have h1 := liftEmbed_le_self E (k + 1)
    omega⟩
  rcases exists_least_nat hex with ⟨m, hlt, hmin⟩
  refine ⟨m, ?_, hlt⟩
  cases m with
  | zero => exact Nat.zero_le k
  | succ m =>
    by_contra hnot
    exact hmin m (Nat.lt_succ_self m) (by omega)

private lemma block_idx_unique {P : Params} {n : ℕ} (E : Exec P n) {k m₁ m₂ : ℕ}
    (h1 : liftEmbed E m₁ ≤ k ∧ k < liftEmbed E (m₁ + 1))
    (h2 : liftEmbed E m₂ ≤ k ∧ k < liftEmbed E (m₂ + 1)) :
    m₁ = m₂ := by
  by_cases hlt : m₁ < m₂
  · have hle : liftEmbed E (m₁ + 1) ≤ liftEmbed E m₂ := liftEmbed_mono E (by omega)
    omega
  · by_cases hgt : m₂ < m₁
    · have hle : liftEmbed E (m₂ + 1) ≤ liftEmbed E m₁ := liftEmbed_mono E (by omega)
      omega
    · omega

/-- Unique block index `m` whose flattened interval `[liftEmbed E m, liftEmbed E (m + 1))`
contains `k`. -/
private noncomputable def locate {P : Params} {n : ℕ} (E : Exec P n) (k : ℕ) : ℕ :=
  Classical.choose (exists_block_idx E k)

private lemma locate_spec {P : Params} {n : ℕ} (E : Exec P n) (k : ℕ) :
    liftEmbed E (locate E k) ≤ k ∧ k < liftEmbed E (locate E k + 1) :=
  Classical.choose_spec (exists_block_idx E k)

private lemma locate_eq_of_bounds {P : Params} {n : ℕ} (E : Exec P n) {k m : ℕ}
    (hlo : liftEmbed E m ≤ k) (hhi : k < liftEmbed E (m + 1)) :
    locate E k = m :=
  block_idx_unique E (locate_spec E k) ⟨hlo, hhi⟩

private lemma locate_embed_add {P : Params} {n : ℕ} (E : Exec P n) (m j : ℕ)
    (hj : j < (blockOf E m).len) :
    locate E (liftEmbed E m + j) = m := by
  apply locate_eq_of_bounds
  · omega
  · rw [liftEmbed_succ]; omega

/-- Flattened state trajectory of the lifted counted-model execution. -/
private noncomputable def flatState {P : Params} {n : ℕ} (E : Exec P n) (k : ℕ) : State n :=
  (blockOf E (locate E k)).st (k - liftEmbed E (locate E k))

/-- Flattened event sequence of the lifted counted-model execution. -/
private noncomputable def flatEvent {P : Params} {n : ℕ} (E : Exec P n) (k : ℕ) : Event n :=
  (blockOf E (locate E k)).ev (k - liftEmbed E (locate E k))

private lemma flatState_embed_add {P : Params} {n : ℕ} (E : Exec P n) (m j : ℕ)
    (hj : j < (blockOf E m).len) :
    flatState E (liftEmbed E m + j) = (blockOf E m).st j := by
  unfold flatState
  rw [locate_embed_add E m j hj, Nat.add_sub_cancel_left]

private lemma flatEvent_embed_add {P : Params} {n : ℕ} (E : Exec P n) (m j : ℕ)
    (hj : j < (blockOf E m).len) :
    flatEvent E (liftEmbed E m + j) = (blockOf E m).ev j := by
  unfold flatEvent
  rw [locate_embed_add E m j hj, Nat.add_sub_cancel_left]

private lemma flatState_embed {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    flatState E (liftEmbed E m) = (boundary E m).1 := by
  have h := flatState_embed_add E m 0 (blockOf E m).len_pos
  rw [Nat.add_zero, (blockOf E m).st_zero] at h
  exact h

private lemma flatState_zero {P : Params} {n : ℕ} (E : Exec P n) :
    flatState E 0 = State.init n := by
  rw [← liftEmbed_zero E, flatState_embed]
  rfl

private lemma flat_step_valid {P : Params} {n : ℕ} (E : Exec P n) (k : ℕ) :
    Fischer.Step P (flatState E k) (flatEvent E k) (flatState E (k + 1)) := by
  set m := locate E k
  have hspec : liftEmbed E m ≤ k ∧ k < liftEmbed E (m + 1) := locate_spec E k
  set j := k - liftEmbed E m
  have hkj : k = liftEmbed E m + j := by omega
  have hj : j < (blockOf E m).len := by
    have hhi := hspec.2
    rw [liftEmbed_succ] at hhi
    omega
  have hst : flatState E k = (blockOf E m).st j := by
    rw [hkj]; exact flatState_embed_add E m j hj
  have hev : flatEvent E k = (blockOf E m).ev j := by
    rw [hkj]; exact flatEvent_embed_add E m j hj
  have hst_next : flatState E (k + 1) = (blockOf E m).st (j + 1) := by
    by_cases hj1 : j + 1 < (blockOf E m).len
    · have hk1 : k + 1 = liftEmbed E m + (j + 1) := by omega
      rw [hk1]
      exact flatState_embed_add E m (j + 1) hj1
    · have hjeq : j + 1 = (blockOf E m).len := by omega
      have hk1 : k + 1 = liftEmbed E (m + 1) := by
        rw [liftEmbed_succ]; omega
      rw [hk1, flatState_embed E (m + 1), hjeq, (blockOf E m).st_end]
      rfl
  rw [hst, hev, hst_next]
  exact (blockOf E m).valid j hj

private lemma flat_time_diverges {P : Params} {n : ℕ} (E : Exec P n) (T : ℝ) :
    ∃ k, T < (flatState E k).now := by
  rcases E.time_diverges T with ⟨m, hm⟩
  refine ⟨liftEmbed E m, ?_⟩
  rw [flatState_embed E m, (boundary E m).2.now_eq]
  exact hm

/-- Lifted time-divergent execution of the counted model `Fischer.Exec P n`. -/
noncomputable def liftExec {P : Params} {n : ℕ} (E : Exec P n) : Fischer.Exec P n where
  state := flatState E
  event := flatEvent E
  init_eq := flatState_zero E
  step_valid := flat_step_valid E
  time_diverges := flat_time_diverges E

private lemma liftExec_core {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    normCore ((liftExec E).state (liftEmbed E m)).core = (E.state m).core := by
  change normCore (flatState E (liftEmbed E m)).core = (E.state m).core
  rw [flatState_embed E m]
  exact (boundary E m).2.core_eq

private lemma liftExec_now {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    ((liftExec E).state (liftEmbed E m)).now = (E.state m).now := by
  change (flatState E (liftEmbed E m)).now = (E.state m).now
  rw [flatState_embed E m]
  exact (boundary E m).2.now_eq

private lemma liftExec_crit {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (i : Fin n) :
    ((liftExec E).state (liftEmbed E m)).core.pc i = .crit ↔
      (E.state m).core.pc i = .crit := by
  have hpc : normPC (((liftExec E).state (liftEmbed E m)).core.pc i) = (E.state m).core.pc i := by
    rw [← liftExec_core E m]; rfl
  rw [← hpc, normPC_eq_crit_iff]

theorem liftExec_actionPrefix {P : Params} {n : ℕ} (E : Exec P n) (N : ℕ) :
    actionPrefix (liftExec E).state (liftExec E).event (liftEmbed E N) =
      actionPrefix E.state E.event N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold actionPrefix at ih ⊢
    rw [liftEmbed_succ, filterMap_range_add, ih, filterMap_range_succ_end]
    congr 1
    have hcongr :
        (List.range (blockOf E N).len).filterMap
          (fun j => stepAction (flatState E (liftEmbed E N + j))
            (flatEvent E (liftEmbed E N + j))) =
        (List.range (blockOf E N).len).filterMap
          (fun j => stepAction ((blockOf E N).st j) ((blockOf E N).ev j)) := by
      apply filterMap_congr
      intro j hj
      have hjlt : j < (blockOf E N).len := List.mem_range.mp hj
      rw [flatState_embed_add E N j hjlt, flatEvent_embed_add E N j hjlt]
    exact hcongr.trans (blockOf E N).actions_eq

theorem liftExec_visiblePrefix {P : Params} {n : ℕ} (E : Exec P n) (N : ℕ) :
    visiblePrefix (liftExec E).state (liftExec E).event (liftEmbed E N) =
      visiblePrefix E.state E.event N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold visiblePrefix at ih ⊢
    rw [liftEmbed_succ, filterMap_range_add, ih, filterMap_range_succ_end]
    congr 1
    have hcongr :
        (List.range (blockOf E N).len).filterMap
          (fun j => stepVisible (flatState E (liftEmbed E N + j))
            (flatEvent E (liftEmbed E N + j))) =
        (List.range (blockOf E N).len).filterMap
          (fun j => stepVisible ((blockOf E N).st j) ((blockOf E N).ev j)) := by
      apply filterMap_congr
      intro j hj
      have hjlt : j < (blockOf E N).len := List.mem_range.mp hj
      rw [flatState_embed_add E N j hjlt, flatEvent_embed_add E N j hjlt]
    exact hcongr.trans (blockOf E N).visible_eq

/-- Complete backward lift of every admissible timer-check execution to a counted
`Fischer.Exec P n` with no additional hypotheses, preserving timestamps, normalized
core states, critical-section membership, and exact filtered non-noop action and
external I/O observation prefixes at a strictly increasing boundary embedding. -/
theorem exec_lift {P : Params} {n : ℕ} (E : Exec P n) :
    ∃ (E' : Fischer.Exec P n) (φ : ℕ → ℕ),
      φ 0 = 0 ∧
      StrictMono φ ∧
      (∀ m, normCore (E'.state (φ m)).core = (E.state m).core) ∧
      (∀ m, (E'.state (φ m)).now = (E.state m).now) ∧
      (∀ m i, (E'.state (φ m)).core.pc i = .crit ↔ (E.state m).core.pc i = .crit) ∧
      (∀ N, actionPrefix E'.state E'.event (φ N) = actionPrefix E.state E.event N) ∧
      (∀ N, visiblePrefix E'.state E'.event (φ N) = visiblePrefix E.state E.event N) :=
  ⟨liftExec E,
    liftEmbed E,
    liftEmbed_zero E,
    liftEmbed_strictMono E,
    liftExec_core E,
    liftExec_now E,
    liftExec_crit E,
    liftExec_actionPrefix E,
    liftExec_visiblePrefix E⟩

end FlatteningAndLift

end DistributedAlgorithms.SharedMemory.FischerTimedCheck

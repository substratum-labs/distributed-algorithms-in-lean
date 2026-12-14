import DistributedAlgorithms.IOA.MMTGeneralTimedComposition
import DistributedAlgorithms.IOA.MMTGeneralTimedInfinite
import DistributedAlgorithms.IOA.GeneralTimedAdmissible

/-! Admissible timed trace composition (projection and pasting) for binary
composition of MMT timed I/O automata, mediated by the §23.2 translation to
general timed automata and `GeneralTimedAdmissible.hasAdmissibleTrace_product_iff`. -/

namespace DistributedAlgorithms.IOA.MMTAdmissibleTrace

open Classical

/-! ### Canonical unit-interval MMT timed traces -/

/-- Retain all timestamped action occurrences in `tr` whose timestamps lie in the
half-open interval `[lo, hi)`, preserving multiplicity and exact order. -/
noncomputable def filterTimeRange {Act : Type} (lo hi : Real)
    (tr : List (Act × Real)) : List (Act × Real) :=
  tr.filter (fun entry => if lo ≤ entry.2 ∧ entry.2 < hi then true else false)

/-- Canonical unit-interval timed trace of a finite MMT timed execution `es`,
bucketing all visible occurrences in `MMT.timedTrace M es` into `[k, k + 1)`. -/
noncomputable def finiteUnitTrace {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (es : List (MMT.TimedAction Action)) :
    GeneralTimedAdmissible.UnitTimedTrace Action :=
  fun k =>
    filterTimeRange (k : Real) ((k + 1 : Nat) : Real)
      ((MMT.timedTrace M es).map (fun e => (e.action, e.time)))

/-- Canonical unit-interval timed trace of an admissible `MMT.InfiniteRun`,
evaluated at each unit horizon `k` from a finite prefix of `r` whose elapsed time
exceeds `k + 1`. -/
noncomputable def infiniteUnitTrace {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : MMT.InfiniteRun M) (hr : r.Admissible) :
    GeneralTimedAdmissible.UnitTimedTrace Action :=
  fun k =>
    finiteUnitTrace M (r.prefixEvents (Classical.choose (hr ((k + 1 : Nat) : Real)))) k

/-- A unit-interval timed trace `β` is an admissible timed trace of an MMT
automaton `M` iff it is realized either by a stopped `MMT.FiniteAdmissible`
execution or by an admissible `MMT.InfiniteRun` of `M`. -/
def HasAdmissibleTrace {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (β : GeneralTimedAdmissible.UnitTimedTrace Action) : Prop :=
  (∃ cfg₀ es cfg', MMT.FiniteAdmissible M cfg₀ es cfg' ∧ finiteUnitTrace M es = β) ∨
  (∃ (r : MMT.InfiniteRun M) (hr : r.Admissible), infiniteUnitTrace r hr = β)

/-! ### Basic list, filter, and observation helpers -/

private theorem filterTimeRange_nil {Act : Type} (lo hi : Real) :
    filterTimeRange lo hi ([] : List (Act × Real)) = [] := rfl

private theorem filterTimeRange_cons {Act : Type} (lo hi : Real)
    (entry : Act × Real) (xs : List (Act × Real)) :
    filterTimeRange lo hi (entry :: xs) =
      if lo ≤ entry.2 ∧ entry.2 < hi then
        entry :: filterTimeRange lo hi xs
      else
        filterTimeRange lo hi xs := by
  unfold filterTimeRange
  by_cases h : lo ≤ entry.2 ∧ entry.2 < hi <;> simp [List.filter, h]

private theorem filterTimeRange_singleton {Act : Type} (lo hi : Real)
    (entry : Act × Real) :
    filterTimeRange lo hi [entry] =
      if lo ≤ entry.2 ∧ entry.2 < hi then [entry] else [] := by
  rw [filterTimeRange_cons, filterTimeRange_nil]

private theorem filterTimeRange_append {Act : Type} (lo hi : Real)
    (xs ys : List (Act × Real)) :
    filterTimeRange lo hi (xs ++ ys) =
      filterTimeRange lo hi xs ++ filterTimeRange lo hi ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, filterTimeRange_cons, filterTimeRange_cons, ih]
    by_cases h : lo ≤ x.2 ∧ x.2 < hi <;> simp [h]

private theorem external_eq_visible {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (a : Action) :
    IOA.external M.base a = GeneralTimed.visible M.base.role a := by
  have h := congrArg Prod.fst
    (MMTGeneralTimed.observe_eq_timedTrace M 0 [GeneralTimed.Event.act a])
  cases hvis : GeneralTimed.visible M.base.role a <;>
    cases hext : IOA.external M.base a <;>
    simp [MMTGeneralTimed.toGeneralTimed, GeneralTimed.observe,
          MMTGeneralTimed.extractTimedActions, MMT.timedTrace, hvis, hext] at h ⊢

private theorem timedTrace_append {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (xs ys : List (MMT.TimedAction Action)) :
    MMT.timedTrace M (xs ++ ys) = MMT.timedTrace M xs ++ MMT.timedTrace M ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold MMT.timedTrace at ih ⊢
    cases h : IOA.external M.base x.action with
    | false => simp [h, ih]
    | true => simp [h, ih]

private theorem timedTrace_singleton {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (e : MMT.TimedAction Action) :
    MMT.timedTrace M [e] =
      if GeneralTimed.visible M.base.role e.action then [e] else [] := by
  unfold MMT.timedTrace
  simp only [List.filter_cons, external_eq_visible, List.filter_nil]

private theorem prefixObsInRange_succ {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (N : Nat) :
    GeneralTimedAdmissible.prefixObsInRange r lo hi (N + 1) =
      match r.observation N with
      | some entry =>
          if lo ≤ entry.2 ∧ entry.2 < hi then
            GeneralTimedAdmissible.prefixObsInRange r lo hi N ++ [entry]
          else
            GeneralTimedAdmissible.prefixObsInRange r lo hi N
      | none => GeneralTimedAdmissible.prefixObsInRange r lo hi N := rfl

private theorem prefixObsInRange_add_of_no_obs {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (a d : Nat)
    (hnone : ∀ j : Nat, a ≤ j → j < a + d → r.observation j = none) :
    GeneralTimedAdmissible.prefixObsInRange r lo hi (a + d) =
      GeneralTimedAdmissible.prefixObsInRange r lo hi a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, prefixObsInRange_succ]
    rw [hnone (a + d) (Nat.le_add_right a d) (Nat.lt_succ_self (a + d))]
    exact ih (fun j hj1 hj2 =>
      hnone j hj1 (Nat.lt_trans hj2 (Nat.lt_succ_self (a + d))))

private theorem prefixFrom_add_one {Act : Type}
    (event : Nat → GeneralTimed.Event Act) (k m : Nat) :
    MMTGeneralTimed.prefixFrom event k (m + 1) =
      MMTGeneralTimed.prefixFrom event k m ++ [event (k + m)] := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    change event k :: MMTGeneralTimed.prefixFrom event (k + 1) (m + 1) =
      (event k :: MMTGeneralTimed.prefixFrom event (k + 1) m) ++ [event (k + (m + 1))]
    rw [ih (k + 1), List.cons_append, show k + 1 + m = k + (m + 1) by omega]

private theorem mmt_prefixFrom_add_one {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (r : MMT.InfiniteRun M) (k len : Nat) :
    r.prefixFrom k (len + 1) = r.prefixFrom k len ++ [r.event (k + len)] := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
    change r.event k :: r.prefixFrom (k + 1) (len + 1) =
      (r.event k :: r.prefixFrom (k + 1) len) ++ [r.event (k + (len + 1))]
    rw [ih (k + 1), List.cons_append, show k + 1 + len = k + (len + 1) by omega]

private theorem mmt_prefixEvents_succ {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (r : MMT.InfiniteRun M) (m : Nat) :
    r.prefixEvents (m + 1) = r.prefixEvents m ++ [r.event m] := by
  unfold MMT.InfiniteRun.prefixEvents
  rw [mmt_prefixFrom_add_one, Nat.zero_add]

private theorem observe_append {Act : Type} (role : Act → Role) (now : Real)
    (xs ys : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe role now (xs ++ ys) =
      let r₁ := GeneralTimed.observe role now xs
      let r₂ := GeneralTimed.observe role r₁.2 ys
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction xs generalizing now with
  | nil =>
    simp [GeneralTimed.observe]
  | cons ev tail ih =>
    rw [List.cons_append]
    cases ev with
    | wait d =>
      dsimp only [GeneralTimed.observe]
      exact ih (now + d)
    | act a =>
      dsimp only [GeneralTimed.observe]
      rw [ih now]
      cases GeneralTimed.visible role a <;> simp

private theorem observe_snd_prefixFrom {Act : Type} (role : Act → Role)
    (event : Nat → GeneralTimed.Event Act) (N : Nat) :
    (GeneralTimed.observe role 0 (MMTGeneralTimed.prefixFrom event 0 N)).2 =
      GeneralTimed.elapsed event N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [prefixFrom_add_one, Nat.zero_add, observe_append]
    dsimp only
    rw [ih]
    change (GeneralTimed.observe role (GeneralTimed.elapsed event N) [event N]).2 =
      GeneralTimed.elapsed event N + (event N).duration
    cases event N with
    | act a =>
      dsimp [GeneralTimed.observe, GeneralTimed.Event.duration]
      linarith
    | wait d =>
      dsimp [GeneralTimed.observe, GeneralTimed.Event.duration]

private theorem prefixObsInRange_eq_filter_observe_prefixFrom {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (N : Nat) :
    GeneralTimedAdmissible.prefixObsInRange r lo hi N =
      filterTimeRange lo hi
        (GeneralTimed.observe A.role 0 (MMTGeneralTimed.prefixFrom r.event 0 N)).1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [prefixObsInRange_succ, ih, prefixFrom_add_one, Nat.zero_add, observe_append]
    dsimp only
    rw [observe_snd_prefixFrom, filterTimeRange_append]
    unfold GeneralTimed.InfiniteRun.observation
    cases r.event N with
    | wait d =>
      simp [GeneralTimed.observe, filterTimeRange_nil]
    | act a =>
      cases hvis : GeneralTimed.visible A.role a with
      | false =>
        simp [GeneralTimed.observe, hvis, filterTimeRange_nil]
      | true =>
        by_cases hrng : lo ≤ GeneralTimed.elapsed r.event N ∧
            GeneralTimed.elapsed r.event N < hi
        · simp [GeneralTimed.observe, hvis, filterTimeRange_singleton, hrng]
        · simp [GeneralTimed.observe, hvis, filterTimeRange_singleton, hrng]

private theorem prefixObsInRange_eq_finiteUnitTrace_extract {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : GeneralTimed.InfiniteRun (MMTGeneralTimed.toGeneralTimed M))
    (k N : Nat) :
    GeneralTimedAdmissible.prefixObsInRange r (k : Real) ((k + 1 : Nat) : Real) N =
      finiteUnitTrace M
        (MMTGeneralTimed.extractTimedActions 0 (MMTGeneralTimed.prefixFrom r.event 0 N)) k := by
  rw [prefixObsInRange_eq_filter_observe_prefixFrom, MMTGeneralTimed.observe_eq_timedTrace]
  rfl

/-! ### Prefix stabilization for admissible MMT runs and wait-only GTA tails -/

private theorem finiteUnitTrace_prefixEvents_add {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (r : MMT.InfiniteRun M)
    (k m d : Nat) (hm : ((k + 1 : Nat) : Real) ≤ (r.cfg m).time) :
    finiteUnitTrace M (r.prefixEvents (m + d)) k =
      finiteUnitTrace M (r.prefixEvents m) k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hge : ((k + 1 : Nat) : Real) ≤ (r.event (m + d)).time :=
      le_trans hm (le_trans (r.time_mono (Nat.le_add_right m d)) (r.step_ok (m + d)).time_ge)
    have hnot : ¬ ((k : Real) ≤ (r.event (m + d)).time ∧
        (r.event (m + d)).time < ((k + 1 : Nat) : Real)) := by
      intro ⟨_, hlt⟩
      exact lt_irrefl _ (lt_of_lt_of_le hlt hge)
    unfold finiteUnitTrace at ih ⊢
    rw [mmt_prefixEvents_succ, timedTrace_append, timedTrace_singleton,
        List.map_append, filterTimeRange_append, ih]
    cases GeneralTimed.visible M.base.role (r.event (m + d)).action with
    | false =>
      simp [filterTimeRange_nil]
    | true =>
      rw [ite_eq_left (show true = true from rfl), List.map_cons, List.map_nil,
        filterTimeRange_singleton, ite_eq_right hnot, List.append_nil]

/-- Any prefix of an admissible `MMT.InfiniteRun` reaching elapsed time at least `k + 1`
computes unit bucket `k` of `infiniteUnitTrace`. -/
theorem infiniteUnitTrace_eq_prefix {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : MMT.InfiniteRun M) (hr : r.Admissible) (k m : Nat)
    (hm : ((k + 1 : Nat) : Real) ≤ (r.cfg m).time) :
    infiniteUnitTrace r hr k = finiteUnitTrace M (r.prefixEvents m) k := by
  have hm₀ : ((k + 1 : Nat) : Real) ≤
      (r.cfg (Classical.choose (hr ((k + 1 : Nat) : Real)))).time :=
    le_of_lt (Classical.choose_spec (hr ((k + 1 : Nat) : Real)))
  unfold infiniteUnitTrace
  rcases Nat.le_total (Classical.choose (hr ((k + 1 : Nat) : Real))) m with hle | hle
  · have heq := finiteUnitTrace_prefixEvents_add r k
      (Classical.choose (hr ((k + 1 : Nat) : Real)))
      (m - Classical.choose (hr ((k + 1 : Nat) : Real))) hm₀
    rw [Nat.add_sub_of_le hle] at heq
    exact heq.symm
  · have heq := finiteUnitTrace_prefixEvents_add r k m
      (Classical.choose (hr ((k + 1 : Nat) : Real)) - m) hm
    rw [Nat.add_sub_of_le hle] at heq
    exact heq

private theorem prefixObsInRange_waitOnlyTail {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (N : Nat)
    (hwaitTail : ∀ m : Nat, ∃ d : Real, r.event (N + m) = .wait d) :
    ∀ m : Nat,
      GeneralTimedAdmissible.prefixObsInRange r lo hi (N + m) =
        GeneralTimedAdmissible.prefixObsInRange r lo hi N := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, prefixObsInRange_succ]
    obtain ⟨d, hd⟩ := hwaitTail m
    have hobs : r.observation (N + m) = none := by
      unfold GeneralTimed.InfiniteRun.observation
      rw [hd]
    rw [hobs]
    exact ih

private theorem runUnitTrace_eq_prefixObsInRange_of_waitOnlyTail {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) (N : Nat)
    (hwaitTail : ∀ m : Nat, ∃ d : Real, r.event (N + m) = .wait d) (k : Nat) :
    GeneralTimedAdmissible.runUnitTrace r hr k =
      GeneralTimedAdmissible.prefixObsInRange r (k : Real) ((k + 1 : Nat) : Real) N := by
  obtain ⟨M, hM⟩ := hr ((k + 1 : Nat) : Real)
  have hle : ((k + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r.event (N + M) :=
    le_trans (le_of_lt hM) (r.elapsed_mono (Nat.le_add_left M N))
  rw [GeneralTimedAdmissible.runUnitTrace_eq_prefixObsInRange r hr k (N + M) hle]
  exact prefixObsInRange_waitOnlyTail r (k : Real) ((k + 1 : Nat) : Real) N hwaitTail M

private theorem waitOnly_tail_of_not_hasInfinitelyManyActions {S Act : Type}
    {A : GeneralTimed.Automaton S Act}
    {r : GeneralTimed.InfiniteRun A}
    (hnot : ¬ MMTGeneralTimed.HasInfinitelyManyActions r) :
    ∃ N : Nat, ∀ m : Nat, ∃ d : Real, r.event (N + m) = .wait d := by
  unfold MMTGeneralTimed.HasInfinitelyManyActions at hnot
  obtain ⟨N, hnoAct⟩ := Classical.not_forall.mp hnot
  refine ⟨N, fun m => ?_⟩
  cases hev : r.event (N + m) with
  | wait d => exact ⟨d, rfl⟩
  | act a =>
    exfalso
    exact hnoAct ⟨N + m, Nat.le_add_right N m, a, hev⟩

private theorem partialSum_ones (m : Nat) :
    MMTGeneralTimed.partialSum (fun _ => (1 : Real)) m = (m : Real) := by
  induction m with
  | zero =>
    change (0 : Real) = ((0 : Nat) : Real)
    rw [Nat.cast_zero]
  | succ m ih =>
    change MMTGeneralTimed.partialSum (fun _ => (1 : Real)) m + 1 = ((m + 1 : Nat) : Real)
    rw [ih, Nat.cast_succ]

/-! ### Bucket equality for matched infinite runs and single-automaton equivalence -/

private theorem prefixObsInRange_at_match {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (MMTGeneralTimed.toGeneralTimed M)}
    {f : Nat → Nat} (hf : MMTGeneralTimed.InfiniteActionMatch rM rG f)
    (lo hi : Real) (k : Nat) :
    GeneralTimedAdmissible.prefixObsInRange rG lo hi (f k) =
      filterTimeRange lo hi
        ((MMT.timedTrace M (rM.prefixEvents k)).map (fun e => (e.action, e.time))) := by
  induction k with
  | zero =>
    have hnone : ∀ j : Nat, 0 ≤ j → j < 0 + f 0 → rG.observation j = none := by
      intro j _ hj
      rw [Nat.zero_add] at hj
      apply hf.observation_of_not_mem
      intro i hi'
      subst hi'
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact Nat.lt_irrefl _ hj
      · exact Nat.lt_asymm hj (hf.strictMono hpos)
    have h0 := prefixObsInRange_add_of_no_obs rG lo hi 0 (f 0) hnone
    rw [Nat.zero_add] at h0
    rw [h0]
    rfl
  | succ k ih =>
    have hle : f k + 1 ≤ f (k + 1) := hf.strictMono (Nat.lt_succ_self k)
    have hgap : f k + 1 + (f (k + 1) - (f k + 1)) = f (k + 1) := Nat.add_sub_of_le hle
    have hnone : ∀ j : Nat, f k + 1 ≤ j →
        j < f k + 1 + (f (k + 1) - (f k + 1)) → rG.observation j = none := by
      intro j hj1 hj2
      rw [hgap] at hj2
      apply hf.observation_of_not_mem
      intro i hi'
      subst hi'
      rcases Nat.lt_or_ge i k with hik | hik
      · have hlt := hf.strictMono hik
        exact Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (Nat.lt_succ_self (f k))) hj1)
      · rcases Nat.eq_or_lt_of_le hik with rfl | hki
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (f k)) hj1)
        · rcases Nat.eq_or_lt_of_le hki with rfl | hki'
          · exact Nat.lt_irrefl _ hj2
          · exact Nat.lt_asymm hj2 (hf.strictMono hki')
    have hstep :=
      prefixObsInRange_add_of_no_obs rG lo hi (f k + 1) (f (k + 1) - (f k + 1)) hnone
    rw [hgap] at hstep
    rw [hstep, prefixObsInRange_succ, ih, hf.observation_at k]
    rw [mmt_prefixEvents_succ, timedTrace_append, timedTrace_singleton,
        List.map_append, filterTimeRange_append]
    cases hvis : GeneralTimed.visible M.base.role (rM.event k).action with
    | false =>
      simp [filterTimeRange_nil]
    | true =>
      by_cases hrng : lo ≤ (rM.event k).time ∧ (rM.event k).time < hi
      · simp [filterTimeRange_singleton, hrng]
      · simp [filterTimeRange_singleton, hrng]

private theorem infiniteUnitTrace_eq_runUnitTrace {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (MMTGeneralTimed.toGeneralTimed M)}
    {f : Nat → Nat} (hf : MMTGeneralTimed.InfiniteActionMatch rM rG f)
    (hrM : rM.Admissible) (hrG : rG.Admissible) :
    infiniteUnitTrace rM hrM = GeneralTimedAdmissible.runUnitTrace rG hrG := by
  funext k
  obtain ⟨m, hm⟩ := hrM ((k + 1 : Nat) : Real)
  have hmM : ((k + 1 : Nat) : Real) ≤ (rM.cfg m).time := le_of_lt hm
  have hmG : ((k + 1 : Nat) : Real) ≤ GeneralTimed.elapsed rG.event (f m) := by
    rw [hf.elapsed_eq m]
    exact le_trans hmM (rM.step_ok m).time_ge
  rw [infiniteUnitTrace_eq_prefix rM hrM k m hmM,
      GeneralTimedAdmissible.runUnitTrace_eq_prefixObsInRange rG hrG k (f m) hmG,
      prefixObsInRange_at_match hf (k : Real) ((k + 1 : Nat) : Real) m]
  rfl

private theorem finiteAdmissible_hasGtaTrace {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hadm : MMT.FiniteAdmissible M cfg₀ es cfg') :
    GeneralTimedAdmissible.HasAdmissibleTrace
      (MMTGeneralTimed.toGeneralTimed M) (finiteUnitTrace M es) := by
  have hunb : ∀ B : Real, ∃ m : Nat,
      B < MMTGeneralTimed.partialSum (fun _ => (1 : Real)) m := by
    intro B
    obtain ⟨m, hm⟩ := exists_nat_gt B
    exact ⟨m, by rw [partialSum_ones]; exact hm⟩
  obtain ⟨rG, hrG, _, hextr, htail, _⟩ :=
    MMTGeneralTimed.finiteAdmissible_to_admissible_waitOnly_infiniteRun
      hadm (fun _ => (1 : Real)) (fun _ => by linarith) hunb
  refine ⟨rG, hrG, ?_⟩
  funext k
  have hwaitTail : ∀ m : Nat, ∃ d : Real,
      rG.event ((MMTGeneralTimed.liftEvents 0 es).length + m) = .wait d :=
    fun m => ⟨1, htail m⟩
  rw [runUnitTrace_eq_prefixObsInRange_of_waitOnlyTail rG hrG
        (MMTGeneralTimed.liftEvents 0 es).length hwaitTail k,
      prefixObsInRange_eq_finiteUnitTrace_extract rG k
        (MMTGeneralTimed.liftEvents 0 es).length,
      hextr]

/-- An MMT automaton and its §23.2 general timed translation have the exact same
canonical unit-interval admissible timed traces. -/
theorem hasAdmissibleTrace_iff_gta {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n)
    (β : GeneralTimedAdmissible.UnitTimedTrace Action) :
    HasAdmissibleTrace M β ↔
      GeneralTimedAdmissible.HasAdmissibleTrace (MMTGeneralTimed.toGeneralTimed M) β := by
  constructor
  · intro h
    rcases h with ⟨cfg₀, es, cfg', hadm, rfl⟩ | ⟨rM, hrM, rfl⟩
    · exact finiteAdmissible_hasGtaTrace hadm
    · obtain ⟨rG, ⟨f, hf⟩, hadmIff⟩ := MMTGeneralTimed.mmt_to_gta_infiniteRun rM
      have hrG : rG.Admissible := hadmIff.mp hrM
      exact ⟨rG, hrG, (infiniteUnitTrace_eq_runUnitTrace hf hrM hrG).symm⟩
  · rintro ⟨rG, hrG, rfl⟩
    by_cases hinf : MMTGeneralTimed.HasInfinitelyManyActions rG
    · obtain ⟨rM, ⟨f, hf⟩, hadmIff⟩ := MMTGeneralTimed.gta_to_mmt_infiniteRun rG hinf
      have hrM : rM.Admissible := hadmIff.mpr hrG
      exact Or.inr ⟨rM, hrM, infiniteUnitTrace_eq_runUnitTrace hf hrM hrG⟩
    · obtain ⟨N, hwaitTail⟩ := waitOnly_tail_of_not_hasInfinitelyManyActions hinf
      obtain ⟨cfg₀, cfgFinal, hadm, _⟩ :=
        MMTGeneralTimed.admissible_waitOnly_tail_to_finiteAdmissible rG N hwaitTail hrG
      refine Or.inl ⟨cfg₀,
        MMTGeneralTimed.extractTimedActions 0 (MMTGeneralTimed.prefixFrom rG.event 0 N),
        cfgFinal, hadm, ?_⟩
      funext k
      rw [runUnitTrace_eq_prefixObsInRange_of_waitOnlyTail rG hrG N hwaitTail k,
          prefixObsInRange_eq_finiteUnitTrace_extract rG k N]

/-! ### Same-schedule GTA product transfer and binary MMT composition theorem -/

private def transferRunToProduct {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    (r : GeneralTimed.InfiniteRun (MMTGeneralTimed.toGeneralTimed (MMT.product A B compat))) :
    GeneralTimed.InfiniteRun
      (GeneralTimed.product
        (MMTGeneralTimed.toGeneralTimed A)
        (MMTGeneralTimed.toGeneralTimed B)
        (MMTGeneralTimed.compatible_toGeneralTimed compat)) where
  state k := MMTGeneralTimed.splitClockState (r.state k)
  event := r.event
  initial := MMTGeneralTimed.initialState_to_product r.initial
  step k :=
    MMTGeneralTimed.step_to_product
      (MMTGeneralTimed.infiniteRun_wellTimed r k)
      (r.step k)

private theorem productRun_invariants {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    (r : GeneralTimed.InfiniteRun
      (GeneralTimed.product
        (MMTGeneralTimed.toGeneralTimed A)
        (MMTGeneralTimed.toGeneralTimed B)
        (MMTGeneralTimed.compatible_toGeneralTimed compat))) :
    ∀ k : Nat,
      MMTGeneralTimed.WellTimed A (r.state k).1 ∧
      MMTGeneralTimed.WellTimed B (r.state k).2 ∧
      (r.state k).1.now = (r.state k).2.now := by
  intro k
  induction k with
  | zero =>
    have hinit := r.initial
    exact ⟨MMTGeneralTimed.InitialState.wellTimed hinit.1,
      MMTGeneralTimed.InitialState.wellTimed hinit.2,
      MMTGeneralTimed.initialState_product_now_eq (compat := compat) hinit⟩
  | succ k ih =>
    have ⟨hwtA, hwtB, hnow⟩ := ih
    have hwt' := MMTGeneralTimed.step_product_preserves_wellTimed (compat := compat) hwtA hwtB (r.step k)
    have hnow' := MMTGeneralTimed.step_product_now_eq (compat := compat) hnow (r.step k)
    exact ⟨hwt'.1, hwt'.2, hnow'⟩

private def transferRunFromProduct {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    (r : GeneralTimed.InfiniteRun
      (GeneralTimed.product
        (MMTGeneralTimed.toGeneralTimed A)
        (MMTGeneralTimed.toGeneralTimed B)
        (MMTGeneralTimed.compatible_toGeneralTimed compat))) :
    GeneralTimed.InfiniteRun (MMTGeneralTimed.toGeneralTimed (MMT.product A B compat)) where
  state k := MMTGeneralTimed.pairClockState (r.state k)
  event := r.event
  initial := MMTGeneralTimed.initialState_from_product (compat := compat) r.initial
  step k :=
    let hinv := productRun_invariants (compat := compat) r k
    MMTGeneralTimed.step_from_product (compat := compat) hinv.1 hinv.2.1 hinv.2.2 (r.step k)

private theorem observation_eq_of_role_event_eq {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (r₁ : GeneralTimed.InfiniteRun A₁) (r₂ : GeneralTimed.InfiniteRun A₂)
    (hrole : A₁.role = A₂.role) (hev : r₁.event = r₂.event) (k : Nat) :
    r₁.observation k = r₂.observation k := by
  unfold GeneralTimed.InfiniteRun.observation
  rw [hrole, hev]

private theorem prefixObsInRange_eq_of_role_event_eq {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (r₁ : GeneralTimed.InfiniteRun A₁) (r₂ : GeneralTimed.InfiniteRun A₂)
    (hrole : A₁.role = A₂.role) (hev : r₁.event = r₂.event)
    (lo hi : Real) (N : Nat) :
    GeneralTimedAdmissible.prefixObsInRange r₁ lo hi N =
      GeneralTimedAdmissible.prefixObsInRange r₂ lo hi N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [prefixObsInRange_succ, prefixObsInRange_succ, ih,
        observation_eq_of_role_event_eq r₁ r₂ hrole hev N]

private theorem runUnitTrace_eq_of_role_event_eq {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (r₁ : GeneralTimed.InfiniteRun A₁) (hr₁ : r₁.Admissible)
    (r₂ : GeneralTimed.InfiniteRun A₂) (hr₂ : r₂.Admissible)
    (hrole : A₁.role = A₂.role) (hev : r₁.event = r₂.event) :
    GeneralTimedAdmissible.runUnitTrace r₁ hr₁ =
      GeneralTimedAdmissible.runUnitTrace r₂ hr₂ := by
  funext k
  obtain ⟨N, hN⟩ := hr₁ ((k + 1 : Nat) : Real)
  have hN₁ : ((k + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r₁.event N := le_of_lt hN
  have hN₂ : ((k + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r₂.event N := by
    rw [← hev]
    exact hN₁
  rw [GeneralTimedAdmissible.runUnitTrace_eq_prefixObsInRange r₁ hr₁ k N hN₁,
      GeneralTimedAdmissible.runUnitTrace_eq_prefixObsInRange r₂ hr₂ k N hN₂]
  exact prefixObsInRange_eq_of_role_event_eq r₁ r₂ hrole hev (k : Real) ((k + 1 : Nat) : Real) N

private theorem gta_hasAdmissibleTrace_product_iff {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    (compat : MMT.Compatible A B)
    (β : GeneralTimedAdmissible.UnitTimedTrace Act) :
    GeneralTimedAdmissible.HasAdmissibleTrace
      (MMTGeneralTimed.toGeneralTimed (MMT.product A B compat)) β ↔
    GeneralTimedAdmissible.HasAdmissibleTrace
      (GeneralTimed.product
        (MMTGeneralTimed.toGeneralTimed A)
        (MMTGeneralTimed.toGeneralTimed B)
        (MMTGeneralTimed.compatible_toGeneralTimed compat)) β := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨transferRunToProduct r, hr, ?_⟩
    exact runUnitTrace_eq_of_role_event_eq
      (transferRunToProduct r) hr r hr
      (MMTGeneralTimed.product_role_eq A B compat).symm rfl
  · rintro ⟨r, hr, rfl⟩
    refine ⟨transferRunFromProduct (compat := compat) r, hr, ?_⟩
    exact runUnitTrace_eq_of_role_event_eq
      (transferRunFromProduct (compat := compat) r) hr r hr
      (MMTGeneralTimed.product_role_eq A B compat) rfl

/-- Admissible timed trace composition (projection and pasting) for binary MMT
composition: a unit-interval trace `β` is an admissible timed trace of
`MMT.product A B compat` iff it is well-formed for the product signature and its
component projections are admissible timed traces of `A` and `B`. -/
theorem hasAdmissibleTrace_product_iff {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    (compat : MMT.Compatible A B)
    (β : GeneralTimedAdmissible.UnitTimedTrace Act) :
    HasAdmissibleTrace (MMT.product A B compat) β ↔
      GeneralTimedAdmissible.WellFormedUnitTrace (MMT.product A B compat).base.role β ∧
      HasAdmissibleTrace A (GeneralTimedAdmissible.projectUnitTrace A.base.role β) ∧
      HasAdmissibleTrace B (GeneralTimedAdmissible.projectUnitTrace B.base.role β) := by
  rw [hasAdmissibleTrace_iff_gta (MMT.product A B compat) β,
      gta_hasAdmissibleTrace_product_iff compat β,
      GeneralTimedAdmissible.hasAdmissibleTrace_product_iff
        (MMTGeneralTimed.compatible_toGeneralTimed compat) β,
      ← MMTGeneralTimed.product_role_eq A B compat,
      ← hasAdmissibleTrace_iff_gta A,
      ← hasAdmissibleTrace_iff_gta B]
  rfl

end DistributedAlgorithms.IOA.MMTAdmissibleTrace

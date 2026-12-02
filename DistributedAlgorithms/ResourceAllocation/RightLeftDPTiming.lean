import DistributedAlgorithms.ResourceAllocation.RightLeftDP

import Mathlib.Tactic.Ring

namespace DistributedAlgorithms.ResourceAllocation.RightLeftDP

set_option allowUnsafeReducibility true in
attribute [local reducible] MutualExclusion.ports RestrictedSignature.toSignature

open IOA RightLeftDP.Invariant
open MutualExclusion hiding Solves
open SharedMemory.LocalReplay hiding closed
open scoped NNReal

/-! ### 1. Linear `ℝ≥0` Bound Combinators -/

private def linBound (a b : Nat) (c ℓ : Duration) : ℝ≥0 :=
  (a : ℝ≥0) * c.val + (b : ℝ≥0) * ℓ.val

private theorem linBound_0_1 (c ℓ : Duration) : linBound 0 1 c ℓ = ℓ.val := by
  unfold linBound
  rw [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]

private theorem linBound_1_0 (c ℓ : Duration) : linBound 1 0 c ℓ = c.val := by
  unfold linBound
  rw [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]

private theorem linBound_3_18 (c ℓ : Duration) :
    linBound 3 18 c ℓ = 3 * c.val + 18 * ℓ.val := by
  unfold linBound
  rw [Nat.cast_ofNat, Nat.cast_ofNat]

private theorem linBound_add (a₁ b₁ a₂ b₂ : Nat) (c ℓ : Duration) :
    linBound a₁ b₁ c ℓ + linBound a₂ b₂ c ℓ = linBound (a₁ + a₂) (b₁ + b₂) c ℓ := by
  simp only [linBound, Nat.cast_add]
  ring

private theorem linBound_mono {a₁ b₁ a₂ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (c ℓ : Duration) : linBound a₁ b₁ c ℓ ≤ linBound a₂ b₂ c ℓ :=
  add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))

private theorem linBound_trans {t₀ t₁ t₂ : ℝ≥0} {a₁ b₁ a₂ b₂ : Nat} {c ℓ : Duration}
    (h1 : t₁ ≤ t₀ + linBound a₁ b₁ c ℓ)
    (h2 : t₂ ≤ t₁ + linBound a₂ b₂ c ℓ) :
    t₂ ≤ t₀ + linBound (a₁ + a₂) (b₁ + b₂) c ℓ := by
  calc
    t₂ ≤ t₁ + linBound a₂ b₂ c ℓ := h2
    _ ≤ (t₀ + linBound a₁ b₁ c ℓ) + linBound a₂ b₂ c ℓ := add_le_add h1 le_rfl
    _ = t₀ + (linBound a₁ b₁ c ℓ + linBound a₂ b₂ c ℓ) := add_assoc ..
    _ = t₀ + linBound (a₁ + a₂) (b₁ + b₂) c ℓ := by rw [linBound_add]

private theorem linBound_weaken {t₀ t₁ : ℝ≥0} {a₁ b₁ a₂ b₂ : Nat} {c ℓ : Duration}
    (h : t₁ ≤ t₀ + linBound a₁ b₁ c ℓ) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    t₁ ≤ t₀ + linBound a₂ b₂ c ℓ :=
  h.trans (add_le_add le_rfl (linBound_mono ha hb c ℓ))

private theorem le_add_linBound_0_1 {t₀ t₁ : ℝ≥0} {c ℓ : Duration}
    (h : t₁ ≤ t₀ + ℓ.val) : t₁ ≤ t₀ + linBound 0 1 c ℓ := by
  rwa [linBound_0_1]

private theorem le_add_linBound_1_0 {t₀ t₁ : ℝ≥0} {c ℓ : Duration}
    (h : t₁ ≤ t₀ + c.val) : t₁ ≤ t₀ + linBound 1 0 c ℓ := by
  rwa [linBound_1_0]

private theorem three_mul_eq (x : ℝ≥0) : (x + x) + x = 3 * x := by
  ring

/-! ### 2. Path Lifting, Active Stuttering, Critical Residence, and Queue Persistence -/

private theorem inv_at {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    (k : Nat) : Invariant U (r.stateAt k) :=
  invariant_of_reachable hn (reachable_at run k)

private theorem active_of_pc {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n} (h1 : (r.stateAt k).1.proc i ≠ .rem)
    (h2 : (r.stateAt k).1.proc i ≠ .crit) :
    Active (At r k i) := by
  rw [At, (inv_at hn run k).regionAgree i]
  exact active_expectedRegion_iff.mpr ⟨h1, h2⟩

private theorem firstFrom_of_exists_timed {p : Nat → Prop} {time : Nat → ℝ≥0}
    (hmono : Monotone time) {s m : Nat} {B : ℝ≥0}
    (hsm : s ≤ m) (hpm : p m) (htime : time (m + 1) ≤ time s + B) :
    ∃ j, FirstFrom p s j ∧ time (j + 1) ≤ time s + B := by
  classical
  have hex : ∃ n, s ≤ n ∧ p n := ⟨m, hsm, hpm⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hjm : j ≤ m := Nat.find_min' hex ⟨hsm, hpm⟩
  refine ⟨j, ⟨hj.1, hj.2, ?_⟩, (hmono (Nat.succ_le_succ hjm)).trans htime⟩
  intro k hsk hkj hpk
  exact Nat.find_min hex hkj ⟨hsk, hpk⟩

private theorem step_preserves_active_pc {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n}
    (hact : Active (At r k i)) (hno : ¬ r.EventAt (Owned i) k) :
    (r.stateAt (k + 1)).1.proc i = (r.stateAt k).1.proc i ∧ At r (k + 1) i = At r k i := by
  cases he : r.events.get? k with
  | none =>
    simp [Path.stateAt, At, he]
  | some e =>
    obtain ⟨⟨j, op⟩, t⟩ := e
    have hstep := run.2 k ⟨j, op⟩ t he
    have hpost : r.stateAt (k + 1) = t := Path.poststate he
    simp only [At, hpost]
    by_cases hij : i = j
    · subst j
      cases op with
      | port d b =>
        cases d with
        | input =>
          change Request at b
          have hinv := inv_at hn run k
          have hpcne : (r.stateAt k).1.proc i ≠ .rem ∧ (r.stateAt k).1.proc i ≠ .crit := by
            rw [At, hinv.regionAgree i] at hact
            exact active_expectedRegion_iff.mp hact
          cases b with
          | tryEntry => exact (hpcne.1 (step_tryEntry_of_invariant hinv hstep).1).elim
          | release => exact (hpcne.2 (step_release_of_invariant hinv hstep).1).elim
        | output =>
          exact (hno ⟨⟨i, .port .output b⟩, t, he, ⟨rfl, by trivial⟩⟩).elim
      | internal a =>
        exact (hno ⟨⟨i, .internal a⟩, t, he, ⟨rfl, by trivial⟩⟩).elim
      | access x a =>
        exact (hno ⟨⟨i, .access x a⟩, t, he, ⟨rfl, by trivial⟩⟩).elim
      | user a =>
        obtain ⟨hproc, _, _, hint, _⟩ := closed_step_user_iff.mp hstep
        exact ⟨hproc, U.silent hint⟩
    · exact ⟨closed_step_proc_ne hstep hij, closed_step_region_ne hstep hij⟩

private theorem next_owned_step_of_service {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {k j : Nat} {i : Fin n} (hact : Active (At r k i))
    (hkj : k ≤ j) (hev : r.EventAt (Owned i) j) :
    ∃ m, k ≤ m ∧ m ≤ j ∧ ∃ a t,
      r.events.get? m = some (a, t) ∧
      Owned i a ∧
      (∀ s, k ≤ s → s ≤ m →
        (r.stateAt s).1.proc i = (r.stateAt k).1.proc i ∧ At r s i = At r k i) := by
  classical
  have hex : ∃ n, k ≤ n ∧ r.EventAt (Owned i) n := ⟨j, hkj, hev⟩
  let m := Nat.find hex
  have hm : k ≤ m ∧ r.EventAt (Owned i) m := Nat.find_spec hex
  have hmj : m ≤ j := Nat.find_min' hex ⟨hkj, hev⟩
  obtain ⟨a, t, he, hown⟩ := hm.2
  have hstay : ∀ s, k ≤ s → s ≤ m →
      (r.stateAt s).1.proc i = (r.stateAt k).1.proc i ∧ At r s i = At r k i := by
    intro s hks hsm
    revert hsm
    induction hks with
    | refl =>
      intro _
      exact ⟨rfl, rfl⟩
    | @step u hku ih =>
      intro husm
      have ih' := ih (Nat.le_of_lt husm)
      have hact_u : Active (At r u i) := by
        rw [ih'.2]
        exact hact
      have hno_u : ¬ r.EventAt (Owned i) u := by
        intro hu
        exact Nat.find_min hex husm ⟨hku, hu⟩
      have hstep_u := step_preserves_active_pc hn run hact_u hno_u
      exact ⟨hstep_u.1.trans ih'.1, hstep_u.2.trans ih'.2⟩
  exact ⟨m, hm.1, hmj, a, t, he, hown, hstay⟩

private theorem next_owned_step_timed {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {k : Nat} {i : Fin n} (hact : Active (At r k i)) :
    ∃ m ≥ k, ∃ a t,
      r.events.get? m = some (a, t) ∧
      Owned i a ∧
      (∀ s, k ≤ s → s ≤ m →
        (r.stateAt s).1.proc i = (r.stateAt k).1.proc i ∧ At r s i = At r k i) ∧
      time (m + 1) ≤ time k + ℓ.val := by
  obtain ⟨j, hkj, hev, htime⟩ := hpt.2 k i hact
  obtain ⟨m, hkm, hmj, a, t, he, hown, hstay⟩ := next_owned_step_of_service hn run hact hkj hev
  exact ⟨m, hkm, a, t, he, hown, hstay, (hpt.1.mono (Nat.succ_le_succ hmj)).trans htime⟩

private theorem critical_entry_grant {n : Nat} {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {m : Nat} {i : Fin n}
    (hnot : At r m i ≠ .critical) (hcrit : At r (m + 1) i = .critical) :
    ReplyAt r m i .grant := by
  cases he : r.events.get? m with
  | none =>
    have hsame : At r (m + 1) i = At r m i := by simp [At, Path.stateAt, he]
    exact (hnot (hsame.symm.trans hcrit)).elim
  | some e =>
    obtain ⟨⟨j, op⟩, t⟩ := e
    have hstep := run.2 m ⟨j, op⟩ t he
    have hpost : At r (m + 1) i = regionAt U t i := by simp [At, Path.poststate he]
    rw [hpost] at hcrit
    by_cases hij : i = j
    · subst j
      cases op with
      | port d b =>
        cases d with
        | input =>
          change Request at b
          have hdst : regionAt U t i = b.target := (U.sends hstep.2.1).2
          rw [hdst] at hcrit
          cases b <;> cases hcrit
        | output =>
          change Reply at b
          have hdst : regionAt U t i = b.target := U.receives hstep.2.1
          rw [hdst] at hcrit
          cases b with
          | grant => exact ⟨t, he⟩
          | done => cases hcrit
      | internal a =>
        have hsame : regionAt U t i = At r m i := congrArg U.region hstep.2.1
        exact (hnot (hsame.symm.trans hcrit)).elim
      | access x a =>
        have hsame : regionAt U t i = At r m i := congrArg U.region hstep.2.1
        exact (hnot (hsame.symm.trans hcrit)).elim
      | user a =>
        have hsame : regionAt U t i = At r m i := U.silent hstep.2.1
        exact (hnot (hsame.symm.trans hcrit)).elim
    · have hsame : regionAt U t i = At r m i := closed_step_region_ne hstep hij
      exact (hnot (hsame.symm.trans hcrit)).elim

private theorem current_critical_grant {n : Nat} {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n} (hcrit : At r k i = .critical) :
    ∃ g < k, ReplyAt r g i .grant ∧ ∀ s, g < s → s < k → ¬ RequestAt r s i .release := by
  induction k with
  | zero =>
    have hrem : At r 0 i = .remainder := U.remainder (run.1.2 i)
    rw [hrem] at hcrit
    cases hcrit
  | succ k ih =>
    by_cases hold : At r k i = .critical
    · obtain ⟨g, hgk, hgrant, hno⟩ := ih hold
      refine ⟨g, Nat.lt_succ_of_lt hgk, hgrant, ?_⟩
      intro s hgs hsk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hsk) with hlt | rfl
      · exact hno s hgs hlt
      · rintro ⟨t, he⟩
        have hdst : At r (s + 1) i = .exit := by
          rw [At, Path.poststate he]
          exact (U.sends (run.2 s _ t he).2.1).2
        rw [hdst] at hcrit
        cases hcrit
    · exact ⟨k, Nat.lt_succ_self k, critical_entry_grant run hold hcrit, fun _ h1 h2 => by omega⟩

private theorem crit_to_resetFirst {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {c : Duration} (hmono : Monotone time) (hret : TimedReturns r time c)
    {k : Nat} {i : Fin n} (hpc : (r.stateAt k).1.proc i = .crit) :
    ∃ m ≥ k, (r.stateAt (m + 1)).1.proc i = .resetFirst ∧ time (m + 1) ≤ time k + c.val := by
  have hcrit : At r k i = .critical := by
    rw [At, (inv_at hn run k).regionAgree i, hpc]
    rfl
  obtain ⟨g, hgk, hgrant, hno⟩ := current_critical_grant run hcrit
  obtain ⟨m, hfirst, hdue⟩ := hret g i hgrant
  have hkm : k ≤ m := by
    by_contra hlt
    exact hno m hfirst.1 (Nat.lt_of_not_ge hlt) hfirst.2.1
  obtain ⟨t, he⟩ := hfirst.2.1
  obtain ⟨_, hres, _⟩ := step_release_of_invariant (inv_at hn run m) (run.2 m _ t he)
  have hpc' : (r.stateAt (m + 1)).1.proc i = .resetFirst := by
    rw [Path.poststate he]
    exact hres
  have htime : time (m + 1) ≤ time k + c.val :=
    hdue.trans (add_le_add (hmono (Nat.succ_le_of_lt hgk)) le_rfl)
  exact ⟨m, hkm, hpc', htime⟩

private theorem head_persists_while_not_reset {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {f i : Fin n} {k m : Nat} (hkm : k ≤ m)
    (hhead : ((r.stateAt k).1.heap f).head = some i)
    (hno : ∀ s, k ≤ s → s < m →
      (r.stateAt s).1.proc i ≠ .resetFirst ∧ (r.stateAt s).1.proc i ≠ .resetSecond) :
    ((r.stateAt m).1.heap f).head = some i := by
  revert hno
  induction hkm with
  | refl =>
    intro _
    exact hhead
  | @step s hks ih =>
    intro hno
    have ih' : ((r.stateAt s).1.heap f).head = some i :=
      ih (fun u hku hus => hno u hku (Nat.lt_succ_of_lt hus))
    cases he : r.events.get? s with
    | none => simpa [Path.stateAt, he] using ih'
    | some e =>
      obtain ⟨a, t⟩ := e
      rw [Path.poststate he]
      rcases head_persists_or_reset (inv_at hn run s) (run.2 s a t he) ih' with
        hstay | ⟨_, hres, _, _⟩
      · exact hstay
      · have hns := hno s hks (Nat.lt_succ_self s)
        rcases hres with ⟨_, hr1, _, _⟩ | ⟨_, hr2, _, _⟩
        · exact (hns.1 hr1).elim
        · exact (hns.2 hr2).elim

private theorem waiter_promoted_of_neq {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {f h i : Fin n} {k q : Nat} (hkq : k ≤ q)
    (hk : (r.stateAt k).1.heap f = .two h i)
    (hq : (r.stateAt q).1.heap f ≠ .two h i) :
    ∃ p, k ≤ p ∧ p < q ∧
      (r.stateAt p).1.heap f = .two h i ∧
      (r.stateAt (p + 1)).1.heap f = .one i ∧
      (r.stateAt (p + 1)).1.proc i = (r.stateAt p).1.proc i := by
  revert hq
  induction hkq with
  | refl =>
    intro hq
    exact (hq hk).elim
  | @step s hks ih =>
    intro hsq
    by_cases hs : (r.stateAt s).1.heap f = .two h i
    · cases he : r.events.get? s with
      | none =>
        have hsame : r.stateAt (s + 1) = r.stateAt s := by simp [Path.stateAt, he]
        rw [hsame] at hsq
        exact (hsq hs).elim
      | some e =>
        obtain ⟨a, t⟩ := e
        have hstep := run.2 s a t he
        have hpost := Path.poststate he
        have hinv := inv_at hn run s
        have hne : h ≠ i := by
          have hnd := hinv.queueNoDup f
          rw [hs] at hnd
          exact hnd
        rcases waiter_persists_or_promoted hinv hstep hs with hstay | ⟨ha, _, hone⟩
        · rw [hpost] at hsq
          exact (hsq hstay).elim
        · refine ⟨s, hks, Nat.lt_succ_self s, hs, ?_, ?_⟩
          · rw [hpost]
            exact hone
          · rw [hpost]
            exact closed_step_proc_ne hstep (by rw [ha]; exact hne.symm)
    · obtain ⟨p, hkp, hps, hp, hp1, hproc⟩ := ih hs
      exact ⟨p, hkp, Nat.lt_succ_of_lt hps, hp, hp1, hproc⟩

/-! ### 3. Single-Phase Timed Steps and Exit Time Bound -/

private theorem resetFirst_step {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {k : Nat} {i : Fin n} (hpc : (r.stateAt k).1.proc i = .resetFirst) :
    ∃ m ≥ k, (r.stateAt (m + 1)).1.proc i = .resetSecond ∧
      ¬ ((r.stateAt (m + 1)).1.heap (firstFork i)).mem i ∧
      time (m + 1) ≤ time k + ℓ.val := by
  have hact := active_of_pc hn run
    (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
  obtain ⟨m, hkm, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed hn run hpt hact
  have hpc_m : (r.stateAt m).1.proc i = .resetFirst := (hstay m hkm le_rfl).1.trans hpc
  obtain ⟨hnext, _, _, _, hnotmem⟩ :=
    resetFirst_effect hn (inv_at hn run m) hpc_m hown (run.2 m a t he)
  exact ⟨m, hkm, by rw [Path.poststate he]; exact hnext,
    by rw [Path.poststate he]; exact hnotmem, htime⟩

private theorem resetSecond_step {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {k : Nat} {i : Fin n} (hpc : (r.stateAt k).1.proc i = .resetSecond) :
    ∃ m ≥ k, (r.stateAt (m + 1)).1.proc i = .leaveExit ∧
      ¬ ((r.stateAt (m + 1)).1.heap (secondFork i)).mem i ∧
      time (m + 1) ≤ time k + ℓ.val := by
  have hact := active_of_pc hn run
    (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
  obtain ⟨m, hkm, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed hn run hpt hact
  have hpc_m : (r.stateAt m).1.proc i = .resetSecond := (hstay m hkm le_rfl).1.trans hpc
  obtain ⟨hnext, _, _, _, hnotmem⟩ :=
    resetSecond_effect hn (inv_at hn run m) hpc_m hown (run.2 m a t he)
  exact ⟨m, hkm, by rw [Path.poststate he]; exact hnext,
    by rw [Path.poststate he]; exact hnotmem, htime⟩

private theorem leaveTry_step {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {k : Nat} {i : Fin n} (hpc : (r.stateAt k).1.proc i = .leaveTry) :
    ∃ m ≥ k, ReplyAt r m i .grant ∧ (r.stateAt (m + 1)).1.proc i = .crit ∧
      time (m + 1) ≤ time k + ℓ.val := by
  have hact := active_of_pc hn run
    (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
  obtain ⟨m, hkm, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed hn run hpt hact
  have hpc_m : (r.stateAt m).1.proc i = .leaveTry := (hstay m hkm le_rfl).1.trans hpc
  have ha := owned_step_leaveTry_eq hown (run.2 m a t he) hpc_m
  subst ha
  have hcrit := (step_grant_iff.mp (run.2 m _ t he)).2.1
  exact ⟨m, hkm, ⟨t, he⟩, by rw [Path.poststate he]; exact hcrit, htime⟩

private theorem leaveExit_step {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ : Duration} (hpt : ProcessTiming P r time ℓ)
    {k : Nat} {i : Fin n} (hpc : (r.stateAt k).1.proc i = .leaveExit) :
    ∃ m ≥ k, ReplyAt r m i .done ∧ time (m + 1) ≤ time k + ℓ.val := by
  have hact := active_of_pc hn run
    (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
  obtain ⟨m, hkm, a, t, he, hown, hstay, htime⟩ := next_owned_step_timed hn run hpt hact
  have hpc_m : (r.stateAt m).1.proc i = .leaveExit := (hstay m hkm le_rfl).1.trans hpc
  have ha := owned_step_leaveExit_eq hown (run.2 m a t he) hpc_m
  subst ha
  exact ⟨m, hkm, ⟨t, he⟩, htime⟩

/-- Unconditional `3 * ℓ` exit time bound for `RightLeftDP`. -/
theorem exit_time_bound {n : Nat} (hn : 2 ≤ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (ℓ : Duration) :
    ExitTimeBound P ℓ (3 * ℓ.val) := by
  intro r fair time hpt k i ⟨t, he⟩
  obtain ⟨_, hrf, _⟩ := step_release_of_invariant (inv_at hn fair.1 k) (fair.1.2 k _ t he)
  have hpc1 : (r.stateAt (k + 1)).1.proc i = .resetFirst := by
    rw [Path.poststate he]
    exact hrf
  obtain ⟨m₁, hm₁, hpc2, _, ht1⟩ := resetFirst_step hn fair.1 hpt hpc1
  obtain ⟨m₂, hm₂, hpc3, _, ht2⟩ := resetSecond_step hn fair.1 hpt hpc2
  obtain ⟨m₃, hm₃, hdone, ht3⟩ := leaveExit_step hn fair.1 hpt hpc3
  have htime : time (m₃ + 1) ≤ time (k + 1) + 3 * ℓ.val := by
    calc
      time (m₃ + 1) ≤ time (m₂ + 1) + ℓ.val := ht3
      _ ≤ (time (m₁ + 1) + ℓ.val) + ℓ.val := add_le_add ht2 le_rfl
      _ ≤ ((time (k + 1) + ℓ.val) + ℓ.val) + ℓ.val := add_le_add (add_le_add ht1 le_rfl) le_rfl
      _ = time (k + 1) + ((ℓ.val + ℓ.val) + ℓ.val) := by
            rw [add_assoc (time (k + 1)) ℓ.val ℓ.val,
              add_assoc (time (k + 1)) (ℓ.val + ℓ.val) ℓ.val]
      _ = time (k + 1) + 3 * ℓ.val := by rw [three_mul_eq]
  exact firstFrom_of_exists_timed hpt.1.mono (by omega) hdone htime

/-! ### 4. Two-Edge Timed Waiting Hierarchy and Lemma 11.3 -/

private theorem crit_releases_second {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c)
    {k : Nat} {h : Fin n} (hpc : (r.stateAt k).1.proc h = .crit) :
    ∃ q ≥ k, ¬ ((r.stateAt q).1.heap (secondFork h)).mem h ∧
      time q ≤ time k + linBound 1 2 c ℓ := by
  obtain ⟨m₁, hm₁, hrf, ht1⟩ := crit_to_resetFirst hn run hpt.1.mono hret hpc
  obtain ⟨m₂, hm₂, hrs, _, ht2⟩ := resetFirst_step hn run hpt hrf
  obtain ⟨m₃, hm₃, _, hnotmem, ht3⟩ := resetSecond_step hn run hpt hrs
  have htime := linBound_trans
    (linBound_trans (le_add_linBound_1_0 (ℓ := ℓ) ht1) (le_add_linBound_0_1 (c := c) ht2))
    (le_add_linBound_0_1 (c := c) ht3)
  exact ⟨m₃ + 1, by omega, hnotmem, htime⟩

/-- A current head of a second-stage fork releases it within `c + 4ℓ`. -/
private theorem second_fork_head_releases {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n)
    {U : Collection (sig n)} {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c)
    {k : Nat} {h : Fin n} (hh : ((r.stateAt k).1.heap (secondFork h)).head = some h) :
    ∃ q ≥ k, ¬ ((r.stateAt q).1.heap (secondFork h)).mem h ∧
      time q ≤ time k + linBound 1 4 c ℓ := by
  have hmay := (head_secondFork_phase heven (inv_at hn run k) hh).2
  rcases mayQueueStage_second_iff.mp hmay with hpc | hpc | hpc | hpc | hpc
  · have hact := active_of_pc hn run
      (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
    obtain ⟨m₁, hm₁, a, t, he, hown, hstay, ht1⟩ := next_owned_step_timed hn run hpt hact
    have hhead_m1 : ((r.stateAt m₁).1.heap (secondFork h)).head = some h :=
      head_persists_while_not_reset hn run hm₁ hh (fun s hks hsm => by
        have hs := (hstay s hks (Nat.le_of_lt hsm)).1.trans hpc
        rw [hs]
        exact ⟨(by intro e; cases e), (by intro e; cases e)⟩)
    have hpc_m1 : (r.stateAt m₁).1.proc h = .trySecond := (hstay m₁ hm₁ le_rfl).1.trans hpc
    have hlt : (r.stateAt (m₁ + 1)).1.proc h = .leaveTry := by
      rw [Path.poststate he]
      exact (pollSecond_advances_of_head hn hpc_m1 hhead_m1 hown (run.2 m₁ a t he)).1
    obtain ⟨m₂, hm₂, _, hcrit, ht2⟩ := leaveTry_step hn run hpt hlt
    obtain ⟨q, hq, hnotmem, ht3⟩ := crit_releases_second hn run hpt hret hcrit
    have htime := linBound_trans
      (linBound_trans (le_add_linBound_0_1 (c := c) ht1) (le_add_linBound_0_1 (c := c) ht2)) ht3
    exact ⟨q, by omega, hnotmem, htime⟩
  · obtain ⟨m₁, hm₁, _, hcrit, ht1⟩ := leaveTry_step hn run hpt hpc
    obtain ⟨q, hq, hnotmem, ht2⟩ := crit_releases_second hn run hpt hret hcrit
    have htime := linBound_weaken (a₂ := 1) (b₂ := 4)
      (linBound_trans (le_add_linBound_0_1 (c := c) ht1) ht2) (by omega) (by omega)
    exact ⟨q, by omega, hnotmem, htime⟩
  · obtain ⟨q, hq, hnotmem, ht1⟩ := crit_releases_second hn run hpt hret hpc
    exact ⟨q, hq, hnotmem, linBound_weaken ht1 (by omega) (by omega)⟩
  · obtain ⟨m₁, hm₁, hrs, _, ht1⟩ := resetFirst_step hn run hpt hpc
    obtain ⟨m₂, hm₂, _, hnotmem, ht2⟩ := resetSecond_step hn run hpt hrs
    have htime := linBound_weaken (a₂ := 1) (b₂ := 4)
      (linBound_trans (le_add_linBound_0_1 (c := c) ht1) (le_add_linBound_0_1 (c := c) ht2))
      (by omega) (by omega)
    exact ⟨m₂ + 1, by omega, hnotmem, htime⟩
  · obtain ⟨m₁, hm₁, _, hnotmem, ht1⟩ := resetSecond_step hn run hpt hpc
    exact ⟨m₁ + 1, by omega, hnotmem,
      linBound_weaken (le_add_linBound_0_1 (c := c) ht1) (by omega) (by omega)⟩

private theorem trySecond_head_to_grant {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration} (hpt : ProcessTiming P r time ℓ)
    {k : Nat} {i : Fin n}
    (hpc : (r.stateAt k).1.proc i = .trySecond)
    (hh : ((r.stateAt k).1.heap (secondFork i)).head = some i) :
    ∃ m ≥ k, ReplyAt r m i .grant ∧ (r.stateAt (m + 1)).1.proc i = .crit ∧
      time (m + 1) ≤ time k + linBound 0 2 c ℓ := by
  have hact := active_of_pc hn run
    (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
  obtain ⟨m₁, hm₁, a, t, he, hown, hstay, ht1⟩ := next_owned_step_timed hn run hpt hact
  have hhead_m1 : ((r.stateAt m₁).1.heap (secondFork i)).head = some i :=
    head_persists_while_not_reset hn run hm₁ hh (fun s hks hsm => by
      have hs := (hstay s hks (Nat.le_of_lt hsm)).1.trans hpc
      rw [hs]
      exact ⟨(by intro e; cases e), (by intro e; cases e)⟩)
  have hpc_m1 : (r.stateAt m₁).1.proc i = .trySecond := (hstay m₁ hm₁ le_rfl).1.trans hpc
  have hlt : (r.stateAt (m₁ + 1)).1.proc i = .leaveTry := by
    rw [Path.poststate he]
    exact (pollSecond_advances_of_head hn hpc_m1 hhead_m1 hown (run.2 m₁ a t he)).1
  obtain ⟨m₂, hm₂, hgrant, hcrit, ht2⟩ := leaveTry_step hn run hpt hlt
  have htime := linBound_trans (le_add_linBound_0_1 (c := c) ht1) (le_add_linBound_0_1 (c := c) ht2)
  exact ⟨m₂, by omega, hgrant, hcrit, htime⟩

private theorem trySecond_to_grant {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n)
    {U : Collection (sig n)} {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c)
    {k : Nat} {i : Fin n} (hpc : (r.stateAt k).1.proc i = .trySecond) :
    ∃ m ≥ k, ReplyAt r m i .grant ∧ (r.stateAt (m + 1)).1.proc i = .crit ∧
      time (m + 1) ≤ time k + linBound 1 7 c ℓ := by
  have hact := active_of_pc hn run
    (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
  obtain ⟨m₁, hm₁, a, t, he, hown, hstay, ht1⟩ := next_owned_step_timed hn run hpt hact
  have hpc_m1 : (r.stateAt m₁).1.proc i = .trySecond := (hstay m₁ hm₁ le_rfl).1.trans hpc
  rcases pollSecond_effect hn (inv_at hn run m₁) hpc_m1 hown (run.2 m₁ a t he) with
    ⟨hlt, _⟩ | ⟨_, h, _, htwo⟩
  · have hlt' : (r.stateAt (m₁ + 1)).1.proc i = .leaveTry := by
      rw [Path.poststate he]
      exact hlt
    obtain ⟨m₂, hm₂, hgrant, hcrit, ht2⟩ := leaveTry_step hn run hpt hlt'
    have htime := linBound_weaken (a₂ := 1) (b₂ := 7)
      (linBound_trans (le_add_linBound_0_1 (c := c) ht1) (le_add_linBound_0_1 (c := c) ht2))
      (by omega) (by omega)
    exact ⟨m₂, by omega, hgrant, hcrit, htime⟩
  · have htwo' : (r.stateAt (m₁ + 1)).1.heap (secondFork i) = .two h i := by
      rw [Path.poststate he]
      exact htwo
    have hhead_h : ((r.stateAt (m₁ + 1)).1.heap (secondFork i)).head = some h := by
      rw [htwo']
      rfl
    have hsf : secondFork h = secondFork i :=
      (head_secondFork_phase heven (inv_at hn run (m₁ + 1)) hhead_h).1
    have hhead_h' : ((r.stateAt (m₁ + 1)).1.heap (secondFork h)).head = some h := by
      rw [hsf]
      exact hhead_h
    obtain ⟨q, hq, hnotmem, ht2⟩ := second_fork_head_releases hn heven run hpt hret hhead_h'
    have hneq : (r.stateAt q).1.heap (secondFork i) ≠ .two h i := by
      intro heq
      apply hnotmem
      rw [hsf, heq]
      exact Or.inl rfl
    obtain ⟨p, hp1, hpq, hp_two, hp_one, hp_proc⟩ := waiter_promoted_of_neq hn run hq htwo' hneq
    have hp_sec : ((r.stateAt p).1.heap (secondFork i)).second = some i := by
      rw [hp_two]
      rfl
    have hpc_p1 : (r.stateAt (p + 1)).1.proc i = .trySecond :=
      hp_proc.trans (waiter_secondFork_pc heven (inv_at hn run p) hp_sec).2
    have hhead_p1 : ((r.stateAt (p + 1)).1.heap (secondFork i)).head = some i := by
      rw [hp_one]
      rfl
    obtain ⟨m₂, hm₂, hgrant, hcrit, ht3⟩ :=
      trySecond_head_to_grant hn run hpt (c := c) hpc_p1 hhead_p1
    have ht2' : time (p + 1) ≤ time (m₁ + 1) + linBound 1 4 c ℓ :=
      (hpt.1.mono hpq).trans ht2
    have htime := linBound_trans (linBound_trans (le_add_linBound_0_1 (c := c) ht1) ht2') ht3
    exact ⟨m₂, by omega, hgrant, hcrit, htime⟩

/-- Once `i` heads its first fork while trying, it receives `grant` within `c + 8ℓ`. -/
private theorem first_head_to_grant {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n)
    {U : Collection (sig n)} {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c)
    {k : Nat} {i : Fin n} (htry : At r k i = .trying)
    (hh : ((r.stateAt k).1.heap (firstFork i)).head = some i) :
    ∃ m ≥ k, ReplyAt r m i .grant ∧ (r.stateAt (m + 1)).1.proc i = .crit ∧
      time (m + 1) ≤ time k + linBound 1 8 c ℓ := by
  have hpc_or : (r.stateAt k).1.proc i = .tryFirst ∨
      (r.stateAt k).1.proc i = .trySecond ∨ (r.stateAt k).1.proc i = .leaveTry := by
    rw [At, (inv_at hn run k).regionAgree i] at htry
    exact expectedRegion_eq_trying_iff.mp htry
  rcases hpc_or with hpc | hpc | hpc
  · have hact := active_of_pc hn run
      (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
    obtain ⟨m₁, hm₁, a, t, he, hown, hstay, ht1⟩ := next_owned_step_timed hn run hpt hact
    have hhead_m1 : ((r.stateAt m₁).1.heap (firstFork i)).head = some i :=
      head_persists_while_not_reset hn run hm₁ hh (fun s hks hsm => by
        have hs := (hstay s hks (Nat.le_of_lt hsm)).1.trans hpc
        rw [hs]
        exact ⟨(by intro e; cases e), (by intro e; cases e)⟩)
    have hpc_m1 : (r.stateAt m₁).1.proc i = .tryFirst := (hstay m₁ hm₁ le_rfl).1.trans hpc
    have hts : (r.stateAt (m₁ + 1)).1.proc i = .trySecond := by
      rw [Path.poststate he]
      exact (pollFirst_advances_of_head hn hpc_m1 hhead_m1 hown (run.2 m₁ a t he)).1
    obtain ⟨m₂, hm₂, hgrant, hcrit, ht2⟩ := trySecond_to_grant hn heven run hpt hret hts
    have htime := linBound_trans (le_add_linBound_0_1 (c := c) ht1) ht2
    exact ⟨m₂, by omega, hgrant, hcrit, htime⟩
  · obtain ⟨m, hm, hgrant, hcrit, ht⟩ := trySecond_to_grant hn heven run hpt hret hpc
    exact ⟨m, hm, hgrant, hcrit, linBound_weaken ht (by omega) (by omega)⟩
  · obtain ⟨m, hm, hgrant, hcrit, ht⟩ := leaveTry_step hn run hpt hpc
    exact ⟨m, hm, hgrant, hcrit,
      linBound_weaken (le_add_linBound_0_1 (c := c) ht) (by omega) (by omega)⟩

/-- A current head of a first-stage fork releases it within `(c + 8ℓ) + c + ℓ = 2c + 9ℓ`. -/
private theorem first_fork_head_releases {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n)
    {U : Collection (sig n)} {P : TaskPartition (closed (machine n) U)}
    {r : Path (Config U) (Label (sig n))} (run : r.IsExecution (closed (machine n) U))
    {time : Nat → ℝ≥0} {ℓ c : Duration}
    (hpt : ProcessTiming P r time ℓ) (hret : TimedReturns r time c)
    {k : Nat} {h : Fin n} (hh : ((r.stateAt k).1.heap (firstFork h)).head = some h) :
    ∃ q ≥ k, ¬ ((r.stateAt q).1.heap (firstFork h)).mem h ∧
      time q ≤ time k + linBound 2 9 c ℓ := by
  have hmay := (head_firstFork_phase heven (inv_at hn run k) hh).2
  have of_trying : At r k h = .trying →
      ∃ q ≥ k, ¬ ((r.stateAt q).1.heap (firstFork h)).mem h ∧
        time q ≤ time k + linBound 2 9 c ℓ := by
    intro htry
    obtain ⟨m₁, hm₁, _, hcrit, ht1⟩ := first_head_to_grant hn heven run hpt hret htry hh
    obtain ⟨m₂, hm₂, hrf, ht2⟩ := crit_to_resetFirst hn run hpt.1.mono hret hcrit
    obtain ⟨m₃, hm₃, _, hnotmem, ht3⟩ := resetFirst_step hn run hpt hrf
    have htime := linBound_trans
      (linBound_trans ht1 (le_add_linBound_1_0 (ℓ := ℓ) ht2))
      (le_add_linBound_0_1 (c := c) ht3)
    exact ⟨m₃ + 1, by omega, hnotmem, htime⟩
  rcases mayQueueStage_first_iff.mp hmay with hpc | hpc | hpc | hpc | hpc
  · exact of_trying (by rw [At, (inv_at hn run k).regionAgree h, hpc]; rfl)
  · exact of_trying (by rw [At, (inv_at hn run k).regionAgree h, hpc]; rfl)
  · exact of_trying (by rw [At, (inv_at hn run k).regionAgree h, hpc]; rfl)
  · obtain ⟨m₁, hm₁, hrf, ht1⟩ := crit_to_resetFirst hn run hpt.1.mono hret hpc
    obtain ⟨m₂, hm₂, _, hnotmem, ht2⟩ := resetFirst_step hn run hpt hrf
    have htime := linBound_weaken (a₂ := 2) (b₂ := 9)
      (linBound_trans (le_add_linBound_1_0 (ℓ := ℓ) ht1) (le_add_linBound_0_1 (c := c) ht2))
      (by omega) (by omega)
    exact ⟨m₂ + 1, by omega, hnotmem, htime⟩
  · obtain ⟨m₁, hm₁, _, hnotmem, ht1⟩ := resetFirst_step hn run hpt hpc
    exact ⟨m₁ + 1, by omega, hnotmem,
      linBound_weaken (le_add_linBound_0_1 (c := c) ht1) (by omega) (by omega)⟩

/-- Lemma 11.3 (Lynch §11.3.2): `RightLeftDP` on an even ring of size `n ≥ 2`
satisfies the trying-region time bound `3 * c + 18 * ℓ`. -/
theorem lemma_11_3 {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c (3 * c.val + 18 * ℓ.val) := by
  intro r fair time hpt hret k i ⟨t, he⟩
  obtain ⟨_, htf, _⟩ := step_tryEntry_of_invariant (inv_at hn fair.1 k) (fair.1.2 k _ t he)
  have hpc1 : (r.stateAt (k + 1)).1.proc i = .tryFirst := by
    rw [Path.poststate he]
    exact htf
  have hact1 := active_of_pc hn fair.1
    (by rw [hpc1]; intro e; cases e) (by rw [hpc1]; intro e; cases e)
  obtain ⟨m₁, hm₁, a, t₁, he₁, hown₁, hstay₁, ht1⟩ := next_owned_step_timed hn fair.1 hpt hact1
  have hpc_m1 : (r.stateAt m₁).1.proc i = .tryFirst := (hstay₁ m₁ hm₁ le_rfl).1.trans hpc1
  rcases pollFirst_effect hn (inv_at hn fair.1 m₁) hpc_m1 hown₁ (fair.1.2 m₁ a t₁ he₁) with
    ⟨hts, _⟩ | ⟨_, h, _, htwo⟩
  · have hpc2 : (r.stateAt (m₁ + 1)).1.proc i = .trySecond := by
      rw [Path.poststate he₁]
      exact hts
    obtain ⟨m₂, hm₂, hgrant, _, ht2⟩ := trySecond_to_grant hn heven fair.1 hpt hret hpc2
    have htime : time (m₂ + 1) ≤ time (k + 1) + (3 * c.val + 18 * ℓ.val) := by
      rw [← linBound_3_18 c ℓ]
      exact linBound_weaken
        (linBound_trans (le_add_linBound_0_1 (c := c) ht1) ht2) (by omega) (by omega)
    exact firstFrom_of_exists_timed hpt.1.mono (by omega) hgrant htime
  · have htwo' : (r.stateAt (m₁ + 1)).1.heap (firstFork i) = .two h i := by
      rw [Path.poststate he₁]
      exact htwo
    have hhead_h : ((r.stateAt (m₁ + 1)).1.heap (firstFork i)).head = some h := by
      rw [htwo']
      rfl
    have hff : firstFork h = firstFork i :=
      (head_firstFork_phase heven (inv_at hn fair.1 (m₁ + 1)) hhead_h).1
    have hhead_h' : ((r.stateAt (m₁ + 1)).1.heap (firstFork h)).head = some h := by
      rw [hff]
      exact hhead_h
    obtain ⟨q, hq, hnotmem, ht2⟩ := first_fork_head_releases hn heven fair.1 hpt hret hhead_h'
    have hneq : (r.stateAt q).1.heap (firstFork i) ≠ .two h i := by
      intro heq
      apply hnotmem
      rw [hff, heq]
      exact Or.inl rfl
    obtain ⟨p, hp1, hpq, hp_two, hp_one, hp_proc⟩ :=
      waiter_promoted_of_neq hn fair.1 hq htwo' hneq
    have hp_sec : ((r.stateAt p).1.heap (firstFork i)).second = some i := by
      rw [hp_two]
      rfl
    have hpc_p1 : (r.stateAt (p + 1)).1.proc i = .tryFirst :=
      hp_proc.trans (waiter_firstFork_pc heven (inv_at hn fair.1 p) hp_sec).2
    have htry_p1 : At r (p + 1) i = .trying := by
      rw [At, (inv_at hn fair.1 (p + 1)).regionAgree i, hpc_p1]
      rfl
    have hhead_p1 : ((r.stateAt (p + 1)).1.heap (firstFork i)).head = some i := by
      rw [hp_one]
      rfl
    obtain ⟨m₂, hm₂, hgrant, _, ht3⟩ :=
      first_head_to_grant hn heven fair.1 hpt hret htry_p1 hhead_p1
    have ht2' : time (p + 1) ≤ time (m₁ + 1) + linBound 2 9 c ℓ :=
      (hpt.1.mono hpq).trans ht2
    have hfirst : time (m₁ + 1) ≤ time (k + 1) + linBound 0 1 c ℓ :=
      le_add_linBound_0_1 ht1
    have hwait : time (p + 1) ≤ time (k + 1) + linBound 2 10 c ℓ :=
      linBound_trans (a₁ := 0) (b₁ := 1) (a₂ := 2) (b₂ := 9) hfirst ht2'
    have htotal : time (m₂ + 1) ≤ time (k + 1) + linBound 3 18 c ℓ :=
      linBound_trans (a₁ := 2) (b₁ := 10) (a₂ := 1) (b₂ := 8) hwait ht3
    have htime := (linBound_3_18 c ℓ) ▸ htotal
    exact firstFrom_of_exists_timed hpt.1.mono (by omega) hgrant htime

/-! ### 5. Lockout-Freedom, `Solves`, Independent Progress, and Theorem 11.4 -/

/-- Lockout-freedom for `RightLeftDP` under any weakly fair process task partition. -/
theorem lockoutFree {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (hP : ProcessTasks P) :
    LockoutFree P :=
  let d : Duration := ⟨1, zero_lt_one⟩
  lemma_11_1_part1
    (fun _ hr _ hact => RightLeftDP.active_enabled hn hr hact)
    hP
    (lemma_11_3 hn heven U P d d)
    (exit_time_bound hn U P d)

/-- `RightLeftDP` solves the dining-philosophers resource allocation problem on
every even ring of size `n ≥ 2`. -/
theorem solves {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n) :
    Solves (needsExclusion (dpNeeds n)) (machine n) :=
  solves_of_lockoutFree
    (RightLeftDP.wellFormed hn)
    (RightLeftDP.quiescent hn)
    (RightLeftDP.exclusion hn)
    (fun U P hP => lockoutFree hn heven U P hP)

/-- Unconditional individual exit service on every fair execution. -/
theorem exit_service {n : Nat} (hn : 2 ≤ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (hP : ProcessTasks P) {r : Path (Config U) (Label (sig n))}
    (fair : r.IsFairExecution P) :
    IndividualService r .done := by
  let d : Duration := ⟨1, zero_lt_one⟩
  let tick : Duration := ⟨(1 : ℝ≥0) / 2, half_pos zero_lt_one⟩
  have hfit : tick.val + tick.val ≤ d.val := le_of_eq (add_halves (1 : ℝ≥0))
  obtain ⟨time, hpt, _⟩ :=
    fair_process_clock_of_service (P := P)
      (fun s i hact =>
        eventually_active_step_of_enabled
          (fun m j hm => RightLeftDP.active_enabled hn (reachable_at fair.1 m) hm)
          hP fair hact)
      fair.1 d d tick hfit hfit
  exact individual_service_of_timed fair.1 (exit_time_bound hn U P d r fair time hpt)

/-- Independent progress for the exit region. -/
theorem independentExitProgress {n : Nat} (hn : 2 ≤ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (hP : ProcessTasks P) :
    IndependentExitProgress (dpNeeds n) P := by
  intro r fair k i hexit _
  obtain ⟨l, hkl, hdone⟩ := exit_service hn U P hP fair k i hexit
  exact ⟨l, hkl, .inl hdone⟩

/-- Independent progress for the trying region. -/
theorem independentEntryProgress {n : Nat} (hn : 2 ≤ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (hP : ProcessTasks P) :
    IndependentEntryProgress (dpNeeds n) P := by
  intro r fair k i htry hrem
  by_contra hcontra
  have hnoGrant : ∀ l ≥ k, ¬ ReplyAt r l i .grant :=
    fun l hl hg => hcontra ⟨l, hl, .inl hg⟩
  have hnoTry : ∀ l ≥ k, ∀ j, Overlap (dpNeeds n) i j → ¬ RequestAt r l j .tryEntry :=
    fun l hl j hj hreq => hcontra ⟨l, hl, .inr ⟨j, hj, hreq⟩⟩
  have rem_stays : ∀ m ≥ k, ∀ j, Overlap (dpNeeds n) i j → At r m j = .remainder := by
    intro m hm
    induction hm with
    | refl => exact hrem
    | @step s hks ih =>
      intro j hj
      have hsj : At r s j = .remainder := ih j hj
      cases he : r.events.get? s with
      | none =>
        simpa [At, Path.stateAt, he] using hsj
      | some e =>
        obtain ⟨⟨j', op⟩, t⟩ := e
        have hstep := fair.1.2 s ⟨j', op⟩ t he
        rw [At, Path.poststate he]
        by_cases hjj : j = j'
        · subst j'
          cases op with
          | port d b =>
            cases d with
            | input =>
              change Request at b
              cases b with
              | tryEntry => exact (hnoTry s hks j hj ⟨t, he⟩).elim
              | release =>
                obtain ⟨_, _, _, _, hcrit, _, _⟩ :=
                  step_release_of_invariant (inv_at hn fair.1 s) hstep
                rw [At] at hsj
                rw [hsj] at hcrit
                cases hcrit
            | output =>
              change Reply at b
              have hsrc :=
                RightLeftDP.wellFormed hn U (r.stateAt s) (reachable_at fair.1 s) j b t hstep
              rw [At] at hsj
              rw [hsj] at hsrc
              cases b <;> cases hsrc
          | internal a =>
            obtain ⟨_, _, _, huser, _⟩ := closed_step_internal_iff.mp hstep
            exact (congrArg U.region huser).trans hsj
          | access x a =>
            obtain ⟨_, _, _, _, huser, _⟩ := closed_step_access_iff.mp hstep
            exact (congrArg U.region huser).trans hsj
          | user a =>
            obtain ⟨_, _, _, hint, _⟩ := closed_step_user_iff.mp hstep
            exact (U.silent hint).trans hsj
        · exact (closed_step_region_ne hstep hjj).trans hsj
  have hserv : ∀ m, Active (At r m i) → ∃ j ≥ m, r.EventAt (Owned i) j :=
    fun m hact =>
      eventually_active_step_of_enabled
        (fun s j hj => RightLeftDP.active_enabled hn (reachable_at fair.1 s) hj)
        hP fair hact
  have no_leaveTry : ∀ m ≥ k, (r.stateAt m).1.proc i = .leaveTry → False := by
    intro m hm hpc
    have hact := active_of_pc hn fair.1
      (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
    obtain ⟨j, hmj, hev⟩ := hserv m hact
    obtain ⟨m₁, hm₁, _, a, t, he, hown, hstay⟩ := next_owned_step_of_service hn fair.1 hact hmj hev
    have hpc₁ : (r.stateAt m₁).1.proc i = .leaveTry := (hstay m₁ hm₁ le_rfl).1.trans hpc
    have ha := owned_step_leaveTry_eq hown (fair.1.2 m₁ a t he) hpc₁
    subst ha
    exact hnoGrant m₁ (hm.trans hm₁) ⟨t, he⟩
  have no_trySecond : ∀ m ≥ k, (r.stateAt m).1.proc i = .trySecond → False := by
    intro m hm hpc
    have hact := active_of_pc hn fair.1
      (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
    obtain ⟨j, hmj, hev⟩ := hserv m hact
    obtain ⟨m₁, hm₁, _, a, t, he, hown, hstay⟩ := next_owned_step_of_service hn fair.1 hact hmj hev
    have hpc₁ : (r.stateAt m₁).1.proc i = .trySecond := (hstay m₁ hm₁ le_rfl).1.trans hpc
    have hunb := forks_unblocked_of_neighbors_rem (inv_at hn fair.1 m₁)
      (rem_stays m₁ (hm.trans hm₁)) (secondFork i) (forkOf_mem_dpNeeds i .second)
    have hnext : (r.stateAt (m₁ + 1)).1.proc i = .leaveTry := by
      rw [Path.poststate he]
      rcases hunb with hempty | hhead
      · exact (pollSecond_advances_of_empty hn hpc₁ hempty hown (fair.1.2 m₁ a t he)).1
      · exact (pollSecond_advances_of_head hn hpc₁ hhead hown (fair.1.2 m₁ a t he)).1
    exact no_leaveTry (m₁ + 1) (by omega) hnext
  have no_tryFirst : ∀ m ≥ k, (r.stateAt m).1.proc i = .tryFirst → False := by
    intro m hm hpc
    have hact := active_of_pc hn fair.1
      (by rw [hpc]; intro e; cases e) (by rw [hpc]; intro e; cases e)
    obtain ⟨j, hmj, hev⟩ := hserv m hact
    obtain ⟨m₁, hm₁, _, a, t, he, hown, hstay⟩ := next_owned_step_of_service hn fair.1 hact hmj hev
    have hpc₁ : (r.stateAt m₁).1.proc i = .tryFirst := (hstay m₁ hm₁ le_rfl).1.trans hpc
    have hunb := forks_unblocked_of_neighbors_rem (inv_at hn fair.1 m₁)
      (rem_stays m₁ (hm.trans hm₁)) (firstFork i) (forkOf_mem_dpNeeds i .first)
    have hnext : (r.stateAt (m₁ + 1)).1.proc i = .trySecond := by
      rw [Path.poststate he]
      rcases hunb with hempty | hhead
      · exact (pollFirst_advances_of_empty hn hpc₁ hempty hown (fair.1.2 m₁ a t he)).1
      · exact (pollFirst_advances_of_head hn hpc₁ hhead hown (fair.1.2 m₁ a t he)).1
    exact no_trySecond (m₁ + 1) (by omega) hnext
  have hpc_k : (r.stateAt k).1.proc i = .tryFirst ∨
      (r.stateAt k).1.proc i = .trySecond ∨ (r.stateAt k).1.proc i = .leaveTry := by
    rw [At, (inv_at hn fair.1 k).regionAgree i] at htry
    exact expectedRegion_eq_trying_iff.mp htry
  rcases hpc_k with hpc | hpc | hpc
  · exact no_tryFirst k le_rfl hpc
  · exact no_trySecond k le_rfl hpc
  · exact no_leaveTry k le_rfl hpc

/-- Independent progress (both trying and exit) for a fixed user collection and task partition. -/
theorem independentProgress {n : Nat} (hn : 2 ≤ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (hP : ProcessTasks P) :
    IndependentProgress (dpNeeds n) P :=
  ⟨independentEntryProgress hn U P hP, independentExitProgress hn U P hP⟩

/-- Algorithm-level independent progress for `RightLeftDP`. -/
theorem hasIndependentProgress {n : Nat} (hn : 2 ≤ n) :
    HasIndependentProgress (dpNeeds n) (machine n) :=
  fun U P hP => independentProgress hn U P hP

/-- Theorem 11.4 (Lynch §11.3.2): for every even `n ≥ 2`, `RightLeftDP` solves
the dining-philosophers problem with independent progress, lockout-freedom,
trying-region time bound `3 * c + 18 * ℓ`, and exit-region time bound `3 * ℓ`. -/
theorem theorem_11_4 {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n) :
    Solves (needsExclusion (dpNeeds n)) (machine n) ∧
    HasIndependentProgress (dpNeeds n) (machine n) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)),
      ProcessTasks P → LockoutFree P) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)) (ℓ c : Duration),
      TryingTimeBound P ℓ c (3 * c.val + 18 * ℓ.val)) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)) (ℓ : Duration),
      ExitTimeBound P ℓ (3 * ℓ.val)) :=
  ⟨solves hn heven,
   hasIndependentProgress hn,
   fun U P hP => lockoutFree hn heven U P hP,
   fun U P ℓ c => lemma_11_3 hn heven U P ℓ c,
   fun U P ℓ => exit_time_bound hn U P ℓ⟩

end DistributedAlgorithms.ResourceAllocation.RightLeftDP

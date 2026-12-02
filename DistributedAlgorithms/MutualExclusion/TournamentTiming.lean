import DistributedAlgorithms.MutualExclusion.TournamentTimingSteps
import DistributedAlgorithms.MutualExclusion.TournamentTimingPorts
import DistributedAlgorithms.MutualExclusion.TournamentTimingSides
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Lynch, *Distributed Algorithms* (1996), §10.5.3, Theorem 10.19.
Trying-region time bound for the tournament mutual exclusion algorithm on
`n = 2 ^ h` processes (including `h = 0`): every first grant occurs within
`(n - 1) * c + 12 * n ^ 2 * ℓ` of its own trying-entry input. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA SharedMemory.LocalReplay
open scoped NNReal

private theorem coefficient_step (k : ℕ) :
    (2 * ((2 ^ k - 1 : ℕ) : ℝ≥0) + 1) = ((2 ^ (k + 1) - 1 : ℕ) : ℝ≥0) := by
  have positive : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have eq : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
    rw [pow_succ]
    omega
  exact_mod_cast eq

private theorem tournamentUniformClock (F : ℕ → ℝ≥0) (c overhead initial : ℝ≥0)
    (base : F 0 ≤ initial)
    (step : ∀ k, F (k + 1) ≤ 2 * F k + c + overhead) (k : ℕ) :
    F k ≤ 2 ^ k * initial + ((2 ^ k - 1 : ℕ) : ℝ≥0) * (c + overhead) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    calc
      F (k + 1) ≤ 2 * F k + c + overhead := step k
      _ ≤ 2 * (2 ^ k * initial + ((2 ^ k - 1 : ℕ) : ℝ≥0) * (c + overhead))
          + c + overhead := by gcongr
      _ = 2 ^ (k + 1) * initial
          + (2 * ((2 ^ k - 1 : ℕ) : ℝ≥0) + 1) * (c + overhead) := by
        rw [pow_succ]
        ring
      _ = _ := by rw [coefficient_step]

private def W (h : Nat) (ℓ c : Duration) : Nat → ℝ≥0
  | 0 => ℓ.val
  | d + 1 => 2 * W h ℓ c d + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val

private theorem budget_le (h : Nat) (ℓ c : Duration) :
    W h ℓ c h ≤ ((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val + 12 * (2 ^ h : ℝ≥0) ^ 2 * ℓ.val := by
  have hclock :=
    tournamentUniformClock (W h ℓ c) c.val (11 * (2 ^ h : ℝ≥0) * ℓ.val) ℓ.val
      (le_refl _) (fun _ => le_refl _) h
  have hsub : ((2 ^ h - 1 : ℕ) : ℝ≥0) ≤ (2 ^ h : ℝ≥0) := by
    have hcast : ((2 ^ h - 1 : ℕ) : ℝ≥0) ≤ ((2 ^ h : ℕ) : ℝ≥0) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at hcast
  have hone : (1 : ℝ≥0) ≤ (2 ^ h : ℝ≥0) := by
    have hcast : ((1 : ℕ) : ℝ≥0) ≤ ((2 ^ h : ℕ) : ℝ≥0) :=
      Nat.cast_le.mpr (Nat.one_le_pow h 2 (by decide))
    rwa [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
  have hsq : (2 ^ h : ℝ≥0) ≤ (2 ^ h : ℝ≥0) ^ 2 := by
    calc
      (2 ^ h : ℝ≥0) = (2 ^ h : ℝ≥0) * 1 := (mul_one _).symm
      _ ≤ (2 ^ h : ℝ≥0) * (2 ^ h : ℝ≥0) := by gcongr
      _ = (2 ^ h : ℝ≥0) ^ 2 := by ring
  calc
    W h ℓ c h
        ≤ 2 ^ h * ℓ.val + ((2 ^ h - 1 : ℕ) : ℝ≥0) * (c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val) :=
      hclock
    _ = ((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val
        + (2 ^ h + ((2 ^ h - 1 : ℕ) : ℝ≥0) * (11 * (2 ^ h : ℝ≥0))) * ℓ.val := by ring
    _ ≤ ((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val
        + ((2 ^ h : ℝ≥0) ^ 2 + (2 ^ h : ℝ≥0) * (11 * (2 ^ h : ℝ≥0))) * ℓ.val := by gcongr
    _ = ((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val + 12 * (2 ^ h : ℝ≥0) ^ 2 * ℓ.val := by ring

section
variable {h : Nat} {U : Collection (signature h)}
  {P : TaskPartition (closed (machine h) U)} {r : Run U}
  {time : Nat → ℝ≥0} {ℓ c : Duration}

private def Above (k : Nat) (p : PC h) : Prop :=
  p = .grant ∨ ∃ (l : Level h) (phase : Phase h), p = .round l phase ∧ k ≤ l.val

private def ServiceAbove (r : Run U) (time : Nat → ℝ≥0) (k : Nat) (T : ℝ≥0) : Prop :=
  ∀ s i, Above k (pc r s i) → Within time s T (fun u => pc r u i = .critical)

private theorem above_next (l : Nat) : Above l (next h l) := by
  unfold next
  split
  · rename_i hl
    exact .inr ⟨⟨l, hl⟩, .setFlag, rfl, le_refl _⟩
  · exact .inl rfl

private theorem above_h_eq_grant {p : PC h} (hp : Above h p) : p = .grant := by
  rcases hp with rfl | ⟨l, _, _, hle⟩
  · rfl
  · exact absurd l.isLt (Nat.not_lt.mpr hle)

private theorem above_split {k : Level h} {p : PC h} (hp : Above k.val p) :
    Above (k.val + 1) p ∨ ∃ phase, p = .round k phase := by
  rcases hp with rfl | ⟨l, phase, rfl, hle⟩
  · exact .inl (.inl rfl)
  · by_cases hkl : k.val = l.val
    · have hlk : l = k := Fin.ext hkl.symm
      subst hlk
      exact .inr ⟨phase, rfl⟩
    · exact .inl (.inr ⟨l, phase, rfl, by omega⟩)

private theorem round_overhead_le (k : Level h) :
    4 * PassSteps k + 3 ≤ 11 * (2 ^ h : ℝ≥0) := by
  have hk : 2 ^ k.val ≤ 2 ^ h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt k.isLt)
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hnat : 4 * (2 ^ k.val + 1) + 3 ≤ 11 * 2 ^ h := by omega
  have hcast : ((4 * (2 ^ k.val + 1) + 3 : ℕ) : ℝ≥0) ≤ ((11 * 2 ^ h : ℕ) : ℝ≥0) :=
    Nat.cast_le.mpr hnat
  dsimp only [PassSteps]
  push_cast at hcast ⊢
  exact hcast

private theorem prepare_poll (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    {phase : Phase h} (start : pc r s i = .round k phase) :
    Within time s (2 * ℓ.val) (fun u => Poll k (pc r u i)) := by
  cases phase with
  | setFlag =>
    have h1 := step_setFlag H start
    have h2 : Within time s (ℓ.val + ℓ.val) (fun u => Poll k (pc r u i)) :=
      h1.trans (fun u _ hu =>
      (step_setTurn H hu).mono (le_refl _) (fun v _ hv => .inl ⟨opponents i k, ∅, hv.1⟩))
    exact h2.mono (le_of_eq (two_mul ℓ.val).symm) (fun _ _ h => h)
  | setTurn =>
    exact (step_setTurn H start).mono
      (by rw [two_mul]; exact le_self_add)
      (fun u _ hu => .inl ⟨opponents i k, ∅, hu.1⟩)
  | scan R L =>
    exact ⟨s, le_refl _, .inl ⟨R, L, start⟩, le_self_add⟩
  | testTurn =>
    exact ⟨s, le_refl _, .inr start, le_self_add⟩

private theorem reset_clears (H : Schedule P r time ℓ c) {s : Nat}
    {i j : Leaf h} {k : Level h}
    (opp : j ∈ opponents i k) (start : pc r s j = .reset) :
    Within time s ℓ.val
      (fun u => ∀ a ∈ opponents i k, LowOrPending k (pc r u a)) := by
  obtain ⟨b, sb, stay, diff, mv, due⟩ := next_change H.run H.steps start (.inr rfl)
  have before := stay b sb le_rfl
  have resetDone := (reset_move mv diff).1
  obtain ⟨actor, _, frame⟩ := projected H.run b
  have actorEq : actor = j := by
    by_contra ne
    exact diff ((frame j (Ne.symm ne)).trans before)
  have jHigh : k.val < (flag r b j).val := by
    rw [flag_eq H.run, before]
    simp [PC.flag]
  refine ⟨b + 1, Nat.le_succ_of_le sb, ?_, due⟩
  intro a ha
  by_cases same : a = j
  · subst a
    exact Or.inl (by rw [resetDone]; simp [PC.flag])
  · have low : (flag r b a).val ≤ k.val := by
      by_contra! hi
      exact same (high_opponent_unique (reachable_at H.run b) ha opp hi jHigh)
    refine Or.inl ?_
    rw [frame a (actorEq ▸ same)]
    simpa only [flag_eq H.run] using low
private theorem critical_clears (H : Schedule P r time ℓ c) {s : Nat} {i j : Leaf h}
    {k : Level h} (opp : j ∈ opponents i k) (held : pc r s j = .critical) :
    Within time s (c.val + ℓ.val) (fun u => ∀ a ∈ opponents i k, LowOrPending k (pc r u a)) := by
  obtain ⟨g, gs, _, m, sm, ⟨_, rel, _⟩, due⟩ := timing_current_residence H.run H.returns held
  have hrst : pc r (m + 1) j = .reset := timing_release_post H.run rel
  obtain ⟨u, mu, clear, finish⟩ := reset_clears H opp hrst
  have prior : time (g + 1) ≤ time s := H.steps.1.mono gs
  refine ⟨u, by omega, clear, ?_⟩
  calc
    time u ≤ time (m + 1) + ℓ.val := finish
    _ ≤ (time (g + 1) + c.val) + ℓ.val := by gcongr
    _ ≤ (time s + c.val) + ℓ.val := by gcongr
    _ = time s + (c.val + ℓ.val) := by ring

private theorem not_lowOrPending_cases {k : Level h} {p : PC h} (hnot : ¬ LowOrPending k p) :
    Poll k p ∨ Above (k.val + 1) p ∨ p = .critical ∨ p = .reset := by
  cases p with
  | rem =>
    exact (hnot (.inl (by simp [PC.flag]))).elim
  | done =>
    exact (hnot (.inl (by simp [PC.flag]))).elim
  | grant =>
    exact .inr (.inl (.inl rfl))
  | critical =>
    exact .inr (.inr (.inl rfl))
  | reset =>
    exact .inr (.inr (.inr rfl))
  | round l phase =>
    by_cases hlt : l.val < k.val
    · exfalso
      apply hnot
      left
      cases phase <;>
        simp only [PC.flag, Fin.val_castSucc, Fin.val_succ] <;>
        omega
    · by_cases heq : l.val = k.val
      · have hlk : l = k := Fin.ext heq
        subst hlk
        cases phase with
        | setFlag =>
          exact (hnot (.inl (by simp [PC.flag]))).elim
        | setTurn =>
          exact (hnot (.inr rfl)).elim
        | scan R L =>
          exact .inl (.inl ⟨R, L, rfl⟩)
        | testTurn =>
          exact .inl (.inr rfl)
      · exact .inr (.inl (.inr ⟨l, phase, rfl, by omega⟩))

private theorem clear_active_opponent (H : Schedule P r time ℓ c) {s : Nat} {i j : Leaf h}
    {k : Level h} {T : ℝ≥0} (ih : ServiceAbove r time (k.val + 1) T)
    (opp : j ∈ opponents i k) (own : owner r s (comp i k) = role i k)
    (active : ¬ LowOrPending k (pc r s j)) :
    Within time s (T + c.val + (PassSteps k + 1) * ℓ.val)
      (fun u => ∀ a ∈ opponents i k, LowOrPending k (pc r u a)) := by
  have hclearAbove :
      ∀ {t : Nat}, Above (k.val + 1) (pc r t j) →
        Within time t (T + (c.val + ℓ.val))
          (fun u => ∀ a ∈ opponents i k, LowOrPending k (pc r u a)) := by
    intro t habove
    exact (ih t j habove).trans (fun u _ hcrit => critical_clears H opp hcrit)
  rcases not_lowOrPending_cases active with hpollJ | habove | hcrit | hrst
  · have hfav : owner r s (comp j k) ≠ role j k := by
      have ⟨hcomp, hrole⟩ := mem_opponents.mp opp
      rw [hcomp, own]
      exact hrole.symm
    have hwin := favorable H hpollJ hfav
    have hfin := hwin.trans (fun u _ hwon =>
      hclearAbove (by rw [hwon]; exact above_next (k.val + 1)))
    exact hfin.mono (le_of_eq (by ring)) (fun _ _ h => h)
  · exact (hclearAbove habove).mono
      (calc
        T + (c.val + ℓ.val) ≤ T + (c.val + ℓ.val) + PassSteps k * ℓ.val := le_self_add
        _ = T + c.val + (PassSteps k + 1) * ℓ.val := by ring)
      (fun _ _ h => h)
  · exact (critical_clears H opp hcrit).mono
      (calc
        c.val + ℓ.val ≤ (c.val + ℓ.val) + (T + PassSteps k * ℓ.val) := le_self_add
        _ = T + c.val + (PassSteps k + 1) * ℓ.val := by ring)
      (fun _ _ h => h)
  · exact (reset_clears H opp hrst).mono
      (calc
        ℓ.val ≤ ℓ.val + (T + c.val + PassSteps k * ℓ.val) := le_self_add
        _ = T + c.val + (PassSteps k + 1) * ℓ.val := by ring)
      (fun _ _ h => h)

private theorem win_from_poll (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    {T : ℝ≥0} (ih : ServiceAbove r time (k.val + 1) T) (hpoll : Poll k (pc r s i)) :
    Within time s (T + c.val + (4 * PassSteps k + 1) * ℓ.val) (WonAt r i k) := by
  by_cases own : owner r s (comp i k) = role i k
  · by_cases allLow : ∀ j ∈ opponents i k, LowOrPending k (pc r s j)
    · exact (poll_of_all_lowOrPending H hpoll allLow).mono
        (calc
          (3 * PassSteps k) * ℓ.val
              ≤ (3 * PassSteps k) * ℓ.val + (T + c.val + (PassSteps k + 1) * ℓ.val) := le_self_add
          _ = T + c.val + (4 * PassSteps k + 1) * ℓ.val := by ring)
        (fun _ _ h => h)
    · have hex : ∃ j ∈ opponents i k, ¬ LowOrPending k (pc r s j) := by
        classical
        by_contra hnone
        apply allLow
        intro j hj
        by_contra hnot
        exact hnone ⟨j, hj, hnot⟩
      obtain ⟨j, opp, active⟩ := hex
      obtain ⟨t, st, allLowT, dueT⟩ := clear_active_opponent H ih opp own active
      by_cases early : ∃ b, s ≤ b ∧ b ≤ t ∧ WonAt r i k b
      · obtain ⟨b, sb, bt, hwon⟩ := early
        refine ⟨b, sb, hwon, ?_⟩
        calc
          time b ≤ time t := H.steps.1.mono bt
          _ ≤ time s + (T + c.val + (PassSteps k + 1) * ℓ.val) := dueT
          _ ≤ time s + (T + c.val + (PassSteps k + 1) * ℓ.val) + (3 * PassSteps k) * ℓ.val :=
            le_self_add
          _ = time s + (T + c.val + (4 * PassSteps k + 1) * ℓ.val) := by ring
      · have miss : ∀ b, s ≤ b → b ≤ t → ¬ WonAt r i k b :=
          fun b sb bt hwon => early ⟨b, sb, bt, hwon⟩
        have hpollT : Poll k (pc r t i) := (polling_interval H.run hpoll st miss).1
        obtain ⟨u, tu, hwonU, dueU⟩ := poll_of_all_lowOrPending H hpollT allLowT
        refine ⟨u, le_trans st tu, hwonU, ?_⟩
        calc
          time u ≤ time t + (3 * PassSteps k) * ℓ.val := dueU
          _ ≤ (time s + (T + c.val + (PassSteps k + 1) * ℓ.val)) + (3 * PassSteps k) * ℓ.val := by
            gcongr
          _ = time s + (T + c.val + (4 * PassSteps k + 1) * ℓ.val) := by ring
  · exact (favorable H hpoll own).mono
      (calc
        PassSteps k * ℓ.val
            ≤ PassSteps k * ℓ.val + (T + c.val + (3 * PassSteps k + 1) * ℓ.val) := le_self_add
        _ = T + c.val + (4 * PassSteps k + 1) * ℓ.val := by ring)
      (fun _ _ h => h)

private theorem round_step (H : Schedule P r time ℓ c) (k : Level h) {T : ℝ≥0}
    (ih : ServiceAbove r time (k.val + 1) T) :
    ServiceAbove r time k.val (2 * T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val) := by
  intro s i hp
  rcases above_split hp with habove | ⟨phase, hround⟩
  · exact (ih s i habove).mono
      (calc
        T ≤ T + (T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val) := le_self_add
        _ = 2 * T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val := by ring)
      (fun _ _ h => h)
  · have hprep := prepare_poll H hround
    have hwin := hprep.trans (fun u _ hpoll => win_from_poll H ih hpoll)
    have hcrit := hwin.trans (fun v _ hwon =>
      ih v i (by rw [hwon]; exact above_next (k.val + 1)))
    have hov : 4 * PassSteps k + 3 ≤ 11 * (2 ^ h : ℝ≥0) := round_overhead_le k
    exact hcrit.mono
      (calc
        2 * ℓ.val + (T + c.val + (4 * PassSteps k + 1) * ℓ.val) + T
            = 2 * T + c.val + (4 * PassSteps k + 3) * ℓ.val := by ring
        _ ≤ 2 * T + c.val + (11 * (2 ^ h : ℝ≥0)) * ℓ.val := by gcongr
        _ = 2 * T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val := by ring)
      (fun _ _ h => h)

private theorem service_above (H : Schedule P r time ℓ c) :
    ∀ d k, d + k = h → ServiceAbove r time k (W h ℓ c d) := by
  intro d
  induction d with
  | zero =>
    intro k hk s i hp
    have hkh : k = h := by omega
    rw [hkh] at hp
    exact step_grant H (above_h_eq_grant hp)
  | succ d ih =>
    intro k hk
    have hklt : k < h := by omega
    exact round_step H ⟨k, hklt⟩ (ih (k + 1) (by omega))

end

/-- Lynch §10.5.3, Theorem 10.19. With `n = 2 ^ h` processes, every first grant
is due within `(n - 1) * c + 12 * n ^ 2 * ℓ` of its own trying entry. -/
theorem theorem_10_19 {h : Nat} {U : Collection (signature h)}
    {P : TaskPartition (closed (machine h) U)} (ℓ c : Duration) :
    TryingTimeBound P ℓ c
      (((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val + 12 * (2 ^ h : ℝ≥0) ^ 2 * ℓ.val) := by
  classical
  intro r fair time steps returns k i entry
  have post : pc r (k + 1) i = next h 0 := timing_entry_post fair.1 entry
  have start : Above 0 (pc r (k + 1) i) := by
    rw [post]
    exact above_next 0
  obtain ⟨u, ku, held, due⟩ :=
    service_above ⟨fair.1, steps, returns⟩ h 0 (Nat.add_zero h) (k + 1) i start
  have outside : At r (k + 1) i ≠ .critical := by
    rw [region_eq fair.1 (k + 1) i, post, next_region]
    decide
  have inCrit : At r u i = .critical := by
    rw [region_eq fair.1 u i, held]
    rfl
  obtain ⟨g, kg, gu, out⟩ := timing_grant_in_interval fair.1 ku outside inCrit
  have seen : ∃ j, k + 1 ≤ j ∧ ReplyAt r j i .grant := ⟨g, kg, out⟩
  refine ⟨Nat.find seen, ⟨(Nat.find_spec seen).1, (Nat.find_spec seen).2,
    fun j lo lt hit => Nat.find_min seen lt ⟨lo, hit⟩⟩, ?_⟩
  have first : Nat.find seen ≤ g := Nat.find_min' seen ⟨kg, out⟩
  calc
    time (Nat.find seen + 1) ≤ time u := steps.1.mono (by omega)
    _ ≤ time (k + 1) + W h ℓ c h := due
    _ ≤ time (k + 1) + (((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val + 12 * (2 ^ h : ℝ≥0) ^ 2 * ℓ.val) := by
      gcongr
      exact budget_le h ℓ c

#print axioms theorem_10_19

end DistributedAlgorithms.MutualExclusion.Tournament

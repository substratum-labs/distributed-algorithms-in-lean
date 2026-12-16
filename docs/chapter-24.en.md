# Chapter 24 · Exclusion using timing bounds

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Fischer’s single-register algorithm needs timing bounds for safety. FischerS preserves safety under arbitrary interleaving and uses timing bounds for trying progress. Two lower bounds quantify the cost of weaker timing or storage.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/24"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 22 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[§24.1 · Shared memory and timed progress](#section-24-1) · [§24.2 · Fischer’s single-register algorithm](#section-24-2) · [§24.3 · Resilience to timing failures](#section-24-3) · [§24.4.1 · A time lower bound with one register](#section-24-4) · [§24.4.2 · A register lower bound under eventual timing](#section-24-5) · [§24.5 · Bibliographic notes](#section-24-6)

<a id="section-24-1"></a>

## §24.1 · Shared memory and timed progress

Each user can request entry from remainder and signal exit from the critical region. Entry and return to remainder are separate observable steps. During trying and release, each process step has finite step bounds 0 < a ≤ b. Critical and remainder stays are user-controlled. Exclusion is a property of reachable states. Collective progress starts with a contender and no current critical occupant. These bounds constrain the controlled steps, not the elapsed time of a user’s critical stay. A deadline for a particular requester is a stronger claim than a deadline for some contender.

<a id="section-24-2"></a>

## §24.2 · Fischer’s single-register algorithm

A process reads the register as empty, writes its identifier in a separate atomic step, then takes k − 1 local delay steps and tests for its identifier on the k-th step after the write, for k ≥ 1. It retries after a failed test. The successful test and entry are separate, as are clearing the register and returning to remainder. For b < k·a, the successful test occurs after every outstanding write deadline, ensuring mutual exclusion in the counted model. Under this strict inequality, in a time-divergent run with a current contender and no current critical occupant, some process enters the critical region within (2k + 4)b. In a time-divergent run a process in the releasing state returns to remainder within 2b, independently of the strict delay inequality. At equality a tied test and write can leave two processes critical. This formalization counts the delay as local steps, as in [Lynch and Shavit’s original analysis](https://groups.csail.mit.edu/tds/papers/Lynch/RTSS92.pdf). In the separate check task, the ownership test has the window [ka, kb] after the write. Ordinary controlled actions retain [a, b]. Each counted execution projects to this model by replacing its no-ops with zero-duration time steps, preserving admissibility, critical occupancy, and the order and times of actions that remain. Conversely, in every time-divergent separate-check run, each wait has a future check. Dividing the write-to-check interval into k equal gaps schedules k − 1 hidden local steps while preserving deadline bounds and the exact order and times of the original observations. The timed model has its own exclusion proof under b < ka and inherits the overlap at equality. [Lynch’s lecture on timing-based systems](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec25/)

<a id="section-24-3"></a>

## §24.3 · Resilience to timing failures

FischerS uses an outer register to select contenders and two inner registers to protect entry. The outer check admits a process to the inner protocol. The process writes its identifier to x, reads y, sets y when its read observed zero, and then separately checks x. A failed check of x retries without clearing y. After the user leaves the critical region, the process clears y before releasing the outer register. The Lean proofs cover well-formedness and mutual exclusion of the atomic algorithm under arbitrary interleaving. The same safety argument applies to the inner protocol on its own. A reachable two-process execution leaves both contenders retrying with y set. In every continuation from that state they remain outside the critical region. For the three-register construction, let B be the upper bound for regular steps and C the upper bound for the outer check. In a time-divergent run with valid timing windows and B strictly below the outer check’s lower bound, some process enters within 10B + 2C whenever a process is trying and the critical region is empty. A process already exiting returns within 3B under well-formed timing windows. For the standalone inner protocol, the trying bound assumes at most one process outside remainder throughout the run. At equality between B and the check’s lower bound, a time-divergent two-process execution can reach the trap and never enter, while exclusion still holds. [Lynch’s lecture on timing failures](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec25/)

<a id="section-24-4"></a>

## §24.4.1 · A time lower bound with one register

Suppose each controlled step takes between a and b units of time. For 0 < a ≤ b, consider two processes sharing one atomic read/write register, with a step available in every controlled state and user request and release enabled in their respective regions. Such a protocol cannot guarantee collective entry by the inclusive deadline (b/a)·b while preserving mutual exclusion. Pause the slow process just before its first write. The other process can complete its fast solo run in the gap before the write, and the write hides the fast process’s changes. If the fast entry and the write occur at the same time, order the entry first.

<a id="section-24-5"></a>

## §24.4.2 · A register lower bound under eventual timing

Suppose mutual exclusion and well-formedness hold at every reachable state and a process has an enabled controlled step exactly in trying or exit. For 0 < a ≤ b, require collective entry progress when someone is trying and no one is critical, and collective exit progress when someone is exiting. These progress guarantees apply on time-divergent suffixes obeying the step bounds, with users eventually releasing the critical region. For at least two processes and a finite register set, the algorithm needs at least as many atomic read/write registers as there are processes. Stabilizing the schedule after a finite prefix supplies the progress witnesses. The covering argument then splices finite executions, where timing may still be arbitrary. Each poised write hides changes to its own register.

<a id="section-24-6"></a>

## §24.5 · Bibliographic notes

Lynch and Shavit credit Michael Fischer by personal communication and analyze his one-register algorithm with a delay counted in process steps. They also give a two-register construction for timing-independent exclusion and analyze time and space lower bounds. Their Theorem 7.1 treats eventual step bounds. The §24.2 proofs connect the counted and separate-check schedules. In §24.3 the three-register construction adds an outer register to the two-register inner protocol. [Timing-Based Mutual Exclusion (1992)](https://groups.csail.mit.edu/tds/papers/Lynch/RTSS92.pdf) [Counted-to-timed execution projection](../DistributedAlgorithms/SharedMemory/FischerTimedCheck.lean#L963) [Inner protocol mutual exclusion](../DistributedAlgorithms/SharedMemory/FischerS.lean#L917)

Burns and Lynch obtain an asynchronous register lower bound by covering registers with poised writes. Theorem 24.7 obtains the finite progress witnesses by appending bounded schedules and then uses the covering argument inside the asynchronous prefix. [Bounds on Shared Memory for Mutual Exclusion (1993)](https://groups.csail.mit.edu/tds/papers/Lynch/ic93.pdf) [Eventual register lower bound](../DistributedAlgorithms/MutualExclusion/EventualRegisterCount.lean#L1375)

Lynch’s MIT lecture places Fischer and timing-failure resilience in the partially synchronous shared-memory model. [MIT 6.852J lecture 25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec25/) [Lynch’s chapter outline](https://www.educate.elsevier.com/book/details/9781558603486)

The standalone exercises in §24.6 are deferred.

<a id="fischer-timed-exclusion"></a>

## §24.2 · Fischer’s single-register algorithm · Why must the test wait strictly longer than a pending write?

The check must occur after every old write deadline, even when two atomic actions take place at the same real time.

#### mutual_exclusion

A successful test is later than every outstanding write deadline. The register then stays owned through entry, the critical region, and until clear.

[Lean source](../DistributedAlgorithms/SharedMemory/Fischer.lean#L808)

```lean
/-- Mutual exclusion for finite runs of arbitrary length and arbitrary `n`. -/
theorem mutual_exclusion {P : Params} {n : ℕ} {s : State n} {i j : Fin n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s)
    (hi : s.core.pc i = .crit) (hj : s.core.pc j = .crit) : i = j :=
  protected_unique hSafe hr (by simp [hi]) (by simp [hj])
```

#### trying_progress

In a time-divergent run with a contender and no current critical occupant, some process enters within the proved bound. An old release is serviced by its own local deadline.

[Lean source](../DistributedAlgorithms/SharedMemory/Fischer.lean#L1623)

```lean
/-- General progress bound from ANY trying state (`poll`, `poised`, `delay d`,
or `ready`): under `b < k * a`, if some process `i₀` is trying and no process is
in `crit`, then some process reaches `crit` within `(2 * k + 4) * b`. -/
theorem trying_progress {P : Params} {n : ℕ} (E : Exec P n)
    (hSafe : P.b < (P.k : ℝ) * P.a) {m : ℕ} {i₀ : Fin n}
    (htry : ((E.state m).core.pc i₀).isTrying)
    (hnc0 : ∀ j, (E.state m).core.pc j ≠ .crit) :
    ∃ u, m ≤ u ∧ ∃ j, (E.state u).core.pc j = .crit ∧
      (E.state u).now ≤ (E.state m).now + ((2 * P.k + 4 : ℕ) : ℝ) * P.b := by
  let T : ℝ := (E.state m).now + ((2 * P.k + 4 : ℕ) : ℝ) * P.b
  by_contra hcontra
  push Not at hcontra
  have hnc : NoCritBefore E m T := fun u hmu huT j hj => by
    have := hcontra u hmu j hj
    linarith
  cases hpc : (E.state m).core.pc i₀ with
  | rem => simp [hpc] at htry
  | crit => simp [hpc] at htry
  | releasing => simp [hpc] at htry
  | returning => simp [hpc] at htry
  | poll =>
    obtain ⟨u, hmu, j, hcrit, hnow⟩ := poll_progress E hSafe hpc hnc0
    have hk_le : ((P.k + 5 : ℕ) : ℝ) ≤ ((2 * P.k + 4 : ℕ) : ℝ) := by
      exact_mod_cast (show P.k + 5 ≤ 2 * P.k + 4 by have := P.hk; omega)
    have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt P.b_pos)
    exact hnc u hmu (by linarith) j hcrit
  | ready =>
    obtain ⟨u, hmu, hcrit, hnow⟩ := ready_reaches_crit E hpc
    have hlm : (E.state m).last i₀ ≤ (E.state m).now := (E.timingInv m).last_le_now i₀
    have hk_le : (1 : ℝ) ≤ ((2 * P.k + 4 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * P.k + 4 by omega)
    have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt P.b_pos)
    exact hnc u hmu (by linarith) i₀ hcrit
  | poised =>
    have hnr : ∀ j, (E.state m).core.pc j ≠ .releasing := by
      intro j hj
      exact (E.safetyInv hSafe m).owner_no_poised j (by simp [hj]) i₀ hpc
    have hnr_all := no_releasing_persists E hnc hnr
    obtain ⟨r, hmr, hevr, hstay, hdl⟩ :=
      controlled_must_step E (m := m) (i := i₀) (by simp [hpc])
    obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
    have hpcr : (E.state r).core.pc i₀ = .poised := by
      simpa [hpc] using (hstay r hmr (le_refl r)).1
    have hlm : (E.state m).last i₀ ≤ (E.state m).now := (E.timingInv m).last_le_now i₀
    have hnow1 : (E.state (r + 1)).now ≤ (E.state m).now + P.b := by rw [hnext]; linarith
    have hx1 : (E.state (r + 1)).core.x ≠ none := by rw [hnext]; simp [pureStep, hpcr]
    have hk_le : ((P.k + 3 : ℕ) : ℝ) ≤ ((2 * P.k + 4 : ℕ) : ℝ) := by
      exact_mod_cast (show P.k + 3 ≤ 2 * P.k + 4 by omega)
    have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt P.b_pos)
    have hcast : ((P.k + 3 : ℕ) : ℝ) * P.b = P.b + ((P.k + 2 : ℕ) : ℝ) * P.b := by
      push_cast; ring
    have hrT : (E.state (r + 1)).now ≤ T := by
      have hpos : (0 : ℝ) ≤ ((P.k + 2 : ℕ) : ℝ) * P.b :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.b_pos)
      linarith
    obtain ⟨u, hru, j, hcrit, hnowu⟩ :=
      nonempty_no_releasing_progress E hx1
        (hnr_all (r + 1) (by omega) hrT) (hnc (r + 1) (by omega) hrT)
    exact hnc u (by omega) (by linarith) j hcrit
  | delay d =>
    have hd_le : d + 1 ≤ P.k := by
      have := E.delayBound m i₀ d hpc
      have := P.hk
      omega
    have hd_real : ((d + 1 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast hd_le
    have hdb_le : ((d + 1 : ℕ) : ℝ) * P.b ≤ (P.k : ℝ) * P.b :=
      mul_le_mul_of_nonneg_right hd_real (le_of_lt P.b_pos)
    obtain ⟨r, hmr, hevr, hpcr, hnow1, hlast1, hnowr⟩ := delay_executes_test E hpc
    have hlm : (E.state m).last i₀ ≤ (E.state m).now := (E.timingInv m).last_le_now i₀
    have hnowr_le : (E.state r).now ≤ (E.state m).now + (P.k : ℝ) * P.b := by linarith
    obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
    by_cases hxr : (E.state r).core.x = some i₀
    · have hready : (E.state (r + 1)).core.pc i₀ = .ready := by
        rw [hnext]; simp [pureStep, hpcr, hxr]
      obtain ⟨u, hru, hcrit, hnowu⟩ := ready_reaches_crit E hready
      have hk_le : ((P.k + 1 : ℕ) : ℝ) ≤ ((2 * P.k + 4 : ℕ) : ℝ) := by
        exact_mod_cast (show P.k + 1 ≤ 2 * P.k + 4 by omega)
      have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt P.b_pos)
      have hcast : ((P.k + 1 : ℕ) : ℝ) * P.b = (P.k : ℝ) * P.b + P.b := by
        push_cast; ring
      exact hnc u (by omega) (by linarith) i₀ hcrit
    · have hpoll_r : (E.state (r + 1)).core.pc i₀ = .poll := by
        rw [hnext]; simp [pureStep, hpcr, hxr]
      obtain ⟨m₁, hmm₁, hnow₁, hnr₁, hne_between⟩ := clear_all_releasing E hSafe (m := m)
      have hb_le_kb : P.b ≤ (P.k : ℝ) * P.b := by
        have := mul_le_mul_of_nonneg_right P.one_le_k_real (le_of_lt P.b_pos)
        linarith
      let m₂ : ℕ := max m₁ (r + 1)
      have hcast_2k : ((2 * P.k + 4 : ℕ) : ℝ) * P.b =
          (P.k : ℝ) * P.b + ((P.k + 4 : ℕ) : ℝ) * P.b := by
        push_cast; ring
      have hnow₂ : (E.state m₂).now ≤ (E.state m).now + (P.k : ℝ) * P.b := by
        by_cases hle : m₁ ≤ r + 1
        · have hm₂ : m₂ = r + 1 := Nat.max_eq_right hle
          rw [hm₂, hnow1]; exact hnowr_le
        · have hm₂ : m₂ = m₁ := Nat.max_eq_left (by omega)
          rw [hm₂]; linarith
      have hm₂T : (E.state m₂).now ≤ T := by
        have hpos : (0 : ℝ) ≤ ((P.k + 4 : ℕ) : ℝ) * P.b :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.b_pos)
        linarith
      have hnr₂ : ∀ j, (E.state m₂).core.pc j ≠ .releasing := by
        have hnc₁ : NoCritBefore E m₁ T := fun u hu huT j => hnc u (by omega) huT j
        exact no_releasing_persists E hnc₁ hnr₁ m₂ (Nat.le_max_left _ _) hm₂T
      have hpoll₂ : (E.state m₂).core.pc i₀ = .poll := by
        by_cases hle : m₁ ≤ r + 1
        · have hm₂ : m₂ = r + 1 := Nat.max_eq_right hle
          rw [hm₂]; exact hpoll_r
        · have hm₂ : m₂ = m₁ := Nat.max_eq_left (by omega)
          rw [hm₂]
          exact poll_stays_while_nonempty E (by omega) hpoll_r
            (fun u h1 h2 => hne_between u (by omega) h2)
      obtain ⟨u, hm₂u, j, hcrit, hnowu⟩ :=
        poll_no_releasing_progress E hpoll₂ hnr₂ (hnc m₂ (by omega) hm₂T)
      exact hnc u (by omega) (by linarith) j hcrit
```

#### releasing_return_bound

The releasing process clears the register and returns to remainder within two maximum-duration protocol steps.

[Lean source](../DistributedAlgorithms/SharedMemory/Fischer.lean#L1072)

```lean
/-- A releasing process completes its entire exit region and returns to
remainder within `last i + 2 * b` (hence within `2 * b` from the current time). -/
theorem releasing_return_bound {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {i : Fin n} (hrel : (E.state m).core.pc i = .releasing) :
    ∃ u, m ≤ u ∧
      (E.state u).core.pc i = .rem ∧
      (E.state u).now ≤ (E.state m).last i + 2 * P.b ∧
      (E.state u).now ≤ (E.state m).now + 2 * P.b := by
  obtain ⟨r₁, hmr₁, _, _, hret₁, _, hlast₁, hnow₁, _⟩ := releasing_clear_bound E hrel
  obtain ⟨r₂, hr₁r₂, hevr₂, hstay₂, hdl₂⟩ :=
    controlled_must_step E (m := r₁ + 1) (i := i) (by simp [hret₁])
  obtain ⟨_, hnext₂⟩ := step_proc_inv (hevr₂ ▸ E.step_valid r₂)
  have hpcr₂ : (E.state r₂).core.pc i = .returning := by
    simpa [hret₁] using (hstay₂ r₂ hr₁r₂ (le_refl r₂)).1
  have hlm : (E.state m).last i ≤ (E.state m).now := (E.timingInv m).last_le_now i
  refine ⟨r₂ + 1, by omega, ?_, ?_, ?_⟩
  · rw [hnext₂]; simp [pureStep, hpcr₂]
  · rw [hnext₂]; linarith
  · rw [hnext₂]; linarith
```

#### two_process_boundary_counterexample

The model permits an own-ID test and a different process’s pending write at the same real time when the delay equals the deadline. The reachable trace has both processes in the critical region.

[Lean source](../DistributedAlgorithms/SharedMemory/Fischer.lean#L2139)

```lean
/-- Two-process negative control at the exact non-strict boundary `k * a = b`. -/
theorem two_process_boundary_counterexample {P : Params}
    (hEq : (P.k : ℝ) * P.a = P.b) :
    ∃ s : State 2, Reachable P s ∧
      s.core.pc 0 = .crit ∧ s.core.pc 1 = .crit := by
  obtain ⟨s, hr, i, j, hij, hi, hj⟩ :=
    boundary_mutual_exclusion_violation (P := P) (n := 2) (le_refl 2) (le_of_eq hEq)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨s, hr, hi, hj⟩
  · exact ⟨s, hr, hj, hi⟩
  · exact absurd rfl hij
```

<a id="fischer-separate-check"></a>

## §24.2 · Fischer’s single-register algorithm · How does the counted delay relate to a separate timed check?

Both directions preserve the times and order of observable events. The reverse direction schedules the hidden counted steps using the time of each actual check.

#### exec_project

Replace counted no-ops by zero-duration time steps. Global timestamps, critical occupancy, and the ordered timed action prefixes are preserved.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerTimedCheck.lean#L963)

```lean
/-- Existential summary of time-divergent counted-to-timed execution projection with
exact pointwise and filtered-prefix observation equality. -/
theorem exec_project {P : Params} {n : ℕ} (E : Fischer.Exec P n) :
    ∃ E' : Exec P n,
      (∀ m, (E'.state m).now = (E.state m).now) ∧
      (∀ m i, (E'.state m).core.pc i = .crit ↔ (E.state m).core.pc i = .crit) ∧
      (∀ m, stepAction (E'.state m) (E'.event m) = stepAction (E.state m) (E.event m)) ∧
      (∀ m, stepVisible (E'.state m) (E'.event m) = stepVisible (E.state m) (E.event m)) ∧
      (∀ N, actionPrefix E'.state E'.event N = actionPrefix E.state E.event N) ∧
      (∀ N, visiblePrefix E'.state E'.event N = visiblePrefix E.state E.event N) :=
  ⟨projectExec E,
    projectExec_now E,
    projectExec_crit E,
    projectExec_stepAction E,
    projectExec_stepVisible E,
    projectExec_actionPrefix E,
    projectExec_visiblePrefix E⟩
```

#### exec_lift

Use the actual future check time to divide each write-to-check interval into k equal gaps. Interleave the hidden steps in timestamp order and preserve normalized states and exact timed action prefixes at corresponding boundaries.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerCountedLift.lean#L1451)

```lean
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
```

#### mutual_exclusion

Each check uses the elapsed window [ka, kb] after its write. When b < ka, a successful check follows every pending write deadline.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerTimedCheck.lean#L485)

```lean
/-- Reachable mutual exclusion for the independent timer-check model under `b < k * a`. -/
theorem mutual_exclusion {P : Params} {n : ℕ} {s : State n} {i j : Fin n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s)
    (hi : s.core.pc i = .crit) (hj : s.core.pc j = .crit) : i = j :=
  protected_unique hSafe hr (by simp [hi]) (by simp [hj])
```

#### two_process_boundary_counterexample

At ka = b the counted execution projects to a legal timed-check run with two processes in the critical region.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerTimedCheck.lean#L985)

```lean
/-- Transfer of the tight non-strict boundary counterexample (`k * a = b`) from the
counted model to the independent timer-check model through `reachable_project`. -/
theorem two_process_boundary_counterexample {P : Params}
    (hEq : (P.k : ℝ) * P.a = P.b) :
    ∃ s : State 2, Reachable P s ∧
      s.core.pc 0 = .crit ∧ s.core.pc 1 = .crit := by
  obtain ⟨s, hr, h0, h1⟩ := Fischer.two_process_boundary_counterexample hEq
  obtain ⟨sT, hrt, _, _, hcrit⟩ := reachable_project hr
  exact ⟨sT, hrt, (hcrit 0).mpr h0, (hcrit 1).mpr h1⟩
```

<a id="fischers-timing-failures"></a>

## §24.3 · Resilience to timing failures · What does FischerS preserve when timing bounds fail?

The inner gate protects the critical region under arbitrary interleaving.

#### inner_mutual_exclusion

The two-register inner protocol has at most one critical occupant in every reachable state.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerS.lean#L917)

```lean
/-- Timing-independent mutual exclusion for standalone inner protocol `S`. -/
theorem inner_mutual_exclusion {n : Nat} {s : InnerState n} (hr : InnerReachable s)
    {i j : Fin n} (hi : s.pc i = .crit) (hj : s.pc j = .crit) :
    i = j :=
  inner_atMostOneProtected hr (by rw [hi]; trivial) (by rw [hj]; trivial)
```

#### fischerS_mutual_exclusion

The three-register protocol preserves mutual exclusion without any timing or fairness hypothesis.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerS.lean#L2016)

```lean
/-- Timing-independent mutual exclusion for the three-register `FischerS` protocol
for arbitrary `n` (including `0`) and arbitrary initial `x`. -/
theorem fischerS_mutual_exclusion {n : Nat} {s : State n} (hr : Reachable s)
    {i j : Fin n} (hi : s.pc i = .crit) (hj : s.pc j = .crit) :
    i = j :=
  fischerS_atMostOneProtected hr (by rw [hi]; trivial) (by rw [hj]; trivial)
```

#### exec_wellFormed_from_init

The observable actions follow the request, entry, exit and return cycle for each process.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerS.lean#L2050)

```lean
/-- On any finite prefix of `FischerS` starting from an initial state, every process's
observable sequence is a cyclic `req → enter → exit → ret` prefix from `R`
and matches its final region. -/
theorem exec_wellFormed_from_init {n : Nat} {s₀ s : State n} {tr : List (Fin n × Action)}
    (hinit : Init s₀) (hexec : Exec s₀ tr s) (i : Fin n) :
    ValidObsSeq .R (obsTraceOf i tr) (s.pc i).region ∧
      obsTraceOf i tr = expectedSeq .R (obsTraceOf i tr).length ∧
      (s.pc i).region = advanceRegion .R (obsTraceOf i tr).length := by
  have hvalid : ValidObsSeq .R (obsTraceOf i tr) (s.pc i).region := by
    have h := exec_validObsSeq hexec i
    rw [hinit.2.2 i] at h
    exact h
  have ⟨hseq, hreg⟩ := hvalid.eq_expectedSeq
  exact ⟨hvalid, hseq, hreg⟩
```

#### twoProcess_deadlock_trap_witness

Two processes can remain trying with y set in all continuations from a reachable state.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerS.lean#L2407)

```lean
/-- Named two-process negative witness for `FischerS` (`n = 2`, arbitrary initial `x0`). -/
theorem twoProcess_deadlock_trap_witness (x0 : Option (Fin 2)) :
    Reachable (trapState proc0 proc1) ∧
      InTrap (trapState proc0 proc1) ∧
      (∀ (tr : List (Fin 2 × Action)) (s' : State 2),
        Exec (trapState proc0 proc1) tr s' →
          InTrap s' ∧
            s'.y = true ∧
            (s'.pc proc0).isTrying ∧
            (s'.pc proc1).isTrying ∧
            (∀ i : Fin 2, s'.pc i ≠ .crit) ∧
            (∀ i : Fin 2, s'.pc i ≠ .clearY) ∧
            obsTraceOf proc0 tr = [] ∧
            obsTraceOf proc1 tr = []) :=
  deadlock_trap_witness proc0_ne_proc1 x0
```

<a id="fischers-timed-progress"></a>

## §24.3 · Resilience to timing failures · When does FischerS make progress?

The strict separation between the write deadline and the check delay rules out competing writes once a process passes the outer check.

#### trying_progress_bounded

From a trying state with no critical occupant, some process eventually enters in a legal time-divergent execution.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerSProgress.lean#L2195)

```lean
/-- Quantitative collective trying progress for `FischerS`:
from any state `k` with a trying process `i` and no process in `crit`, some process `j`
subsequently enters `crit` within `10 * regularUpper + 2 * checkUpper`. -/
theorem trying_progress_bounded {p : TimingParams} {n : Nat}
    (hp : p.ProgressValid) (exec : TimedExec p n)
    {k : Nat} {i : Fin n}
    (htry : ((exec.state k).core.pc i).isTrying)
    (hnocrit : ∀ j : Fin n, (exec.state k).core.pc j ≠ .crit) :
    ∃ m, k < m ∧
      (exec.state m).now ≤ (exec.state k).now + 10 * p.regularUpper + 2 * p.checkUpper ∧
      ∃ j : Fin n, (exec.state m).core.pc j = .crit := by
  have hrU_pos : 0 < p.regularUpper := (TimingParams.regularUpper_pos hp.1)
  have hcU_pos : 0 < p.checkUpper := (TimingParams.checkUpper_pos hp.1)
  have from_busy_noHolds : ∀ k₀, k ≤ k₀ →
      (exec.state k₀).core.turn ≠ none →
      (∀ j : Fin n, ¬ holdsTurn ((exec.state k₀).core.pc j)) →
      ∃ m ≥ k₀,
        (exec.state m).now ≤ (exec.state k₀).now + 6 * p.regularUpper + p.checkUpper ∧
        ∃ w : Fin n, (exec.state m).core.pc w = .crit := by
    intro k₀ _ hbusy hnoH
    obtain ⟨m₁, hkm₁, hnow₁, w, hwx⟩ := busy_turn_to_writeX_bounded hp exec hbusy hnoH
    obtain ⟨m₂, hm₁₂, hcrit₂, hnow₂⟩ :=
      inner_trying_progress hp exec (k := m₁) (i := w) (by rw [hwx]; trivial)
    have hrank5 : (innerTryRank ((exec.state m₁).core.pc w) : ℝ) * p.regularUpper =
        5 * p.regularUpper := by
      rw [hwx]; simp [innerTryRank, innerTryRankOf]
    exact ⟨m₂, by omega, by linarith, w, hcrit₂⟩
  have from_empty_trying : ∀ k₁, k ≤ k₁ →
      (exec.state k₁).core.turn = none →
      ((exec.state k₁).core.pc i).isTrying →
      ∃ m ≥ k₁,
        (exec.state m).now ≤ (exec.state k₁).now + 8 * p.regularUpper + 2 * p.checkUpper ∧
        ∃ w : Fin n, (exec.state m).core.pc w = .crit := by
    intro k₁ hk₁ hempty htry₁
    obtain ⟨k₂, hk₁₂, hbusy₂, hnoH₂, hnow₂⟩ :=
      empty_turn_to_busy_noHolds hp exec hempty htry₁
    obtain ⟨m, hk₂m, hnowm, w, hcrit⟩ :=
      from_busy_noHolds k₂ (by omega) hbusy₂ hnoH₂
    exact ⟨m, by omega, by linarith, w, hcrit⟩
  have mk_strict : ∀ {m : Nat} {j : Fin n},
      k ≤ m → (exec.state m).core.pc j = .crit → k < m := by
    intro m j hkm hc
    have hne : m ≠ k := by
      intro heq; subst heq; exact hnocrit j hc
    omega
  by_cases hexH : ∃ h : Fin n, holdsTurn ((exec.state k).core.pc h)
  · obtain ⟨h, hh⟩ := hexH
    cases hpc : (exec.state k).core.pc h with
    | writeX | readY | setY | checkX | ready =>
        have hin : isInnerTrying ((exec.state k).core.pc h) := by rw [hpc]; trivial
        obtain ⟨m, hkm, hcrit, hnowm⟩ := inner_trying_progress hp exec hin
        have hle5 : (innerTryRank ((exec.state k).core.pc h) : ℝ) ≤ 5 := by
          exact_mod_cast innerTryRankOf_le_five ((exec.state k).core.pc h).project
        have hmul : (innerTryRank ((exec.state k).core.pc h) : ℝ) * p.regularUpper ≤
            5 * p.regularUpper :=
          mul_le_mul_of_nonneg_right hle5 (le_of_lt hrU_pos)
        exact ⟨m, mk_strict hkm hcrit, by linarith, h, hcrit⟩
    | crit =>
        exact False.elim (hnocrit h hpc)
    | clearY | clearTurn =>
        have hcl : (exec.state k).core.pc h = .clearY ∨ (exec.state k).core.pc h = .clearTurn := by
          rw [hpc]; simp
        obtain ⟨k₁, hkk₁, hempty₁, hnow₁⟩ := clearExit_to_empty_turn hp.1 exec hcl
        by_cases hmid : ∃ r, k ≤ r ∧ r ≤ k₁ ∧ (exec.state r).core.pc i = .crit
        · obtain ⟨r, hkr, hrk₁, hcrit_r⟩ := hmid
          have hnow_r : (exec.state r).now ≤ (exec.state k₁).now :=
            timedExec_now_mono_le exec hrk₁
          exact ⟨r, mk_strict hkr hcrit_r, by linarith, i, hcrit_r⟩
        · have htry_k₁ : ((exec.state k₁).core.pc i).isTrying := by
            suffices hs : ∀ d, d ≤ k₁ - k → ((exec.state (k + d)).core.pc i).isTrying by
              have h' := hs (k₁ - k) le_rfl
              rwa [Nat.add_sub_of_le hkk₁] at h'
            intro d
            induction d with
            | zero => intro _; simpa using htry
            | succ d ih =>
                intro hdk
                have hprev := ih (by omega)
                change ((exec.state (k + d + 1)).core.pc i).isTrying
                rcases timedStep_cases (exec.step (k + d)) with
                  ⟨_, _, _, _, hs'⟩ | ⟨_, _, _, hcore, _, _, _⟩
                · rw [hs']; exact hprev
                · rcases trying_stays_trying_or_crit hprev hcore with ht' | hc'
                  · exact ht'
                  · exact False.elim (hmid ⟨k + d + 1, by omega, by omega, hc'⟩)
          obtain ⟨m, hk₁m, hnowm, w, hcrit⟩ := from_empty_trying k₁ hkk₁ hempty₁ htry_k₁
          exact ⟨m, mk_strict (by omega) hcrit, by linarith, w, hcrit⟩
    | rem | pollTurn | writeTurn | checkTurn | returning =>
        rw [hpc] at hh; exact False.elim hh
  · have hnoH : ∀ j : Fin n, ¬ holdsTurn ((exec.state k).core.pc j) :=
      fun j hj => hexH ⟨j, hj⟩
    cases ht : (exec.state k).core.turn with
    | none =>
        obtain ⟨m, hkm, hnowm, w, hcrit⟩ := from_empty_trying k le_rfl ht htry
        exact ⟨m, mk_strict hkm hcrit, by linarith, w, hcrit⟩
    | some _ =>
        obtain ⟨m, hkm, hnowm, w, hcrit⟩ :=
          from_busy_noHolds k le_rfl (by rw [ht]; simp) hnoH
        exact ⟨m, mk_strict hkm hcrit, by linarith, w, hcrit⟩
```

#### exit_progress

Once a process leaves the critical region, it completes its exit and returns to the remainder region.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerSProgress.lean#L1717)

```lean
/-- Per-process exit progress in `FischerS` (requiring only `p.WellFormed` and no
critical-section bound). -/
theorem exit_progress {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : TimedExec p n)
    {k : Nat} {i : Fin n} (hexit : ((exec.state k).core.pc i).isExit) :
    ∃ m > k, (exec.state m).core.pc i = .rem := by
  obtain ⟨m, hkm, hrem, _⟩ := exit_progress_bounded hp exec hexit
  have hne : m ≠ k := by
    intro heq
    subst heq
    rw [hrem] at hexit
    exact hexit
  exact ⟨m, by omega, hrem⟩
```

#### inner_one_concurrent_progress

The inner protocol progresses when at most one process at a time is outside the remainder region.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerSProgress.lean#L636)

```lean
/-- One-concurrent trying progress with the region predicate from §24.3.
At most one process at a time is outside the remainder region, including any process
that is about to return. -/
theorem inner_one_concurrent_progress {p : TimingParams} {n : Nat}
    (hp : p.WellFormed) (exec : InnerTimedExec p n)
    (hsolo : ∀ k i j, (exec.state k).core.pc i ≠ .rem →
      (exec.state k).core.pc j ≠ .rem → i = j)
    {k : Nat} {i : Fin n} (htry : ((exec.state k).core.pc i).isTrying) :
    ∃ m > k, (exec.state m).core.pc i = .crit ∧
      (exec.state m).now ≤
        (exec.state k).now + (innerTryRankOf ((exec.state k).core.pc i) : ℝ) * p.regularUpper := by
  have hactive : InnerOneConcurrent exec := by
    intro r j l hj hl
    exact hsolo r j l (fun h => by rw [h] at hj; exact hj)
      (fun h => by rw [h] at hl; exact hl)
  obtain ⟨m, hkm, hcrit, htime⟩ := inner_solo_trying_progress hp exec hactive htry
  have hne : m ≠ k := by
    intro h
    subst m
    rw [hcrit] at htry
    exact htry
  exact ⟨m, by omega, hcrit, htime⟩
```

#### twoProcess_sharp_boundary_counterexample

When the two timing bounds meet, an execution can enter a trap that prevents further critical entry.

[Lean source](../DistributedAlgorithms/SharedMemory/FischerSProgress.lean#L2960)

```lean
/-- Named two-process sharpness corollary at the exact boundary `checkLower = regularUpper`:
for any well-formed `TimingParams` with `p.checkLower = p.regularUpper` and any initial
`x0 : Option (Fin 2)`, safety (`timed_mutual_exclusion`) still holds on every timed
execution, while collective `trying_progress` fails on an explicit infinite time-divergent
execution reaching `trapState proc0 proc1`. -/
theorem twoProcess_sharp_boundary_counterexample {p : TimingParams}
    (hp : p.WellFormed) (hEq : p.checkLower = p.regularUpper) (x0 : Option (Fin 2)) :
    (∀ (exec : TimedExec p 2) (k : Nat) (i j : Fin 2),
      (exec.state k).core.pc i = .crit → (exec.state k).core.pc j = .crit → i = j) ∧
    (∃ (exec : TimedExec p 2) (k : Nat),
      exec.state 0 = TimedState.initWith 2 x0 ∧
      ((exec.state k).core.pc proc0).isTrying ∧
      (∀ j : Fin 2, (exec.state k).core.pc j ≠ .crit) ∧
      ¬ (∃ m, k < m ∧ ∃ j : Fin 2, (exec.state m).core.pc j = .crit)) := by
  refine ⟨fun exec k _ _ hi hj => timed_mutual_exclusion exec k hi hj, ?_⟩
  obtain ⟨exec, k, h0, _, htry0, _, hnocrit, hforever⟩ :=
    timed_trap_infinite_exec hp (le_of_eq hEq) proc0_ne_proc1 x0
  refine ⟨exec, k, h0, htry0, hnocrit, ?_⟩
  intro ⟨m, hkm, j, hcrit⟩
  exact (hforever m (by omega)).2.2.2.2.1 j hcrit
```

<a id="timed-one-register-lower-bound"></a>

## §24.4.1 · A time lower bound with one register · How can a fast contender enter without the slow contender noticing?

The slow contender’s pending write erases the fast contender’s changes, even when entry and write share a timestamp.

#### slow_solo_witness

An admissible solo execution uses the upper step bound as its gap. Applying collective progress gives the number of controlled actions up to the first grant.

[Lean source](../DistributedAlgorithms/SharedMemory/TimedOneRegisterLowerBound.lean#L749)

```lean
/-- Extracts an untimed controlled solo-to-grant trace of process `i` from `slowSoloExec`,
with step count `m` satisfying `m * upper ≤ bound`. -/
theorem slow_solo_witness {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    {lower upper bound : ℝ} (hlow : 0 < lower) (hlu : lower ≤ upper)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P)
    (hProg : BoundedProgress P lower upper bound) (i : Fin 2) :
    ∃ (s_req s_end : Local) (v_end : Reg) (tr : List (Action Local Reg)),
      P.requestStep i (P.initLocal i) s_req ∧
      SoloTrace P i .trying s_req P.initReg tr .critical s_end v_end ∧
      (∀ a ∈ tr, a.isControlled = true) ∧
      0 < tr.length ∧
      (tr.length : ℝ) * upper ≤ bound := by
  have hup : 0 < upper := lt_of_lt_of_le hlow hlu
  let E := slowSoloExec P hlow hlu hCtrl hUser i
  have h0 := soloCfg_step P hCtrl hUser i 0
  have h0' : LocalStep P i .remainder (P.initLocal i) P.initReg
      (soloAct P hCtrl hUser i 0)
      (soloCfg P hCtrl hUser i 1).1
      (soloCfg P hCtrl hUser i 1).2.1
      (soloCfg P hCtrl hUser i 1).2.2 := h0
  obtain ⟨ha0, hr1, hv1, hreq⟩ := h0'.from_remainder
  have htrying1 : (E.state 1).region i = .trying := by
    simpa [E, slowSoloExec, soloTimedState] using hr1
  have hempty1 : ∀ p, (E.state 1).region p ≠ .critical := by
    intro p
    by_cases hp : p = i
    · subst p
      simp [htrying1]
    · simp [E, slowSoloExec, soloTimedState, setProc_ne _ hp]
  obtain ⟨j, hj_pos, hj_grant, hj_bound⟩ := hProg E 1 i htrying1 hempty1
  obtain ⟨m, ⟨hm_pos, hm_grant⟩, hm_min⟩ :=
    exists_min_nat (Q := fun n => 0 < n ∧ (soloAct P hCtrl hUser i n).isGrant = true)
      ⟨j, hj_pos, hj_grant⟩
  have hm_le_j : m ≤ j := by
    by_contra hlt
    exact hm_min j (by omega) ⟨hj_pos, hj_grant⟩
  have hm_bound : (m : ℝ) * upper ≤ bound := by
    have hm_le_real : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hm_le_j
    have htm : (m : ℝ) * upper ≤ (j : ℝ) * upper :=
      mul_le_mul_of_nonneg_right hm_le_real (le_of_lt hup)
    have hjb : (j : ℝ) * upper ≤ bound := by
      simpa [E, slowSoloExec, soloTimedState] using hj_bound
    linarith
  have htrying : ∀ k : ℕ, 1 ≤ k → k ≤ m → (soloCfg P hCtrl hUser i k).1 = .trying := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact hr1
      · have hkt : (soloCfg P hCtrl hUser i k).1 = .trying := ih (by omega) (by omega)
        have hng : (soloAct P hCtrl hUser i k).isGrant = false := by
          cases hg : (soloAct P hCtrl hUser i k).isGrant
          · rfl
          · exact absurd ⟨by omega, hg⟩ (hm_min k (by omega))
        have hstepk := soloCfg_step P hCtrl hUser i k
        rw [hkt] at hstepk
        exact hstepk.stay_trying hng
  have hstepm := soloCfg_step P hCtrl hUser i m
  have hcrit : (soloCfg P hCtrl hUser i (m + 1)).1 = .critical :=
    (hstepm.grant_region hm_grant).2
  let tr := sliceActions (soloAct P hCtrl hUser i) 1 m
  have htrace := soloCfg_slice_trace P hCtrl hUser i 1 m
  have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
  rw [hr1, hv1, h1m, hcrit] at htrace
  have hlen : tr.length = m := sliceActions_length (soloAct P hCtrl hUser i) 1 m
  have hctrl_tr : ∀ a ∈ tr, a.isControlled = true := by
    intro a ha
    obtain ⟨k, hk1, hk2, rfl⟩ := sliceActions_mem (soloAct P hCtrl hUser i) 1 m ha
    have hstepk := soloCfg_step P hCtrl hUser i k
    rw [hstepk.isControlled_iff, htrying k hk1 (by omega)]
    rfl
  refine ⟨(soloCfg P hCtrl hUser i 1).2.1,
    (soloCfg P hCtrl hUser i (m + 1)).2.1,
    (soloCfg P hCtrl hUser i (m + 1)).2.2,
    tr, hreq, htrace, hctrl_tr, ?_, ?_⟩
  · omega
  · rw [hlen]
    exact hm_bound
```

#### first_write_measured_splice

The fast process enters before the slow process overwrites the register. If the grant and write share a timestamp, order the grant first. The remainder of the slow run restores its solo result while both processes are critical.

[Lean source](../DistributedAlgorithms/SharedMemory/TimedOneRegisterLowerBound.lean#L940)

```lean
/-- First-write measured splice: pauses process `0` immediately before its first write at
`t_pause`, runs process `1` from request at `t_pause` through grant at step gap `lower`
(finishing by `t_pause + upper`, respecting process `0`'s deadline at every step and ordering
a fast grant at exact equality before the slow write), executes process `0`'s pending write at
`t_pause + upper` to overwrite the register and restore process `0`'s solo state, and runs
process `0`'s slow suffix to `critical` while process `1` stays in `critical`. -/
theorem first_write_measured_splice {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper : ℝ} (hlow : 0 < lower) (hlu : lower ≤ upper)
    {s_req0 s_end0 s_req1 s_end1 : Local} {v_end0 v_end1 : Reg}
    {tr0 tr1 : List (Action Local Reg)}
    (hreq0 : P.requestStep 0 (P.initLocal 0) s_req0)
    (htr0 : SoloTrace P 0 .trying s_req0 P.initReg tr0 .critical s_end0 v_end0)
    (hctrl0 : ∀ a ∈ tr0, a.isControlled = true)
    (hw0 : ∃ a ∈ tr0, a.isWrite = true)
    (hreq1 : P.requestStep 1 (P.initLocal 1) s_req1)
    (htr1 : SoloTrace P 1 .trying s_req1 P.initReg tr1 .critical s_end1 v_end1)
    (hctrl1 : ∀ a ∈ tr1, a.isControlled = true)
    (hm1 : (tr1.length : ℝ) * lower ≤ upper) :
    ∃ (es : List (TimedEvent Local Reg)) (σ : TimedState Local Reg),
      TimedRun P lower upper (initTimedState P) es σ ∧
      σ.region 0 = .critical ∧ σ.region 1 = .critical ∧ σ.reg = v_end0 := by
  have hup : 0 < upper := lt_of_lt_of_le hlow hlu
  obtain ⟨pre, r_mid, s_mid, s_after, v_after, suf, htr0_eq, _, hpre, hwrite, hsuf⟩ :=
    htr0.split_first_write hw0
  have hpre_ctrl : ∀ a ∈ pre, a.isControlled = true :=
    fun a ha => hctrl0 a (by rw [htr0_eq]; simp [ha])
  have hsuf_ctrl : ∀ a ∈ suf, a.isControlled = true :=
    fun a ha => hctrl0 a (by rw [htr0_eq]; simp [ha])
  -- Phase 1: process 0 requests at time 0 and runs its write-free prefix `pre` at gap `upper`.
  let σ₁ : TimedState Local Reg := {
    region := setProc (fun _ => .remainder) 0 .trying
    loc := setProc P.initLocal 0 s_req0
    reg := P.initReg
    time := 0
    lastTime := setProc (fun _ => 0) 0 0
  }
  have hstep0 : TimedStep P lower upper (initTimedState P) 0 (.request s_req0) 0 σ₁ := by
    refine ⟨le_rfl, ?_, ?_, .trying, s_req0, P.initReg, .request hreq0, rfl⟩
    · intro k hk
      simp [initTimedState, Region.isControlled] at hk
    · intro ha
      simp [Action.isControlled] at ha
  obtain ⟨σ₂, hrun₂, hσ2_r0, hσ2_l0, hσ2_r1, hσ2_l1, hσ2_reg, hσ2_t, hσ2_lt0, _⟩ :=
    replay_solo_trace hup hlu le_rfl hpre hpre_ctrl σ₁ 0
      (by simp [σ₁]) (by simp [σ₁]) rfl rfl (by simp [σ₁])
      (fun hk => by simp [σ₁, Region.isControlled] at hk)
  have hσ2_r1' : σ₂.region 1 = .remainder := by simpa [σ₁] using hσ2_r1
  have hσ2_l1' : σ₂.loc 1 = P.initLocal 1 := by simpa [σ₁] using hσ2_l1
  let t_pause : ℝ := 0 + (pre.length : ℝ) * upper
  -- Phase 2: process 1 requests at `t_pause` and runs `tr1` to `critical` at fast gap `lower`.
  let σ₃ : TimedState Local Reg := {
    region := setProc σ₂.region 1 .trying
    loc := setProc σ₂.loc 1 s_req1
    reg := σ₂.reg
    time := t_pause
    lastTime := setProc σ₂.lastTime 1 t_pause
  }
  have hstep1 : TimedStep P lower upper σ₂ 1 (.request s_req1) t_pause σ₃ := by
    refine ⟨by linarith, ?_, ?_, .trying, s_req1, σ₂.reg, ?_, rfl⟩
    · intro k hk
      rcases fin2_eq_zero_or_one k with rfl | rfl
      · linarith
      · rw [hσ2_r1'] at hk
        simp [Region.isControlled] at hk
    · intro ha
      simp [Action.isControlled] at ha
    · rw [hσ2_r1', hσ2_l1']
      exact .request hreq1
  obtain ⟨σ₄, hrun₄, hσ4_r1, _, hσ4_r0, hσ4_l0, hσ4_reg, hσ4_t, _, hσ4_lt0⟩ :=
    replay_solo_trace hlow le_rfl hlu htr1 hctrl1 σ₃ t_pause
      (by simp [σ₃]) (by simp [σ₃]) (by simp [σ₃, hσ2_reg]) rfl (by simp [σ₃])
      (fun _ => by
        have hlt0 : σ₃.lastTime 0 = t_pause := by simp [σ₃, hσ2_lt0, t_pause]
        change t_pause + (tr1.length : ℝ) * lower ≤ σ₃.lastTime 0 + upper
        linarith)
  have hσ4_r0' : σ₄.region 0 = r_mid := by
    have : σ₃.region 0 = r_mid := by simp [σ₃, hσ2_r0]
    simpa [this] using hσ4_r0
  have hσ4_l0' : σ₄.loc 0 = s_mid := by
    have : σ₃.loc 0 = s_mid := by simp [σ₃, hσ2_l0]
    simpa [this] using hσ4_l0
  have hσ4_lt0' : σ₄.lastTime 0 = t_pause := by
    have : σ₃.lastTime 0 = t_pause := by simp [σ₃, hσ2_lt0, t_pause]
    simpa [this] using hσ4_lt0
  -- Phase 3: process 0 performs its pending write at `t_pause + upper`, overwriting `v_end1`
  -- with `v_after`, and completes its slow suffix `suf` while process 1 remains in `critical`.
  let t_resume : ℝ := t_pause + upper
  let σ₅ : TimedState Local Reg := {
    region := setProc σ₄.region 0 r_mid
    loc := setProc σ₄.loc 0 s_after
    reg := v_after
    time := t_resume
    lastTime := setProc σ₄.lastTime 0 t_resume
  }
  have hstep_write : TimedStep P lower upper σ₄ 0 (.write s_after v_after) t_resume σ₅ := by
    refine ⟨by linarith, ?_, ?_, r_mid, s_after, v_after, ?_, rfl⟩
    · intro k hk
      rcases fin2_eq_zero_or_one k with rfl | rfl
      · linarith
      · rw [hσ4_r1] at hk
        simp [Region.isControlled] at hk
    · intro _
      linarith
    · rw [hσ4_r0', hσ4_l0', hσ4_reg]
      exact hwrite.write_overwrite v_end1
  obtain ⟨σ₆, hrun₆, hσ6_r0, _, hσ6_r1, _, hσ6_reg, _, _, _⟩ :=
    replay_solo_trace hup hlu le_rfl hsuf hsuf_ctrl σ₅ t_resume
      (by simp [σ₅]) (by simp [σ₅]) rfl rfl (by simp [σ₅])
      (fun hk => by
        have : σ₅.region 1 = .critical := by simp [σ₅, hσ4_r1]
        simp [this, Region.isControlled] at hk)
  have hσ6_r1' : σ₆.region 1 = .critical := by
    have : σ₅.region 1 = .critical := by simp [σ₅, hσ4_r1]
    simpa [this] using hσ6_r1
  exact ⟨_, σ₆,
    (TimedRun.single hstep0).trans
      (hrun₂.trans ((TimedRun.single hstep1).trans (hrun₄.trans ((TimedRun.single hstep_write).trans hrun₆)))),
    hσ6_r0, hσ6_r1', hσ6_reg⟩
```

#### no_progress_at_ratio_bound

If b is the upper step bound and a is the positive lower step bound, two processes with one read/write register cannot achieve a deadline of (b/a)·b while preserving mutual exclusion.

[Lean source](../DistributedAlgorithms/SharedMemory/TimedOneRegisterLowerBound.lean#L1061)

```lean
/-- No two-process mutual exclusion protocol using a single atomic multi-writer read/write
register can satisfy mutual exclusion on all legal finite timed prefixes together with
universal trying-region progress within inclusive elapsed real time `(upper / lower) * upper`
over all time-divergent admissible executions. -/
theorem no_progress_at_ratio_bound {Local : Type u} {Reg : Type v}
    (P : Protocol Local Reg)
    {lower upper : ℝ}
    (hlow : 0 < lower)
    (hlu : lower ≤ upper)
    (hCtrl : CtrlEnabled P)
    (hUser : UserEnabled P)
    (hSafe : MutualExclusion P lower upper) :
    ¬ BoundedProgress P lower upper ((upper / lower) * upper) := by
  intro hProg
  obtain ⟨s_req0, s_end0, v_end0, tr0, hreq0, htr0, hctrl0, _, _⟩ :=
    slow_solo_witness P hlow hlu hCtrl hUser hProg 0
  obtain ⟨s_req1, s_end1, v_end1, tr1, hreq1, htr1, hctrl1, _, hbound1⟩ :=
    slow_solo_witness P hlow hlu hCtrl hUser hProg 1
  have hm1 : (tr1.length : ℝ) * lower ≤ upper :=
    step_count_fast_bound hlow hlu hbound1
  have hw0 : ∃ a ∈ tr0, a.isWrite = true :=
    solo_to_grant_has_write hlow hlu hSafe hreq0 htr0 hctrl0 hreq1 htr1 hctrl1
  obtain ⟨es, σ, hrun, hr0, hr1, _⟩ :=
    first_write_measured_splice hlow hlu hreq0 htr0 hctrl0 hw0 hreq1 htr1 hctrl1 hm1
  exact hSafe es σ hrun ⟨hr0, hr1⟩
```

<a id="eventual-timing-register-lower-bound"></a>

## §24.4.2 · A register lower bound under eventual timing · Why does eventual timing still require one register per process?

A bounded suffix forces progress after an arbitrary reachable history. Before stabilization, covering writes erase the evidence of another process’s entry.

#### prefix_extension_of_period

Choose a period inside the permitted interval. Visit each process once per period and check for a user release immediately after its visit. The suffix preserves the earlier actions and timestamps, including any timing violations.

[Lean source](../DistributedAlgorithms/MutualExclusion/EventualRegisterCount.lean#L906)

```lean
/-- Extend any timed prefix (preserving its action sequence, prefix timestamps,
and stabilization boundary time) by a periodic `[lower, upper]`-timed suffix of
any period `δ ∈ [lower, upper]`. -/
theorem prefix_extension_of_period {A : Machine M}
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i)
    {s : Config (cyclic M)} (pref : TimedPrefix A s)
    {lower upper δ : ℝ} (hlo : 0 < lower) (hδlo : lower ≤ δ) (hδhi : δ ≤ upper) :
    ∃ e : EventuallyTimedExecution A lower upper,
      e.boundary = s ∧
      e.prefixRun.actions = pref.actions ∧
      e.prefixRun.times = pref.times ∧
      e.prefixRun.boundTime = pref.boundTime ∧
      e.suffix = roundSuffix A s pref.boundTime δ ∧
      e.suffix.NoFreshTry ∧
      e.suffix.RemainderFrozen s := by
  obtain ⟨htimed, hrel, hnoTry, hfrozen⟩ :=
    roundSuffix_eventuallyTimed hact pref.reachable pref.boundTime hlo hδlo hδhi
  exact ⟨⟨s, pref, roundSuffix A s pref.boundTime δ, htimed, hrel⟩,
    rfl, rfl, rfl, rfl, rfl, hnoTry, hfrozen⟩
```

#### eventualDrainFinite

The suffix issues no fresh entry requests. Each grant, release or exit acknowledgment reduces the remaining work across the four user regions. If any work is left at a boundary of minimum weight, progress or a user release forces that weight to decrease again.

[Lean source](../DistributedAlgorithms/MutualExclusion/EventualRegisterCount.lean#L1170)

```lean
/-- Finite drain witness: from any reachable `cyclic M` state, the periodic timed
suffix reaches a state of least remaining region weight, which must be `Idle`,
using only initially non-remainder actors. -/
theorem eventualDrainFinite {A : Machine M} {lower upper : ℝ}
    (sol : EventualSolves A lower upper) {s : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) s) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧
      Idle (cyclic M) t ∧
      ∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder := by
  classical
  have hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i :=
    fun u hu i => (sol.activeEnabled u hu i).mpr
  obtain ⟨e, hb, _, hnoTry, hfrozen⟩ :=
    prefix_extension_of_reachable hact hreach 0 le_rfl sol.lower_pos sol.lower_le_upper
  let σ := e.suffix
  have hstart : σ.state 0 = s := e.timed.start.trans hb
  have hleg : σ.Legal A := e.timed.legal
  have hreachAt (k : Nat) : Reachable A (cyclic M) (σ.state k) := by
    obtain ⟨z, pref, hinit, hexec⟩ := hreach
    have hseg : Execution (closed A (cyclic M)) s (σ.actionsUpTo k) (σ.state k) :=
      hstart ▸ σ.exec_actionsUpTo hleg k
    exact ⟨z, pref ++ σ.actionsUpTo k, hinit, execAppend hexec hseg⟩
  let w (k : Nat) := cyclicRemaining (σ.state k)
  have attained : ∃ m, ∃ k : Nat, w k = m := ⟨w 0, 0, rfl⟩
  obtain ⟨l, hmin⟩ := Nat.find_spec attained
  have hstep (j : Nat) : w (j + 1) ≤ w j := by
    have hlegJ := hleg.2 j
    cases ha : σ.action j with
    | none =>
      rw [ha] at hlegJ
      show cyclicRemaining (σ.state (j + 1)) ≤ cyclicRemaining (σ.state j)
      rw [hlegJ]
    | some a =>
      rw [ha] at hlegJ
      exact (cyclicRemaining_step_of_noFreshTry sol.wellFormed (hreachAt j) hlegJ
        (fun i heq => hnoTry j i (ha.trans (congrArg some heq)))).1
  have hupper {j : Nat} (hlj : l ≤ j) : w j ≤ w l := by
    induction hlj with
    | refl => exact le_rfl
    | step _ ih => exact (hstep _).trans ih
  have hnoPort {j : Nat} {a : Label M} (hlj : l ≤ j)
      (ha : σ.action j = some a) (hport : isPort a.2 = true) : False := by
    have hlegJ := hleg.2 j
    rw [ha] at hlegJ
    have hdrop : w (j + 1) < w j :=
      (cyclicRemaining_step_of_noFreshTry sol.wellFormed (hreachAt j) hlegJ
        (fun i heq => hnoTry j i (ha.trans (congrArg some heq)))).2 hport
    have hub : w j ≤ w l := hupper hlj
    have hlb : Nat.find attained ≤ w (j + 1) := Nat.find_min' attained ⟨j + 1, rfl⟩
    omega
  have hnoCrit (i : Fin n) : regionAt (cyclic M) (σ.state l) i ≠ .critical := by
    intro hcrit
    obtain ⟨j, hlj, hrel⟩ := e.userReleases l i hcrit
    exact hnoPort hlj hrel rfl
  have hidle : Idle (cyclic M) (σ.state l) := by
    intro i
    cases hr : regionAt (cyclic M) (σ.state l) i with
    | remainder => rfl
    | critical => exact (hnoCrit i hr).elim
    | trying =>
      obtain ⟨j, hlj, p, hgrant⟩ := sol.entryProgress e l ⟨i, hr⟩ hnoCrit
      exact (hnoPort hlj hgrant rfl).elim
    | exit =>
      obtain ⟨j, hlj, p, hdone⟩ := sol.exitProgress e l ⟨i, hr⟩
      exact (hnoPort hlj hdone rfl).elim
  exact ⟨σ.actionsUpTo l, σ.state l, hstart ▸ σ.exec_actionsUpTo hleg l, hidle,
    σ.actors_nonRemainder_of_frozen hfrozen l⟩
```

#### theorem_24_7

Use the bounded continuations to justify the finite moves in the covering argument. Splice those moves during the asynchronous prefix, where safety still applies. The final cover assigns each process a distinct register.

[Lean source](../DistributedAlgorithms/MutualExclusion/EventualRegisterCount.lean#L1375)

```lean
/-- Theorem 24.7. An algorithm that guarantees safety under arbitrary
asynchrony and progress under eventual step bounds needs at least as many
registers as processes. Bounded completions of reachable prefixes supply the
progress witnesses for the untimed covering argument. -/
theorem theorem_24_7 [Fintype M.Var] (hn : 2 ≤ n)
    {A : Machine M} {lower upper : ℝ} (sol : EventualSolves A lower upper)
    (rw : ReadWrite A) : n ≤ Fintype.card M.Var := by
  have entry {s : Config (cyclic M)} (reach : Reachable A (cyclic M) s)
      (trying : ∃ j, regionAt (cyclic M) s j = .trying)
      (empty : ∀ j, regionAt (cyclic M) s j ≠ .critical) :
      ∃ (j : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
        Execution (closed A (cyclic M)) s as t ∧
        (∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder) ∧
        regionAt (cyclic M) s j ≠ .remainder ∧ regionAt (cyclic M) t j = .critical := by
    obtain ⟨as, t, j, exec, crit, grant, actors⟩ := eventualEntryFinite sol reach trying empty
    exact ⟨j, as, t, exec, actors, actors _ grant, crit⟩
  refine multi_writer_register_count_of_steps A
    ⟨sol.mutex, solo_from_entry (@entry), peer_to_critical hn (@entry) ?_, eventualDrainFinite sol⟩ rw
  intro s reach exiting
  obtain ⟨as, t, j, exec, start, finish, _, actors⟩ := eventualExitFinite sol reach exiting
  exact ⟨j, as, t, exec, actors, start, finish⟩
```

## Supporting definitions and lemmas

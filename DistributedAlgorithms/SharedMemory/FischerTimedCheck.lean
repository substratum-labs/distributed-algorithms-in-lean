import DistributedAlgorithms.SharedMemory.Fischer

namespace DistributedAlgorithms.SharedMemory.FischerTimedCheck

open DistributedAlgorithms.SharedMemory
open DistributedAlgorithms.SharedMemory.Fischer
  (Params PC LocalAction CoreState State Event localAction pureStep pureStep_pc_ne)

/-!
# Independent Timer-Check Variant of Fischer's Mutual Exclusion Protocol

This module formalizes the independent timer-check variant of Fischer's
single-register mutual exclusion algorithm, where the `k` counted post-write
steps are replaced by a single atomic ownership check with elapsed bounds
`[k * a, k * b]`, while all other controlled local transitions retain `[a, b]`
and user actions (`req`, `exit`) remain unbounded.

Key results proved in this module:
- **Independent timed transition system** (`Step`, `Reachable`, `Exec`),
  with no witness from the counted model in its definitions and with `b < k * a`
  kept strictly as a theorem hypothesis.
- **Direct timed-model safety**: reachability invariants (`Normalized`,
  `TimingInv`, `SafetyInv`), uniqueness of protected owners, and mutual
  exclusion under `b < k * a`.
- **Forward counted-to-timed projection**: via an auxiliary ghost clock
  recording each process's last non-noop step timestamp, every finite reachable
  state and every time-divergent infinite execution of `Fischer` projects to
  the independent timed-check model while preserving timestamps, critical-section
  membership, all non-noop timed local actions, and external I/O observations
  (`req`, `enter`, `exit`, `retRem`) pointwise and on filtered indexed prefixes.
- **Boundary counterexample transfer**: the tight non-strict boundary violation
  at `k * a = b` transfers directly through the projection.
-/

section Model

/-- Collapse all counted post-write delay phases to the single check phase `.delay 0`. -/
@[simp] def normPC : PC → PC
  | .delay _ => .delay 0
  | p => p

/-- Normalized core state: identical register value with every `.delay d` collapsed to `.delay 0`. -/
def normCore {n : ℕ} (c : CoreState n) : CoreState n where
  x := c.x
  pc := fun i => normPC (c.pc i)

@[simp] lemma normCore_x {n : ℕ} (c : CoreState n) : (normCore c).x = c.x := rfl

@[simp] lemma normCore_pc {n : ℕ} (c : CoreState n) (i : Fin n) :
    (normCore c).pc i = normPC (c.pc i) := rfl

@[simp] lemma normPC_isControlled (pc : PC) : (normPC pc).isControlled ↔ pc.isControlled := by
  cases pc <;> simp

@[simp] lemma normPC_eq_crit_iff (pc : PC) : normPC pc = .crit ↔ pc = .crit := by
  cases pc <;> simp

/-- Lower elapsed-time guard for controlled transitions in the timer-check model. -/
@[simp] def phaseLower (P : Params) : PC → ℝ
  | .delay _ => (P.k : ℝ) * P.a
  | _ => P.a

/-- Upper elapsed-time bound for controlled transitions in the timer-check model. -/
@[simp] def phaseUpper (P : Params) : PC → ℝ
  | .delay _ => (P.k : ℝ) * P.b
  | _ => P.b

lemma phaseUpper_pos (P : Params) : ∀ pc : PC, 0 < phaseUpper P pc
  | .delay _ => mul_pos (by exact_mod_cast P.hk) P.b_pos
  | .rem | .poll | .poised | .ready | .crit | .releasing | .returning => P.b_pos

/-- Independent timed transition relation for the timer-check variant.
Ordinary controlled actions use `[a, b]`, while the post-write ownership check
uses `[k * a, k * b]` measured from the write timestamp stored in `last`. -/
inductive Step (P : Params) {n : ℕ} : State n → Event n → State n → Prop where
  | tick (s : State n) (t : ℝ)
      (hmono : s.now ≤ t)
      (hupper : ∀ j, (s.core.pc j).isControlled → t ≤ s.last j + phaseUpper P (s.core.pc j)) :
      Step P s (.tick t) { s with now := t }
  | proc (s : State n) (i : Fin n)
      (hlower : (s.core.pc i).isControlled → s.last i + phaseLower P (s.core.pc i) ≤ s.now) :
      Step P s (.proc i)
        { core := pureStep 1 s.core i
          now := s.now
          last := Function.update s.last i s.now }

/-- Finite-run reachability from `State.init n` in the independent timer-check model. -/
inductive Reachable (P : Params) {n : ℕ} : State n → Prop where
  | init : Reachable P (State.init n)
  | step {s s' : State n} {e : Event n} :
      Reachable P s → Step P s e s' → Reachable P s'

/-- Admissible (time-divergent) infinite execution of the independent timer-check model.
No fairness, correspondence, or safety condition is assumed. -/
structure Exec (P : Params) (n : ℕ) where
  state : ℕ → State n
  event : ℕ → Event n
  init_eq : state 0 = State.init n
  step_valid : ∀ m, Step P (state m) (event m) (state (m + 1))
  time_diverges : ∀ T : ℝ, ∃ m, T < (state m).now

lemma Exec.reachable {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    Reachable P (E.state m) := by
  induction m with
  | zero => rw [E.init_eq]; exact .init
  | succ m ih => exact .step ih (E.step_valid m)

end Model

section Observations

/-- External input/output labels of the mutual exclusion interface. -/
inductive VisibleAction where
  | req
  | enter
  | exit
  | retRem
  deriving DecidableEq, Repr

/-- Project a local protocol action to an external I/O label, hiding internal actions. -/
@[simp] def visibleOfLocal : LocalAction → Option VisibleAction
  | .req => some .req
  | .enter => some .enter
  | .exit => some .exit
  | .retRem => some .retRem
  | _ => none

/-- Timed non-noop local action emitted by transition `(s, e)`.
Time passage (`.tick`) and counted-model `.noop` steps are invisible (`none`). -/
@[simp] def stepAction {n : ℕ} (s : State n) (e : Event n) :
    Option (ℝ × Fin n × LocalAction) :=
  match e with
  | .tick _ => none
  | .proc i =>
      match localAction s.core i with
      | .noop => none
      | a => some (s.now, i, a)

/-- Timed external I/O observation emitted by transition `(s, e)`.
Time passage and all internal actions (including `.noop`) are invisible (`none`). -/
@[simp] def stepVisible {n : ℕ} (s : State n) (e : Event n) :
    Option (ℝ × Fin n × VisibleAction) :=
  match e with
  | .tick _ => none
  | .proc i =>
      match visibleOfLocal (localAction s.core i) with
      | some a => some (s.now, i, a)
      | none => none

lemma stepVisible_eq_bind_stepAction {n : ℕ} (s : State n) (e : Event n) :
    stepVisible s e =
      (stepAction s e).bind (fun x => (visibleOfLocal x.2.2).map (fun v => (x.1, x.2.1, v))) := by
  cases e with
  | tick _ => rfl
  | proc i =>
    cases ha : localAction s.core i <;> simp [ha]

/-- Filtered indexed prefix of non-noop timed actions over the first `N` transitions. -/
def actionPrefix {n : ℕ} (st : ℕ → State n) (ev : ℕ → Event n) (N : ℕ) :
    List (ℝ × Fin n × LocalAction) :=
  (List.range N).filterMap (fun m => stepAction (st m) (ev m))

/-- Filtered indexed prefix of external I/O observations over the first `N` transitions. -/
def visiblePrefix {n : ℕ} (st : ℕ → State n) (ev : ℕ → Event n) (N : ℕ) :
    List (ℝ × Fin n × VisibleAction) :=
  (List.range N).filterMap (fun m => stepVisible (st m) (ev m))

end Observations

section DirectSafety

/-- Every reachable state of the timer-check model uses only `.delay 0` as its waiting phase. -/
def Normalized {n : ℕ} (s : State n) : Prop :=
  ∀ i d, s.core.pc i = .delay d → d = 0

lemma normalized_init (n : ℕ) : Normalized (State.init n) := by
  intro i d h
  simp [State.init, CoreState.init] at h

lemma normalized_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (hn : Normalized s) (hstep : Step P s e s') : Normalized s' := by
  cases hstep with
  | tick _ _ _ => exact hn
  | proc p _ =>
    intro i d hi
    by_cases hip : i = p
    · subst hip
      cases hpc : s.core.pc i with
      | rem => simp [pureStep, hpc] at hi
      | poll =>
        cases hx : s.core.x <;> simp [pureStep, hpc, hx] at hi
      | poised =>
        simp [pureStep, hpc] at hi
        omega
      | delay d0 =>
        have hd0 : d0 = 0 := hn i d0 hpc
        subst hd0
        by_cases hx : s.core.x = some i <;> simp [pureStep, hpc, hx] at hi
      | ready => simp [pureStep, hpc] at hi
      | crit => simp [pureStep, hpc] at hi
      | releasing => simp [pureStep, hpc] at hi
      | returning => simp [pureStep, hpc] at hi
    · rw [pureStep_pc_ne 1 s.core p i hip] at hi
      exact hn i d hi

theorem reachable_normalized {P : Params} {n : ℕ} {s : State n}
    (hr : Reachable P s) : Normalized s := by
  induction hr with
  | init => exact normalized_init n
  | step _ hstep ih => exact normalized_step ih hstep

/-- Basic timing invariant for all reachable states of the timer-check model
(independent of `b < k * a`). -/
structure TimingInv (P : Params) {n : ℕ} (s : State n) : Prop where
  last_le_now : ∀ i, s.last i ≤ s.now
  deadline : ∀ i, (s.core.pc i).isControlled → s.now ≤ s.last i + phaseUpper P (s.core.pc i)

lemma timingInv_init (P : Params) (n : ℕ) : TimingInv P (State.init n) where
  last_le_now := fun _ => le_refl 0
  deadline := fun _ h => by simp [State.init, CoreState.init] at h

lemma timingInv_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (ht : TimingInv P s) (hstep : Step P s e s') : TimingInv P s' := by
  cases hstep with
  | tick t hmono hupper =>
    exact
      { last_le_now := fun i => le_trans (ht.last_le_now i) hmono
        deadline := hupper }
  | proc p _ =>
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hip : i = p
      · subst hip; simp
      · simp [hip]; exact ht.last_le_now i
    · intro i hi
      by_cases hip : i = p
      · subst hip
        simpa only [Function.update_self, le_add_iff_nonneg_right] using
          (phaseUpper_pos P ((pureStep 1 s.core i).pc i)).le
      · rw [pureStep_pc_ne 1 s.core p i hip] at hi ⊢
        simp [hip]
        exact ht.deadline i hi

theorem reachable_timingInv {P : Params} {n : ℕ} {s : State n}
    (hr : Reachable P s) : TimingInv P s := by
  induction hr with
  | init => exact timingInv_init P n
  | step _ hstep ih => exact timingInv_step ih hstep

/-- Direct safety invariant for the independent timer-check model under `b < k * a`:
1. While `x = some i` and `i` is awaiting its timed check, every poised `j` has
   deadline strictly earlier than `i`'s earliest check time `last i + k * a`.
2. Every protected process (`ready`, `crit`, `releasing`) owns `x`.
3. Whenever a protected process exists, no process is poised to write. -/
structure SafetyInv (P : Params) {n : ℕ} (s : State n) : Prop where
  check_guard :
    ∀ i, s.core.x = some i → s.core.pc i = .delay 0 →
      ∀ j, s.core.pc j = .poised →
        s.last j + P.b < s.last i + (P.k : ℝ) * P.a
  owner_x : ∀ i, (s.core.pc i).isProtected → s.core.x = some i
  owner_no_poised : ∀ i, (s.core.pc i).isProtected → ∀ j, s.core.pc j ≠ .poised

lemma safetyInv_init (P : Params) (n : ℕ) : SafetyInv P (State.init n) where
  check_guard := fun _ hx _ _ _ => by simp [State.init, CoreState.init] at hx
  owner_x := fun _ h => by simp [State.init, CoreState.init] at h
  owner_no_poised := fun _ h => by simp [State.init, CoreState.init] at h

lemma safetyInv_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (hSafe : P.b < (P.k : ℝ) * P.a)
    (hn : Normalized s) (ht : TimingInv P s) (hs : SafetyInv P s)
    (hstep : Step P s e s') : SafetyInv P s' := by
  cases hstep with
  | tick _ _ _ => exact ⟨hs.check_guard, hs.owner_x, hs.owner_no_poised⟩
  | proc p hlower =>
    cases hpc : s.core.pc p with
    | rem =>
      refine ⟨?_, ?_, ?_⟩
      · intro i hx hi j hj
        simp [pureStep, hpc] at hx hi hj ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip, hjp] at hi hj ⊢
        exact hs.check_guard i hx hi j hj
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        exact hs.owner_x i hi
      · intro i hi j hj
        simp [pureStep, hpc] at hi hj
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip, hjp] at hi hj
        exact hs.owner_no_poised i hi j hj
    | poll =>
      cases hx0 : s.core.x with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro i hx
          simp [pureStep, hpc, hx0] at hx
        · intro i hi
          simp [pureStep, hpc, hx0] at hi
          have hip : i ≠ p := by intro h; subst h; simp at hi
          simp [hip] at hi
          have hxi := hs.owner_x i hi
          simp [hx0] at hxi
        · intro i hi
          simp [pureStep, hpc, hx0] at hi
          have hip : i ≠ p := by intro h; subst h; simp at hi
          simp [hip] at hi
          have hxi := hs.owner_x i hi
          simp [hx0] at hxi
      | some q =>
        have hcore : pureStep 1 s.core p = s.core := by simp [pureStep, hpc, hx0]
        refine ⟨?_, ?_, ?_⟩
        · intro i hx hi j hj
          rw [hcore] at hx hi hj
          have hip : i ≠ p := by intro h; subst h; simp [hpc] at hi
          have hjp : j ≠ p := by intro h; subst h; simp [hpc] at hj
          simp [hip, hjp]
          exact hs.check_guard i hx hi j hj
        · intro i hi
          rw [hcore] at hi ⊢
          exact hs.owner_x i hi
        · intro i hi j hj
          rw [hcore] at hi hj
          exact hs.owner_no_poised i hi j hj
    | poised =>
      refine ⟨?_, ?_, ?_⟩
      · intro i hx hi j hj
        simp [pureStep, hpc] at hx hi hj ⊢
        subst hx
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hjp] at hj ⊢
        linarith [ht.last_le_now j, hSafe]
      · intro i hi
        simp [pureStep, hpc] at hi
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        exact absurd hpc (hs.owner_no_poised i hi p)
      · intro i hi
        simp [pureStep, hpc] at hi
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        exact absurd hpc (hs.owner_no_poised i hi p)
    | delay d =>
      have hd0 : d = 0 := hn p d hpc
      subst hd0
      by_cases hxp : s.core.x = some p
      · refine ⟨?_, ?_, ?_⟩
        · intro i hx hi
          simp [pureStep, hpc, hxp] at hx hi
          subst hx
          simp at hi
        · intro i hi
          simp [pureStep, hpc, hxp] at hi ⊢
          by_cases hip : i = p
          · exact hip.symm
          · simp [hip] at hi
            have hxi := hs.owner_x i hi
            rw [hxp] at hxi
            exact Option.some.inj hxi
        · intro i _ j hj
          simp [pureStep, hpc, hxp] at hj
          have hjp : j ≠ p := by intro h; subst h; simp at hj
          simp [hjp] at hj
          have hguard := hs.check_guard p hxp hpc j hj
          have hlow : s.last p + (P.k : ℝ) * P.a ≤ s.now := by
            simpa [hpc, phaseLower] using hlower (by simp [hpc])
          have hdl : s.now ≤ s.last j + P.b := by
            simpa [hj, phaseUpper] using ht.deadline j (by simp [hj])
          linarith
      · refine ⟨?_, ?_, ?_⟩
        · intro i hx hi j hj
          simp [pureStep, hpc, hxp] at hx hi hj ⊢
          have hip : i ≠ p := by intro h; subst h; simp at hi
          have hjp : j ≠ p := by intro h; subst h; simp at hj
          simp [hip, hjp] at hi hj ⊢
          exact hs.check_guard i hx hi j hj
        · intro i hi
          simp [pureStep, hpc, hxp] at hi ⊢
          have hip : i ≠ p := by intro h; subst h; simp at hi
          simp [hip] at hi
          exact hs.owner_x i hi
        · intro i hi j hj
          simp [pureStep, hpc, hxp] at hi hj
          have hip : i ≠ p := by intro h; subst h; simp at hi
          have hjp : j ≠ p := by intro h; subst h; simp at hj
          simp [hip, hjp] at hi hj
          exact hs.owner_no_poised i hi j hj
    | ready =>
      have hxp : s.core.x = some p := hs.owner_x p (by simp [hpc])
      have hnop : ∀ j, s.core.pc j ≠ .poised := hs.owner_no_poised p (by simp [hpc])
      refine ⟨?_, ?_, ?_⟩
      · intro i hx hi
        simp [pureStep, hpc, hxp] at hx hi
        subst hx
        simp at hi
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        by_cases hip : i = p
        · subst hip; exact hxp
        · simp [hip] at hi
          exact hs.owner_x i hi
      · intro i _ j hj
        simp [pureStep, hpc] at hj
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hjp] at hj
        exact hnop j hj
    | crit =>
      have hxp : s.core.x = some p := hs.owner_x p (by simp [hpc])
      have hnop : ∀ j, s.core.pc j ≠ .poised := hs.owner_no_poised p (by simp [hpc])
      refine ⟨?_, ?_, ?_⟩
      · intro i hx hi
        simp [pureStep, hpc, hxp] at hx hi
        subst hx
        simp at hi
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        by_cases hip : i = p
        · subst hip; exact hxp
        · simp [hip] at hi
          exact hs.owner_x i hi
      · intro i _ j hj
        simp [pureStep, hpc] at hj
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hjp] at hj
        exact hnop j hj
    | releasing =>
      have hxp : s.core.x = some p := hs.owner_x p (by simp [hpc])
      refine ⟨?_, ?_, ?_⟩
      · intro i hx
        simp [pureStep, hpc] at hx
      · intro i hi
        simp [pureStep, hpc] at hi
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        have hxi := hs.owner_x i hi
        rw [hxp] at hxi
        exact absurd (Option.some.inj hxi).symm hip
      · intro i hi
        simp [pureStep, hpc] at hi
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        have hxi := hs.owner_x i hi
        rw [hxp] at hxi
        exact absurd (Option.some.inj hxi).symm hip
    | returning =>
      refine ⟨?_, ?_, ?_⟩
      · intro i hx hi j hj
        simp [pureStep, hpc] at hx hi hj ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip, hjp] at hi hj ⊢
        exact hs.check_guard i hx hi j hj
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        exact hs.owner_x i hi
      · intro i hi j hj
        simp [pureStep, hpc] at hi hj
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip, hjp] at hi hj
        exact hs.owner_no_poised i hi j hj

theorem reachable_safetyInv {P : Params} {n : ℕ} {s : State n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s) : SafetyInv P s := by
  induction hr with
  | init => exact safetyInv_init P n
  | step hr_prev hstep ih =>
    exact safetyInv_step hSafe (reachable_normalized hr_prev) (reachable_timingInv hr_prev) ih hstep

/-- At most one process can be in a protected phase (`ready`, `crit`, `releasing`). -/
theorem protected_unique {P : Params} {n : ℕ} {s : State n} {i j : Fin n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s)
    (hi : (s.core.pc i).isProtected) (hj : (s.core.pc j).isProtected) : i = j := by
  have hs := reachable_safetyInv hSafe hr
  have h1 : s.core.x = some i := hs.owner_x i hi
  have h2 : s.core.x = some j := hs.owner_x j hj
  rw [h1] at h2
  exact Option.some.inj h2

/-- Reachable mutual exclusion for the independent timer-check model under `b < k * a`. -/
theorem mutual_exclusion {P : Params} {n : ℕ} {s : State n} {i j : Fin n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s)
    (hi : s.core.pc i = .crit) (hj : s.core.pc j = .crit) : i = j :=
  protected_unique hSafe hr (by simp [hi]) (by simp [hj])

theorem Exec.mutual_exclusion {P : Params} {n : ℕ} (E : Exec P n)
    (hSafe : P.b < (P.k : ℝ) * P.a) (m : ℕ) {i j : Fin n}
    (hi : (E.state m).core.pc i = .crit) (hj : (E.state m).core.pc j = .crit) : i = j :=
  FischerTimedCheck.mutual_exclusion hSafe (E.reachable m) hi hj

end DirectSafety

section CountedToTimedProjection

private lemma coreState_eq {n : ℕ} {c₁ c₂ : CoreState n}
    (hx : c₁.x = c₂.x) (hpc : ∀ i, c₁.pc i = c₂.pc i) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  funext i
  exact hpc i

lemma normCore_pureStep_noop {n : ℕ} (k : ℕ) (c : CoreState n) (p : Fin n) (d : ℕ)
    (hpc : c.pc p = .delay (d + 1)) :
    normCore (pureStep k c p) = normCore c := by
  apply coreState_eq
  · simp [pureStep, hpc]
  · intro i
    by_cases hip : i = p
    · subst hip; simp [pureStep, hpc]
    · simp [pureStep, hpc, hip]

lemma normCore_pureStep_nonNoop {n : ℕ} (k : ℕ) (c : CoreState n) (p : Fin n)
    (hnot : ∀ d, c.pc p ≠ .delay (d + 1)) :
    normCore (pureStep k c p) = pureStep 1 (normCore c) p := by
  apply coreState_eq
  · cases hpc : c.pc p with
    | rem => simp [pureStep, hpc]
    | poll => cases hx : c.x <;> simp [pureStep, hpc, hx]
    | poised => simp [pureStep, hpc]
    | delay d =>
      cases d with
      | zero => by_cases hx : c.x = some p <;> simp [pureStep, hpc, hx]
      | succ d => exact absurd hpc (hnot d)
    | ready => simp [pureStep, hpc]
    | crit => simp [pureStep, hpc]
    | releasing => simp [pureStep, hpc]
    | returning => simp [pureStep, hpc]
  · intro i
    cases hpc : c.pc p with
    | rem => by_cases hip : i = p <;> simp [pureStep, hpc, hip]
    | poll =>
      cases hx : c.x with
      | none => by_cases hip : i = p <;> simp [pureStep, hpc, hx, hip]
      | some _ => simp [pureStep, hpc, hx]
    | poised => by_cases hip : i = p <;> simp [pureStep, hpc, hip]
    | delay d =>
      cases d with
      | zero =>
        by_cases hx : c.x = some p <;> by_cases hip : i = p <;> simp [pureStep, hpc, hx, hip]
      | succ d => exact absurd hpc (hnot d)
    | ready => by_cases hip : i = p <;> simp [pureStep, hpc, hip]
    | crit => by_cases hip : i = p <;> simp [pureStep, hpc, hip]
    | releasing => by_cases hip : i = p <;> simp [pureStep, hpc, hip]
    | returning => by_cases hip : i = p <;> simp [pureStep, hpc, hip]

/-- Projected timed-check state obtained from a counted state `s` and ghost clock `w`. -/
def projState {n : ℕ} (s : State n) (w : Fin n → ℝ) : State n where
  core := normCore s.core
  now := s.now
  last := w

lemma projState_init (n : ℕ) : projState (State.init n) (fun _ => 0) = State.init n := rfl

/-- Update the auxiliary ghost clock `w`: record `s.now` only on non-noop process steps. -/
def updateGhost {n : ℕ} (s : State n) (w : Fin n → ℝ) : Event n → (Fin n → ℝ)
  | .tick _ => w
  | .proc i =>
      match s.core.pc i with
      | .delay (_ + 1) => w
      | _ => Function.update w i s.now

/-- Project a counted-model event to the timer-check model:
counted `.noop` steps (`.delay (d + 1)`) map to zero-time ticks `.tick s.now`. -/
def projEvent {n : ℕ} (s : State n) : Event n → Event n
  | .tick t => .tick t
  | .proc i =>
      match s.core.pc i with
      | .delay (_ + 1) => .tick s.now
      | _ => .proc i

/-- Invariant relating a counted state `s` to the auxiliary ghost clock `w`:
outside post-write delay `w i = s.last i`; at `.delay d` with `completed = k - (d + 1)`
completed delay steps, `s.last i` lies within `[w i + completed * a, w i + completed * b]`. -/
structure ProjInv (P : Params) {n : ℕ} (s : State n) (w : Fin n → ℝ) : Prop where
  non_delay : ∀ i, (∀ d, s.core.pc i ≠ .delay d) → w i = s.last i
  delay_interval : ∀ i d, s.core.pc i = .delay d →
    w i + ((P.k - (d + 1) : ℕ) : ℝ) * P.a ≤ s.last i ∧
    s.last i ≤ w i + ((P.k - (d + 1) : ℕ) : ℝ) * P.b

lemma projInv_init (P : Params) (n : ℕ) : ProjInv P (State.init n) (fun _ => 0) where
  non_delay := fun _ _ => rfl
  delay_interval := fun _ _ h => by simp [State.init, CoreState.init] at h

private lemma phaseLower_of_nonDelay (P : Params) {pc : PC} (hnd : ∀ d, pc ≠ .delay d) :
    phaseLower P (normPC pc) = P.a := by
  cases pc with
  | delay d => exact absurd rfl (hnd d)
  | rem => rfl
  | poll => rfl
  | poised => rfl
  | ready => rfl
  | crit => rfl
  | releasing => rfl
  | returning => rfl

private lemma phaseUpper_of_nonDelay (P : Params) {pc : PC} (hnd : ∀ d, pc ≠ .delay d) :
    phaseUpper P (normPC pc) = P.b := by
  cases pc with
  | delay d => exact absurd rfl (hnd d)
  | rem => rfl
  | poll => rfl
  | poised => rfl
  | ready => rfl
  | crit => rfl
  | releasing => rfl
  | returning => rfl

private lemma projEvent_of_nonDelay {n : ℕ} (s : State n) {p : Fin n}
    (hnd : ∀ d, s.core.pc p ≠ .delay d) :
    projEvent s (.proc p) = .proc p := by
  cases hpc : s.core.pc p with
  | delay d => exact absurd hpc (hnd d)
  | rem => simp [projEvent, hpc]
  | poll => simp [projEvent, hpc]
  | poised => simp [projEvent, hpc]
  | ready => simp [projEvent, hpc]
  | crit => simp [projEvent, hpc]
  | releasing => simp [projEvent, hpc]
  | returning => simp [projEvent, hpc]

private lemma updateGhost_of_nonDelay {n : ℕ} (s : State n) (w : Fin n → ℝ) {p : Fin n}
    (hnd : ∀ d, s.core.pc p ≠ .delay d) :
    updateGhost s w (.proc p) = Function.update w p s.now := by
  cases hpc : s.core.pc p with
  | delay d => exact absurd hpc (hnd d)
  | rem => simp [updateGhost, hpc]
  | poll => simp [updateGhost, hpc]
  | poised => simp [updateGhost, hpc]
  | ready => simp [updateGhost, hpc]
  | crit => simp [updateGhost, hpc]
  | releasing => simp [updateGhost, hpc]
  | returning => simp [updateGhost, hpc]

private lemma updateGhost_proc_ne {n : ℕ} (s : State n) (w : Fin n → ℝ) (p i : Fin n)
    (hip : i ≠ p) : updateGhost s w (.proc p) i = w i := by
  cases hpc : s.core.pc p with
  | delay d => cases d <;> simp [updateGhost, hpc, hip]
  | rem | poll | poised | ready | crit | releasing | returning =>
      simp [updateGhost, hpc, hip]

lemma proj_upper_guard {P : Params} {n : ℕ} {s : State n} {w : Fin n → ℝ} {t : ℝ}
    (hd : Fischer.DelayBound P s) (hp : ProjInv P s w)
    (hupper : ∀ j, (s.core.pc j).isControlled → t ≤ s.last j + P.b) :
    ∀ j, ((normCore s.core).pc j).isControlled →
      t ≤ w j + phaseUpper P ((normCore s.core).pc j) := by
  intro j hj
  have hj' : (s.core.pc j).isControlled := (normPC_isControlled (s.core.pc j)).mp hj
  have hup : t ≤ s.last j + P.b := hupper j hj'
  by_cases hdel : ∃ d, s.core.pc j = .delay d
  · rcases hdel with ⟨d, hpc⟩
    have hpu : phaseUpper P ((normCore s.core).pc j) = (P.k : ℝ) * P.b := by
      simp [hpc]
    rw [hpu]
    obtain ⟨_, hhi⟩ := hp.delay_interval j d hpc
    have hnat : P.k - (d + 1) + 1 ≤ P.k := by
      have := P.hk
      have := hd j d hpc
      omega
    have hreal : ((P.k - (d + 1) : ℕ) : ℝ) + 1 ≤ (P.k : ℝ) := by
      have h : ((P.k - (d + 1) + 1 : ℕ) : ℝ) ≤ (P.k : ℝ) := Nat.cast_le.mpr hnat
      simpa [Nat.cast_add] using h
    have hmul : (((P.k - (d + 1) : ℕ) : ℝ) + 1) * P.b ≤ (P.k : ℝ) * P.b :=
      mul_le_mul_of_nonneg_right hreal (le_of_lt P.b_pos)
    rw [add_mul, one_mul] at hmul
    linarith
  · have hnd : ∀ d, s.core.pc j ≠ .delay d := fun d h => hdel ⟨d, h⟩
    have hw : w j = s.last j := hp.non_delay j hnd
    have hpu : phaseUpper P ((normCore s.core).pc j) = P.b :=
      phaseUpper_of_nonDelay P hnd
    rw [hw, hpu]
    exact hup

lemma projInv_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n} {w : Fin n → ℝ}
    (ht : Fischer.TimingInv P s) (hd : Fischer.DelayBound P s) (hp : ProjInv P s w)
    (hstep : Fischer.Step P s e s') :
    ProjInv P s' (updateGhost s w e) := by
  cases hstep with
  | tick _ _ _ => exact ⟨hp.non_delay, hp.delay_interval⟩
  | proc p hlower =>
    refine ⟨?_, ?_⟩
    · intro i hnd
      by_cases hip : i = p
      · subst hip
        cases hpc : s.core.pc i with
        | rem => simp [updateGhost, hpc]
        | poll => simp [updateGhost, hpc]
        | poised => exact absurd (by simp [pureStep, hpc]) (hnd (P.k - 1))
        | delay d =>
          cases d with
          | zero => simp [updateGhost, hpc]
          | succ d => exact absurd (by simp [pureStep, hpc]) (hnd d)
        | ready => simp [updateGhost, hpc]
        | crit => simp [updateGhost, hpc]
        | releasing => simp [updateGhost, hpc]
        | returning => simp [updateGhost, hpc]
      · rw [updateGhost_proc_ne s w p i hip]
        simp [hip]
        apply hp.non_delay i
        intro d hpc
        exact hnd d (by rw [pureStep_pc_ne P.k s.core p i hip]; exact hpc)
    · intro i d hi
      by_cases hip : i = p
      · subst hip
        cases hpc : s.core.pc i with
        | rem => simp [pureStep, hpc] at hi
        | poll => cases hx : s.core.x <;> simp [pureStep, hpc, hx] at hi
        | poised =>
          simp [pureStep, hpc] at hi
          subst hi
          have hzero : P.k - (P.k - 1 + 1) = 0 := by
            have := P.hk
            omega
          simp [updateGhost, hpc, hzero]
        | delay d0 =>
          cases d0 with
          | zero => by_cases hx : s.core.x = some i <;> simp [pureStep, hpc, hx] at hi
          | succ d0 =>
            simp [pureStep, hpc] at hi
            subst hi
            have hbound : d0 + 1 ≤ P.k - 1 := hd i (d0 + 1) hpc
            have hnat : P.k - (d0 + 1 + 1) + 1 = P.k - (d0 + 1) := by
              have := P.hk
              omega
            have hreal :
                ((P.k - (d0 + 1 + 1) : ℕ) : ℝ) + 1 = ((P.k - (d0 + 1) : ℕ) : ℝ) := by
              have h :
                  ((P.k - (d0 + 1 + 1) + 1 : ℕ) : ℝ) = ((P.k - (d0 + 1) : ℕ) : ℝ) := by
                exact_mod_cast hnat
              simpa [Nat.cast_add] using h
            obtain ⟨hlo, hhi⟩ := hp.delay_interval i (d0 + 1) hpc
            have hstep_lo : s.last i + P.a ≤ s.now := hlower (by simp [hpc])
            have hstep_hi : s.now ≤ s.last i + P.b := ht.deadline i (by simp [hpc])
            have hw_eq : updateGhost s w (.proc i) i = w i := by simp [updateGhost, hpc]
            rw [hw_eq, ← hreal]
            simp only [Function.update_self, add_mul, one_mul]
            constructor <;> linarith
        | ready => simp [pureStep, hpc] at hi
        | crit => simp [pureStep, hpc] at hi
        | releasing => simp [pureStep, hpc] at hi
        | returning => simp [pureStep, hpc] at hi
      · rw [pureStep_pc_ne P.k s.core p i hip] at hi
        rw [updateGhost_proc_ne s w p i hip]
        simpa only [Function.update_of_ne hip] using hp.delay_interval i d hi

private lemma proj_step_nonDelay {P : Params} {n : ℕ} {s : State n} {w : Fin n → ℝ} {p : Fin n}
    (hp : ProjInv P s w)
    (hnd : ∀ d, s.core.pc p ≠ .delay d)
    (hlower : (s.core.pc p).isControlled → s.last p + P.a ≤ s.now) :
    Step P (projState s w) (projEvent s (.proc p))
      (projState
        { core := pureStep P.k s.core p
          now := s.now
          last := Function.update s.last p s.now }
        (updateGhost s w (.proc p))) := by
  have hnot : ∀ d, s.core.pc p ≠ .delay (d + 1) := fun d => hnd (d + 1)
  have hev : projEvent s (.proc p) = .proc p := projEvent_of_nonDelay s hnd
  have hghost : updateGhost s w (.proc p) = Function.update w p s.now :=
    updateGhost_of_nonDelay s w hnd
  have hcore : normCore (pureStep P.k s.core p) = pureStep 1 (normCore s.core) p :=
    normCore_pureStep_nonNoop P.k s.core p hnot
  have hstate :
      projState
        { core := pureStep P.k s.core p
          now := s.now
          last := Function.update s.last p s.now }
        (updateGhost s w (.proc p)) =
      { core := pureStep 1 (projState s w).core p
        now := (projState s w).now
        last := Function.update (projState s w).last p (projState s w).now } := by
    simp [projState, hcore, hghost]
  rw [hev, hstate]
  apply Step.proc
  intro hctrl
  have hctrl' : (s.core.pc p).isControlled := by simpa [projState] using hctrl
  have hw : w p = s.last p := hp.non_delay p hnd
  have hpl : phaseLower P ((projState s w).core.pc p) = P.a :=
    phaseLower_of_nonDelay P hnd
  change w p + phaseLower P ((projState s w).core.pc p) ≤ s.now
  rw [hw, hpl]
  exact hlower hctrl'

/-- One-step forward simulation from the counted model to the independent timer-check model. -/
lemma proj_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n} {w : Fin n → ℝ}
    (ht : Fischer.TimingInv P s) (hd : Fischer.DelayBound P s) (hp : ProjInv P s w)
    (hstep : Fischer.Step P s e s') :
    Step P (projState s w) (projEvent s e) (projState s' (updateGhost s w e)) := by
  cases hstep with
  | tick t hmono hupper =>
    exact Step.tick (projState s w) t hmono (proj_upper_guard hd hp hupper)
  | proc p hlower =>
    by_cases hdel : ∃ d, s.core.pc p = .delay d
    · rcases hdel with ⟨d, hpc⟩
      cases d with
      | zero =>
        have hnot : ∀ d0, s.core.pc p ≠ .delay (d0 + 1) := by
          intro d0 h
          rw [hpc] at h
          cases h
        have hev : projEvent s (.proc p) = .proc p := by simp [projEvent, hpc]
        have hghost : updateGhost s w (.proc p) = Function.update w p s.now := by
          simp [updateGhost, hpc]
        have hcore : normCore (pureStep P.k s.core p) = pureStep 1 (normCore s.core) p :=
          normCore_pureStep_nonNoop P.k s.core p hnot
        have hstate :
            projState
              { core := pureStep P.k s.core p
                now := s.now
                last := Function.update s.last p s.now }
              (updateGhost s w (.proc p)) =
            { core := pureStep 1 (projState s w).core p
              now := (projState s w).now
              last := Function.update (projState s w).last p (projState s w).now } := by
          simp [projState, hcore, hghost]
        rw [hev, hstate]
        apply Step.proc
        intro _
        have hreal : ((P.k - 1 : ℕ) : ℝ) + 1 = (P.k : ℝ) := by
          have h : ((P.k - 1 + 1 : ℕ) : ℝ) = (P.k : ℝ) := by
            exact_mod_cast P.k_sub_one_add_one
          simpa [Nat.cast_add] using h
        obtain ⟨hlo, _⟩ := hp.delay_interval p 0 hpc
        have hstep_lo : s.last p + P.a ≤ s.now := hlower (by simp [hpc])
        have hpl : phaseLower P ((projState s w).core.pc p) = (P.k : ℝ) * P.a := by
          simp [projState, hpc]
        change w p + phaseLower P ((projState s w).core.pc p) ≤ s.now
        rw [hpl, ← hreal, add_mul, one_mul]
        linarith
      | succ d =>
        have hev : projEvent s (.proc p) = .tick s.now := by simp [projEvent, hpc]
        have hghost : updateGhost s w (.proc p) = w := by simp [updateGhost, hpc]
        have hcore : normCore (pureStep P.k s.core p) = normCore s.core :=
          normCore_pureStep_noop P.k s.core p d hpc
        have hstate :
            projState
              { core := pureStep P.k s.core p
                now := s.now
                last := Function.update s.last p s.now }
              (updateGhost s w (.proc p)) =
            { projState s w with now := s.now } := by
          simp [projState, hcore, hghost]
        rw [hev, hstate]
        exact Step.tick (projState s w) s.now (le_refl _) (proj_upper_guard hd hp ht.deadline)
    · exact proj_step_nonDelay hp (fun d h => hdel ⟨d, h⟩) hlower

/-- One-step preservation of all non-noop timed local actions under projection. -/
lemma proj_stepAction {n : ℕ} (s : State n) (w : Fin n → ℝ) (e : Event n) :
    stepAction (projState s w) (projEvent s e) = stepAction s e := by
  cases e with
  | tick _ => rfl
  | proc i =>
    cases hpc : s.core.pc i with
    | rem => simp [stepAction, projEvent, projState, localAction, hpc]
    | poll => cases hx : s.core.x <;> simp [stepAction, projEvent, projState, localAction, hpc, hx]
    | poised => simp [stepAction, projEvent, projState, localAction, hpc]
    | delay d =>
      cases d with
      | zero =>
        by_cases hx : s.core.x = some i <;>
          simp [stepAction, projEvent, projState, localAction, hpc, hx]
      | succ _ => simp [stepAction, projEvent, localAction, hpc]
    | ready => simp [stepAction, projEvent, projState, localAction, hpc]
    | crit => simp [stepAction, projEvent, projState, localAction, hpc]
    | releasing => simp [stepAction, projEvent, projState, localAction, hpc]
    | returning => simp [stepAction, projEvent, projState, localAction, hpc]

/-- One-step preservation of external I/O observations (`req`, `enter`, `exit`, `retRem`). -/
lemma proj_stepVisible {n : ℕ} (s : State n) (w : Fin n → ℝ) (e : Event n) :
    stepVisible (projState s w) (projEvent s e) = stepVisible s e := by
  rw [stepVisible_eq_bind_stepAction, stepVisible_eq_bind_stepAction, proj_stepAction]

/-- Finite reachability lifting with ghost-clock witness. -/
theorem reachable_proj_exists {P : Params} {n : ℕ} {s : State n}
    (hr : Fischer.Reachable P s) :
    ∃ w : Fin n → ℝ, ProjInv P s w ∧ Reachable P (projState s w) := by
  induction hr with
  | init =>
    exact ⟨fun _ => 0, projInv_init P n, by rw [projState_init]; exact .init⟩
  | step hr_prev hstep ih =>
    rcases ih with ⟨w, hp, hrt⟩
    have ht := Fischer.reachable_timingInv hr_prev
    have hd := Fischer.reachable_delayBound hr_prev
    exact ⟨updateGhost _ w _, projInv_step ht hd hp hstep, .step hrt (proj_step ht hd hp hstep)⟩

/-- Finite reachability projection from the counted model to the independent timer-check model,
preserving global time, register value, normalized control state, and critical state pointwise. -/
theorem reachable_project {P : Params} {n : ℕ} {s : State n}
    (hr : Fischer.Reachable P s) :
    ∃ sT : State n, Reachable P sT ∧
      sT.now = s.now ∧
      sT.core = normCore s.core ∧
      (∀ i, sT.core.pc i = .crit ↔ s.core.pc i = .crit) := by
  rcases reachable_proj_exists hr with ⟨w, _, hrt⟩
  refine ⟨projState s w, hrt, rfl, rfl, fun i => ?_⟩
  exact normPC_eq_crit_iff (s.core.pc i)

/-- Recursive ghost-clock trajectory associated with a counted-model infinite execution. -/
def execGhost {P : Params} {n : ℕ} (E : Fischer.Exec P n) : ℕ → (Fin n → ℝ)
  | 0 => fun _ => 0
  | m + 1 => updateGhost (E.state m) (execGhost E m) (E.event m)

lemma execGhost_projInv {P : Params} {n : ℕ} (E : Fischer.Exec P n) (m : ℕ) :
    ProjInv P (E.state m) (execGhost E m) := by
  induction m with
  | zero =>
    change ProjInv P (E.state 0) (fun _ => 0)
    rw [E.init_eq]
    exact projInv_init P n
  | succ m ih =>
    exact projInv_step (E.timingInv m) (E.delayBound m) ih (E.step_valid m)

/-- Projection of any time-divergent execution of the counted model to a time-divergent
execution of the independent timer-check model. -/
def projectExec {P : Params} {n : ℕ} (E : Fischer.Exec P n) : Exec P n where
  state := fun m => projState (E.state m) (execGhost E m)
  event := fun m => projEvent (E.state m) (E.event m)
  init_eq := by
    change projState (E.state 0) (fun _ => 0) = State.init n
    rw [E.init_eq]
    exact projState_init n
  step_valid := fun m =>
    proj_step (E.timingInv m) (E.delayBound m) (execGhost_projInv E m) (E.step_valid m)
  time_diverges := fun T => E.time_diverges T

@[simp] lemma projectExec_now {P : Params} {n : ℕ} (E : Fischer.Exec P n) (m : ℕ) :
    ((projectExec E).state m).now = (E.state m).now := rfl

@[simp] lemma projectExec_core {P : Params} {n : ℕ} (E : Fischer.Exec P n) (m : ℕ) :
    ((projectExec E).state m).core = normCore (E.state m).core := rfl

@[simp] lemma projectExec_x {P : Params} {n : ℕ} (E : Fischer.Exec P n) (m : ℕ) :
    ((projectExec E).state m).core.x = (E.state m).core.x := rfl

lemma projectExec_crit {P : Params} {n : ℕ} (E : Fischer.Exec P n) (m : ℕ) (i : Fin n) :
    ((projectExec E).state m).core.pc i = .crit ↔ (E.state m).core.pc i = .crit := by
  exact normPC_eq_crit_iff ((E.state m).core.pc i)

lemma projectExec_stepAction {P : Params} {n : ℕ} (E : Fischer.Exec P n) (m : ℕ) :
    stepAction ((projectExec E).state m) ((projectExec E).event m) =
    stepAction (E.state m) (E.event m) :=
  proj_stepAction (E.state m) (execGhost E m) (E.event m)

lemma projectExec_stepVisible {P : Params} {n : ℕ} (E : Fischer.Exec P n) (m : ℕ) :
    stepVisible ((projectExec E).state m) ((projectExec E).event m) =
    stepVisible (E.state m) (E.event m) :=
  proj_stepVisible (E.state m) (execGhost E m) (E.event m)

theorem projectExec_actionPrefix {P : Params} {n : ℕ} (E : Fischer.Exec P n) (N : ℕ) :
    actionPrefix (projectExec E).state (projectExec E).event N =
    actionPrefix E.state E.event N :=
  congrArg (fun f => (List.range N).filterMap f) (funext (projectExec_stepAction E))

theorem projectExec_visiblePrefix {P : Params} {n : ℕ} (E : Fischer.Exec P n) (N : ℕ) :
    visiblePrefix (projectExec E).state (projectExec E).event N =
    visiblePrefix E.state E.event N :=
  congrArg (fun f => (List.range N).filterMap f) (funext (projectExec_stepVisible E))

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

end CountedToTimedProjection

section NegativeControl

/-- Transfer of the tight non-strict boundary counterexample (`k * a = b`) from the
counted model to the independent timer-check model through `reachable_project`. -/
theorem two_process_boundary_counterexample {P : Params}
    (hEq : (P.k : ℝ) * P.a = P.b) :
    ∃ s : State 2, Reachable P s ∧
      s.core.pc 0 = .crit ∧ s.core.pc 1 = .crit := by
  obtain ⟨s, hr, h0, h1⟩ := Fischer.two_process_boundary_counterexample hEq
  obtain ⟨sT, hrt, _, _, hcrit⟩ := reachable_project hr
  exact ⟨sT, hrt, (hcrit 0).mpr h0, (hcrit 1).mpr h1⟩

end NegativeControl

end DistributedAlgorithms.SharedMemory.FischerTimedCheck

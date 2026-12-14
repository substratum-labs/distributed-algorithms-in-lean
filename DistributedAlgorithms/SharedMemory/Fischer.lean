import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace DistributedAlgorithms.SharedMemory.Fischer

/-!
# Fischer's Timed Mutual Exclusion Protocol

An original Lean 4 / Mathlib formalization of Fischer's timed mutual exclusion
algorithm for `n` processes sharing one atomic multiwriter register of type
`Option (Fin n)`, using real monotone time, uniform step bounds `0 < a ≤ b`
on controlled protocol regions (trying and exit), and an integer delay `k > 0`.

Key results proved in this module:
- **Timing, provenance, and delay invariants** for all reachable states.
- **Safety and ownership** (`b < k * a`): mutual exclusion, uniqueness of
  protected owners (`ready`, `crit`, `releasing`), and register freezing from
  successful test through entry and release until explicit `clear`.
- **Progress** in any time-divergent infinite execution (`Exec`):
  - Next-step service derived directly from time divergence and local upper bounds.
  - Explicit bounds on a releasing process: register clear within `b` and
    return to remainder within `2 * b`.
  - Explicit schedule-independent trying-to-critical bounds:
    - `(k + 2) * b` when the register is occupied and no process is releasing;
    - `(k + 4) * b` from polling when no process is releasing;
    - `(k + 5) * b` from trying entry (`poll`) with no process in critical;
    - `(2 * k + 4) * b` from any trying state (including a stale post-write delay)
      with no process in critical.
- **Non-strict boundary negative control**: whenever `k * a ≤ b` (in particular
  at the tight boundary `k * a = b`) and `2 ≤ n`, mutual exclusion is violated
  in a reachable state.
-/

section Model

/-- Timing and delay parameters for Fischer's algorithm.
The safety condition `b < k * a` is intentionally kept as a theorem hypothesis
so the same transition system supports both safety proofs and the non-strict
boundary counterexample. -/
structure Params where
  a : ℝ
  b : ℝ
  k : ℕ
  ha : 0 < a
  hab : a ≤ b
  hk : 0 < k

lemma Params.b_pos (P : Params) : 0 < P.b :=
  lt_of_lt_of_le P.ha P.hab

lemma Params.k_sub_one_add_one (P : Params) : P.k - 1 + 1 = P.k := by
  have := P.hk
  omega

lemma Params.one_le_k_real (P : Params) : (1 : ℝ) ≤ (P.k : ℝ) := by
  exact_mod_cast P.hk

/-- Local program counter of a process.
`delay d` denotes the post-write delay with `d` no-op steps remaining before
executing the ownership test (`delay 0` performs the `k`-th step after write). -/
inductive PC where
  | rem
  | poll
  | poised
  | delay (d : ℕ)
  | ready
  | crit
  | releasing
  | returning
  deriving DecidableEq, Repr

/-- Controlled regions (trying and exit), subject to `[a, b]` step bounds.
Remainder (`rem`) and critical (`crit`) are user-controlled and unbounded. -/
@[simp] def PC.isControlled : PC → Prop
  | .rem => False
  | .poll => True
  | .poised => True
  | .delay _ => True
  | .ready => True
  | .crit => False
  | .releasing => True
  | .returning => True

/-- Authenticated owner phases protected by the safety invariant. -/
@[simp] def PC.isProtected : PC → Prop
  | .rem => False
  | .poll => False
  | .poised => False
  | .delay _ => False
  | .ready => True
  | .crit => True
  | .releasing => True
  | .returning => False

/-- Trying region phases (between user request and critical entry). -/
@[simp] def PC.isTrying : PC → Prop
  | .rem => False
  | .poll => True
  | .poised => True
  | .delay _ => True
  | .ready => True
  | .crit => False
  | .releasing => False
  | .returning => False

/-- Phases in which a process can be the current value stored in `x`. -/
@[simp] def PC.canOwn : PC → Prop
  | .rem => False
  | .poll => False
  | .poised => False
  | .delay _ => True
  | .ready => True
  | .crit => True
  | .releasing => True
  | .returning => False

/-- Explicit classification of every local transition, including failed polls
and failed ownership tests. -/
inductive LocalAction where
  | req
  | pollEmpty
  | pollBusy
  | write
  | noop
  | testOk
  | testFail
  | enter
  | exit
  | clear
  | retRem
  deriving DecidableEq, Repr

/-- Untimed protocol state: shared atomic register `x` and per-process PCs. -/
structure CoreState (n : ℕ) where
  x : Option (Fin n)
  pc : Fin n → PC

/-- Initial untimed state: empty register and all processes in remainder. -/
def CoreState.init (n : ℕ) : CoreState n where
  x := none
  pc := fun _ => .rem

/-- The unique local action enabled for process `i` in untimed state `c`. -/
def localAction {n : ℕ} (c : CoreState n) (i : Fin n) : LocalAction :=
  match c.pc i with
  | .rem => .req
  | .poll =>
      match c.x with
      | none => .pollEmpty
      | some _ => .pollBusy
  | .poised => .write
  | .delay (_ + 1) => .noop
  | .delay 0 => if c.x = some i then .testOk else .testFail
  | .ready => .enter
  | .crit => .exit
  | .releasing => .clear
  | .returning => .retRem

/-- Deterministic pure per-process transition function. -/
def pureStep {n : ℕ} (k : ℕ) (c : CoreState n) (i : Fin n) : CoreState n :=
  match c.pc i with
  | .rem => { c with pc := Function.update c.pc i .poll }
  | .poll =>
      match c.x with
      | none => { c with pc := Function.update c.pc i .poised }
      | some _ => c
  | .poised => { x := some i, pc := Function.update c.pc i (.delay (k - 1)) }
  | .delay (d + 1) => { c with pc := Function.update c.pc i (.delay d) }
  | .delay 0 =>
      if c.x = some i then
        { c with pc := Function.update c.pc i .ready }
      else
        { c with pc := Function.update c.pc i .poll }
  | .ready => { c with pc := Function.update c.pc i .crit }
  | .crit => { c with pc := Function.update c.pc i .releasing }
  | .releasing => { x := none, pc := Function.update c.pc i .returning }
  | .returning => { c with pc := Function.update c.pc i .rem }

/-- Full timed state: pure state, global monotone clock `now`, and per-process
timestamp `last i` of the most recent local transition by process `i`. -/
structure State (n : ℕ) where
  core : CoreState n
  now : ℝ
  last : Fin n → ℝ

@[simp] def State.x {n : ℕ} (s : State n) : Option (Fin n) := s.core.x
@[simp] def State.pc {n : ℕ} (s : State n) : Fin n → PC := s.core.pc

/-- Initial timed state at time `0`. -/
def State.init (n : ℕ) : State n where
  core := CoreState.init n
  now := 0
  last := fun _ => 0

/-- Events of the timed transition system. Same-time local events are ordered
explicitly as sequential `.proc` steps with no intervening `.tick`. -/
inductive Event (n : ℕ) where
  | tick (t : ℝ)
  | proc (i : Fin n)

/-- Timed transition relation.
Lower bound `a` guards local steps from controlled regions; upper bound `b`
independently prevents time passage past any pending controlled deadline. -/
inductive Step (P : Params) {n : ℕ} : State n → Event n → State n → Prop where
  | tick (s : State n) (t : ℝ)
      (hmono : s.now ≤ t)
      (hupper : ∀ j, (s.core.pc j).isControlled → t ≤ s.last j + P.b) :
      Step P s (.tick t) { s with now := t }
  | proc (s : State n) (i : Fin n)
      (hlower : (s.core.pc i).isControlled → s.last i + P.a ≤ s.now) :
      Step P s (.proc i)
        { core := pureStep P.k s.core i
          now := s.now
          last := Function.update s.last i s.now }

/-- Finite-run reachability from `State.init n`. -/
inductive Reachable (P : Params) {n : ℕ} : State n → Prop where
  | init : Reachable P (State.init n)
  | step {s s' : State n} {e : Event n} :
      Reachable P s → Step P s e s' → Reachable P s'

/-- Multi-step reachability between states. -/
inductive Steps (P : Params) {n : ℕ} : State n → State n → Prop where
  | refl (s : State n) : Steps P s s
  | tail {s₁ s₂ s₃ : State n} {e : Event n} :
      Steps P s₁ s₂ → Step P s₂ e s₃ → Steps P s₁ s₃

lemma Steps.trans {P : Params} {n : ℕ} {s₁ s₂ s₃ : State n}
    (h₁ : Steps P s₁ s₂) (h₂ : Steps P s₂ s₃) : Steps P s₁ s₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact .tail ih hstep

lemma Reachable.of_steps {P : Params} {n : ℕ} {s s' : State n}
    (hr : Reachable P s) (hs : Steps P s s') : Reachable P s' := by
  induction hs with
  | refl => exact hr
  | tail _ hstep ih => exact .step ih hstep

end Model

section BasicLemmas

private lemma update_self' {n : ℕ} {α : Type*} (f : Fin n → α) (i : Fin n) (v : α) :
    Function.update f i v i = v := by
  simp [Function.update]

private lemma update_ne' {n : ℕ} {α : Type*} (f : Fin n → α) (i j : Fin n) (v : α)
    (h : j ≠ i) : Function.update f i v j = f j := by
  simp [Function.update, h]

lemma pureStep_pc_ne {n : ℕ} (k : ℕ) (c : CoreState n) (p i : Fin n) (h : i ≠ p) :
    (pureStep k c p).pc i = c.pc i := by
  unfold pureStep
  cases c.pc p with
  | rem => simp [h]
  | poll =>
    cases c.x with
    | none => simp [h]
    | some _ => rfl
  | poised => simp [h]
  | delay d =>
    cases d with
    | zero =>
      by_cases hx : c.x = some p
      · simp [hx, h]
      · simp [hx, h]
    | succ d => simp [h]
  | ready => simp [h]
  | crit => simp [h]
  | releasing => simp [h]
  | returning => simp [h]

lemma pureStep_pollBusy {n : ℕ} (k : ℕ) (c : CoreState n) (i q : Fin n)
    (hpc : c.pc i = .poll) (hx : c.x = some q) :
    localAction c i = .pollBusy ∧ pureStep k c i = c := by
  simp [localAction, pureStep, hpc, hx]

lemma pureStep_testFail {n : ℕ} (k : ℕ) (c : CoreState n) (i : Fin n)
    (hpc : c.pc i = .delay 0) (hx : c.x ≠ some i) :
    localAction c i = .testFail ∧
    (pureStep k c i).pc i = .poll ∧
    (pureStep k c i).x = c.x := by
  simp [localAction, pureStep, hpc, hx]

lemma step_proc_inv {P : Params} {n : ℕ} {s s' : State n} {i : Fin n}
    (h : Step P s (.proc i) s') :
    ((s.core.pc i).isControlled → s.last i + P.a ≤ s.now) ∧
    s' = { core := pureStep P.k s.core i
           now := s.now
           last := Function.update s.last i s.now } := by
  cases h with
  | proc _ hlower => exact ⟨hlower, rfl⟩

lemma step_tick_inv {P : Params} {n : ℕ} {s s' : State n} {t : ℝ}
    (h : Step P s (.tick t) s') :
    s.now ≤ t ∧
    (∀ j, (s.core.pc j).isControlled → t ≤ s.last j + P.b) ∧
    s' = { s with now := t } := by
  cases h with
  | tick _ hmono hupper => exact ⟨hmono, hupper, rfl⟩

lemma step_now_le {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (h : Step P s e s') : s.now ≤ s'.now := by
  cases h with
  | tick _ hmono _ => exact hmono
  | proc _ _ => exact le_refl _

lemma step_other_unchanged {P : Params} {n : ℕ} {s s' : State n} {e : Event n} {i : Fin n}
    (h : Step P s e s') (hne : e ≠ .proc i) :
    s'.core.pc i = s.core.pc i ∧ s'.last i = s.last i := by
  cases h with
  | tick _ _ _ => exact ⟨rfl, rfl⟩
  | proc p _ =>
    have hip : i ≠ p := fun hEq => hne (by subst hEq; rfl)
    exact ⟨pureStep_pc_ne P.k s.core p i hip, update_ne' s.last p i s.now hip⟩

private lemma exists_first_below {Q : ℕ → Prop} {M : ℕ}
    (hex : ∃ r, r < M ∧ Q r) :
    ∃ r, r < M ∧ Q r ∧ ∀ u, u < r → ¬ Q u := by
  induction M with
  | zero =>
    rcases hex with ⟨r, hr, _⟩
    omega
  | succ M ih =>
    by_cases h : ∃ r, r < M ∧ Q r
    · rcases ih h with ⟨r, hrM, hQr, hmin⟩
      exact ⟨r, Nat.lt_succ_of_lt hrM, hQr, hmin⟩
    · rcases hex with ⟨r, hr, hQr⟩
      have hrEq : r = M := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact absurd ⟨r, hlt, hQr⟩ h
        · exact heq
      subst hrEq
      exact ⟨r, Nat.lt_succ_self r, hQr, fun u hu hQu => h ⟨u, hu, hQu⟩⟩

private lemma exists_last_below {Q : ℕ → Prop} {M : ℕ}
    (hex : ∃ r, r < M ∧ Q r) :
    ∃ r, r < M ∧ Q r ∧ ∀ u, r < u → u < M → ¬ Q u := by
  induction M with
  | zero =>
    rcases hex with ⟨r, hr, _⟩
    omega
  | succ M ih =>
    by_cases hM : Q M
    · exact ⟨M, Nat.lt_succ_self M, hM, fun u hu1 hu2 => by omega⟩
    · rcases hex with ⟨r, hr, hQr⟩
      have hr' : r < M := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact hlt
        · exact absurd hQr hM
      rcases ih ⟨r, hr', hQr⟩ with ⟨r', hr'M, hQr', hlast⟩
      refine ⟨r', Nat.lt_succ_of_lt hr'M, hQr', fun u hu1 hu2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu2 with hlt | rfl
      · exact hlast u hu1 hlt
      · exact hM

end BasicLemmas

section InvariantsAndSafety

/-- Basic timing invariant holding for all reachable states (independent of `b < k * a`). -/
structure TimingInv (P : Params) {n : ℕ} (s : State n) : Prop where
  last_le_now : ∀ i, s.last i ≤ s.now
  deadline : ∀ i, (s.core.pc i).isControlled → s.now ≤ s.last i + P.b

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
        simp
        linarith [P.b_pos]
      · rw [pureStep_pc_ne P.k s.core p i hip] at hi
        simp [hip]
        exact ht.deadline i hi

theorem reachable_timingInv {P : Params} {n : ℕ} {s : State n}
    (hr : Reachable P s) : TimingInv P s := by
  induction hr with
  | init => exact timingInv_init P n
  | step _ hstep ih => exact timingInv_step ih hstep

lemma step_proc_bounds {P : Params} {n : ℕ} {s s' : State n} {i : Fin n}
    (ht : TimingInv P s) (hstep : Step P s (.proc i) s')
    (hctrl : (s.core.pc i).isControlled) :
    s.last i + P.a ≤ s.now ∧ s.now ≤ s.last i + P.b := by
  obtain ⟨hlower, _⟩ := step_proc_inv hstep
  exact ⟨hlower hctrl, ht.deadline i hctrl⟩

/-- Register provenance: whenever `x = some i`, process `i` is in one of the
post-write/ownership phases (`delay _`, `ready`, `crit`, `releasing`). -/
def OwnerProvenance {n : ℕ} (s : State n) : Prop :=
  ∀ i, s.core.x = some i → (s.core.pc i).canOwn

lemma ownerProvenance_init (n : ℕ) : OwnerProvenance (State.init n) := by
  intro i hx
  simp [State.init, CoreState.init] at hx

lemma ownerProvenance_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (hp : OwnerProvenance s) (hstep : Step P s e s') : OwnerProvenance s' := by
  cases hstep with
  | tick _ _ _ => exact hp
  | proc p _ =>
    intro i hx
    cases hpc : s.core.pc p with
    | rem =>
      simp [pureStep, hpc] at hx
      have hip : i ≠ p := by
        intro hEq; subst hEq
        have := hp i hx; simp [hpc] at this
      simpa [pureStep, hpc, update_ne', hip] using hp i hx
    | poll =>
      cases hx0 : s.core.x with
      | none => simp [pureStep, hpc, hx0] at hx
      | some q =>
        simp [pureStep, hpc, hx0] at hx ⊢
        have := hp i (by simp [hx0, hx])
        exact this
    | poised =>
      simp [pureStep, hpc] at hx
      subst hx
      simp [pureStep, hpc]
    | delay d =>
      cases d with
      | zero =>
        by_cases hxp : s.core.x = some p
        · simp [pureStep, hpc, hxp] at hx ⊢
          subst hx
          simp
        · simp [pureStep, hpc, hxp] at hx ⊢
          have hip : i ≠ p := by
            intro hEq; subst hEq; exact hxp hx
          simpa [update_ne', hip] using hp i hx
      | succ d =>
        simp [pureStep, hpc] at hx ⊢
        by_cases hip : i = p
        · subst hip; simp
        · simpa [update_ne', hip] using hp i hx
    | ready =>
      simp [pureStep, hpc] at hx ⊢
      by_cases hip : i = p
      · subst hip; simp
      · simpa [update_ne', hip] using hp i hx
    | crit =>
      simp [pureStep, hpc] at hx ⊢
      by_cases hip : i = p
      · subst hip; simp
      · simpa [update_ne', hip] using hp i hx
    | releasing =>
      simp [pureStep, hpc] at hx
    | returning =>
      simp [pureStep, hpc] at hx
      have hip : i ≠ p := by
        intro hEq; subst hEq
        have := hp i hx; simp [hpc] at this
      simpa [pureStep, hpc, update_ne', hip] using hp i hx

theorem reachable_ownerProvenance {P : Params} {n : ℕ} {s : State n}
    (hr : Reachable P s) : OwnerProvenance s := by
  induction hr with
  | init => exact ownerProvenance_init n
  | step _ hstep ih => exact ownerProvenance_step ih hstep

/-- Every post-write delay counter is bounded above by `k - 1`. -/
def DelayBound (P : Params) {n : ℕ} (s : State n) : Prop :=
  ∀ i d, s.core.pc i = .delay d → d ≤ P.k - 1

lemma delayBound_init (P : Params) (n : ℕ) : DelayBound P (State.init n) := by
  intro i d h
  simp [State.init, CoreState.init] at h

lemma delayBound_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (hd : DelayBound P s) (hstep : Step P s e s') : DelayBound P s' := by
  cases hstep with
  | tick _ _ _ => exact hd
  | proc p _ =>
    intro i d hi
    by_cases hip : i = p
    · subst hip
      cases hpc : s.core.pc i with
      | rem => simp [pureStep, hpc] at hi
      | poll =>
        cases hx0 : s.core.x with
        | none => simp [pureStep, hpc, hx0] at hi
        | some _ => simp [pureStep, hpc, hx0] at hi
      | poised =>
        simp [pureStep, hpc] at hi
        omega
      | delay d0 =>
        cases d0 with
        | zero =>
          by_cases hxp : s.core.x = some i <;> simp [pureStep, hpc, hxp] at hi
        | succ d0 =>
          simp [pureStep, hpc] at hi
          have hle := hd i (d0 + 1) hpc
          omega
      | ready => simp [pureStep, hpc] at hi
      | crit => simp [pureStep, hpc] at hi
      | releasing => simp [pureStep, hpc] at hi
      | returning => simp [pureStep, hpc] at hi
    · rw [pureStep_pc_ne P.k s.core p i hip] at hi
      exact hd i d hi

theorem reachable_delayBound {P : Params} {n : ℕ} {s : State n}
    (hr : Reachable P s) : DelayBound P s := by
  induction hr with
  | init => exact delayBound_init P n
  | step _ hstep ih => exact delayBound_step ih hstep

/-- Main safety and ownership invariant (under `b < k * a`):
1. If `x = some i` and `i` is in `delay d` (so `d + 1` steps remain before its
   ownership test completes), every poised writer `j` has deadline strictly
   earlier than `last i + (d + 1) * a`.
2. Every protected process (`ready`, `crit`, `releasing`) owns `x`.
3. Whenever a protected process exists, no process is poised to write. -/
structure SafetyInv (P : Params) {n : ℕ} (s : State n) : Prop where
  delay_guard :
    ∀ i d, s.core.x = some i → s.core.pc i = .delay d →
      ∀ j, s.core.pc j = .poised →
        s.last j + P.b < s.last i + ((d + 1 : ℕ) : ℝ) * P.a
  owner_x : ∀ i, (s.core.pc i).isProtected → s.core.x = some i
  owner_no_poised : ∀ i, (s.core.pc i).isProtected → ∀ j, s.core.pc j ≠ .poised

lemma safetyInv_init (P : Params) (n : ℕ) : SafetyInv P (State.init n) where
  delay_guard := fun _ _ hx _ _ _ => by simp [State.init, CoreState.init] at hx
  owner_x := fun _ h => by simp [State.init, CoreState.init] at h
  owner_no_poised := fun _ h => by simp [State.init, CoreState.init] at h

lemma safetyInv_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n}
    (hSafe : P.b < (P.k : ℝ) * P.a)
    (ht : TimingInv P s) (hs : SafetyInv P s)
    (hstep : Step P s e s') : SafetyInv P s' := by
  cases hstep with
  | tick _ _ _ => exact ⟨hs.delay_guard, hs.owner_x, hs.owner_no_poised⟩
  | proc p hlower =>
    cases hpc : s.core.pc p with
    | rem =>
      refine ⟨?_, ?_, ?_⟩
      · intro i d hx hi j hj
        simp [pureStep, hpc] at hx hi hj ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip, hjp] at hi hj ⊢
        simpa using hs.delay_guard i d hx hi j hj
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        exact hs.owner_x i hi
      · intro i hi j hj
        simp [pureStep, hpc] at hi hj
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip] at hi
        simp [hjp] at hj
        exact hs.owner_no_poised i hi j hj
    | poll =>
      cases hx0 : s.core.x with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro i d hx _ _ _
          simp [pureStep, hpc, hx0] at hx
        · intro i hi
          simp [pureStep, hpc, hx0] at hi
          have hip : i ≠ p := by intro h; subst h; simp at hi
          simp [hip] at hi
          have := hs.owner_x i hi
          simp [hx0] at this
        · intro i hi _ _
          simp [pureStep, hpc, hx0] at hi
          have hip : i ≠ p := by intro h; subst h; simp at hi
          simp [hip] at hi
          have := hs.owner_x i hi
          simp [hx0] at this
      | some q =>
        refine ⟨?_, ?_, ?_⟩
        · intro i d hx hi j hj
          simp [pureStep, hpc, hx0] at hx hi hj ⊢
          have hip : i ≠ p := by intro h; subst h; simp [hpc] at hi
          have hjp : j ≠ p := by intro h; subst h; simp [hpc] at hj
          simp [hip, hjp]
          simpa using hs.delay_guard i d (by simp [hx0, hx]) hi j hj
        · intro i hi
          simp [pureStep, hpc, hx0] at hi ⊢
          have := hs.owner_x i hi
          simpa [hx0] using this
        · intro i hi j hj
          simp [pureStep, hpc, hx0] at hi hj
          exact hs.owner_no_poised i hi j hj
    | poised =>
      have hno_prot : ∀ i, ¬ (s.core.pc i).isProtected := fun i hi =>
        hs.owner_no_poised i hi p hpc
      refine ⟨?_, ?_, ?_⟩
      · intro i d hx hi j hj
        simp [pureStep, hpc] at hx hi hj ⊢
        subst hx
        simp at hi ⊢
        subst hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hjp] at hj ⊢
        have hk : ((P.k - 1 : ℕ) : ℝ) + 1 = P.k := by
          exact_mod_cast P.k_sub_one_add_one
        rw [hk]
        have hlj : s.last j ≤ s.now := ht.last_le_now j
        linarith
      · intro i hi
        simp [pureStep, hpc] at hi
        by_cases hip : i = p
        · subst hip; simp at hi
        · simp [hip] at hi; exact absurd hi (hno_prot i)
      · intro i hi _ _
        simp [pureStep, hpc] at hi
        by_cases hip : i = p
        · subst hip; simp at hi
        · simp [hip] at hi; exact absurd hi (hno_prot i)
    | delay d0 =>
      cases d0 with
      | zero =>
        have hlow : s.last p + P.a ≤ s.now := hlower (by simp [hpc])
        by_cases hxp : s.core.x = some p
        · have hno_poised : ∀ j, s.core.pc j ≠ .poised := by
            intro j hj
            have hdl : s.now ≤ s.last j + P.b := ht.deadline j (by simp [hj])
            have hdg := hs.delay_guard p 0 hxp hpc j hj
            have hcast : ((0 + 1 : ℕ) : ℝ) * P.a = P.a := by norm_num
            linarith
          refine ⟨?_, ?_, ?_⟩
          · intro i d hx hi _ _
            simp [pureStep, hpc, hxp] at hx hi
            subst hx
            simp at hi
          · intro i hi
            simp [pureStep, hpc, hxp] at hi ⊢
            by_cases hip : i = p
            · subst hip; rfl
            · simp [hip] at hi
              have := hs.owner_x i hi
              rw [hxp] at this
              exact Option.some.inj this
          · intro i _ j hj
            simp [pureStep, hpc, hxp] at hj
            by_cases hjp : j = p
            · subst hjp; simp at hj
            · simp [hjp] at hj
              exact hno_poised j hj
        · refine ⟨?_, ?_, ?_⟩
          · intro i d hx hi j hj
            simp [pureStep, hpc, hxp] at hx hi hj ⊢
            have hip : i ≠ p := by intro h; subst h; simp at hi
            have hjp : j ≠ p := by intro h; subst h; simp at hj
            simp [hip, hjp] at hi hj ⊢
            simpa using hs.delay_guard i d hx hi j hj
          · intro i hi
            simp [pureStep, hpc, hxp] at hi ⊢
            have hip : i ≠ p := by intro h; subst h; simp at hi
            simp [hip] at hi
            exact hs.owner_x i hi
          · intro i hi j hj
            simp [pureStep, hpc, hxp] at hi hj
            have hip : i ≠ p := by intro h; subst h; simp at hi
            have hjp : j ≠ p := by intro h; subst h; simp at hj
            simp [hip] at hi
            simp [hjp] at hj
            exact hs.owner_no_poised i hi j hj
      | succ d0 =>
        have hlow : s.last p + P.a ≤ s.now := hlower (by simp [hpc])
        refine ⟨?_, ?_, ?_⟩
        · intro i d hx hi j hj
          simp [pureStep, hpc] at hx hi hj ⊢
          have hjp : j ≠ p := by intro h; subst h; simp at hj
          simp [hjp] at hj ⊢
          by_cases hip : i = p
          · subst hip
            simp at hi ⊢
            subst hi
            have hprev := hs.delay_guard i (d0 + 1) hx hpc j hj
            push_cast at hprev
            linarith
          · simp [hip] at hi ⊢
            simpa using hs.delay_guard i d hx hi j hj
        · intro i hi
          simp [pureStep, hpc] at hi ⊢
          have hip : i ≠ p := by intro h; subst h; simp at hi
          simp [hip] at hi
          exact hs.owner_x i hi
        · intro i hi j hj
          simp [pureStep, hpc] at hi hj
          have hip : i ≠ p := by intro h; subst h; simp at hi
          have hjp : j ≠ p := by intro h; subst h; simp at hj
          simp [hip] at hi
          simp [hjp] at hj
          exact hs.owner_no_poised i hi j hj
    | ready =>
      have hp_prot : (s.core.pc p).isProtected := by simp [hpc]
      refine ⟨?_, ?_, ?_⟩
      · intro i d hx hi _ _
        simp [pureStep, hpc] at hx hi
        have hxp : s.core.x = some p := hs.owner_x p hp_prot
        rw [hxp] at hx
        have hip : i = p := Option.some.inj hx.symm
        subst hip
        simp at hi
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        by_cases hip : i = p
        · subst hip; exact hs.owner_x i hp_prot
        · simp [hip] at hi; exact hs.owner_x i hi
      · intro i _ j hj
        simp [pureStep, hpc] at hj
        by_cases hjp : j = p
        · subst hjp; simp at hj
        · simp [hjp] at hj; exact hs.owner_no_poised p hp_prot j hj
    | crit =>
      have hp_prot : (s.core.pc p).isProtected := by simp [hpc]
      refine ⟨?_, ?_, ?_⟩
      · intro i d hx hi _ _
        simp [pureStep, hpc] at hx hi
        have hxp : s.core.x = some p := hs.owner_x p hp_prot
        rw [hxp] at hx
        have hip : i = p := Option.some.inj hx.symm
        subst hip
        simp at hi
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        by_cases hip : i = p
        · subst hip; exact hs.owner_x i hp_prot
        · simp [hip] at hi; exact hs.owner_x i hi
      · intro i _ j hj
        simp [pureStep, hpc] at hj
        by_cases hjp : j = p
        · subst hjp; simp at hj
        · simp [hjp] at hj; exact hs.owner_no_poised p hp_prot j hj
    | releasing =>
      have hp_prot : (s.core.pc p).isProtected := by simp [hpc]
      have huniq : ∀ i, (s.core.pc i).isProtected → i = p := by
        intro i hi
        have h1 := hs.owner_x i hi
        have h2 := hs.owner_x p hp_prot
        rw [h1] at h2
        exact Option.some.inj h2
      refine ⟨?_, ?_, ?_⟩
      · intro i d hx _ _ _
        simp [pureStep, hpc] at hx
      · intro i hi
        simp [pureStep, hpc] at hi
        by_cases hip : i = p
        · subst hip; simp at hi
        · simp [hip] at hi; exact absurd (huniq i hi) hip
      · intro i hi _ _
        simp [pureStep, hpc] at hi
        by_cases hip : i = p
        · subst hip; simp at hi
        · simp [hip] at hi; exact absurd (huniq i hi) hip
    | returning =>
      refine ⟨?_, ?_, ?_⟩
      · intro i d hx hi j hj
        simp [pureStep, hpc] at hx hi hj ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip, hjp] at hi hj ⊢
        simpa using hs.delay_guard i d hx hi j hj
      · intro i hi
        simp [pureStep, hpc] at hi ⊢
        have hip : i ≠ p := by intro h; subst h; simp at hi
        simp [hip] at hi
        exact hs.owner_x i hi
      · intro i hi j hj
        simp [pureStep, hpc] at hi hj
        have hip : i ≠ p := by intro h; subst h; simp at hi
        have hjp : j ≠ p := by intro h; subst h; simp at hj
        simp [hip] at hi
        simp [hjp] at hj
        exact hs.owner_no_poised i hi j hj

theorem reachable_safetyInv {P : Params} {n : ℕ} {s : State n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s) : SafetyInv P s := by
  induction hr with
  | init => exact safetyInv_init P n
  | step hr_prev hstep ih =>
    exact safetyInv_step hSafe (reachable_timingInv hr_prev) ih hstep

/-- At most one process can be in any protected phase (`ready`, `crit`, `releasing`). -/
theorem protected_unique {P : Params} {n : ℕ} {s : State n} {i j : Fin n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s)
    (hi : (s.core.pc i).isProtected) (hj : (s.core.pc j).isProtected) : i = j := by
  have hs := reachable_safetyInv hSafe hr
  have h1 : s.core.x = some i := hs.owner_x i hi
  have h2 : s.core.x = some j := hs.owner_x j hj
  rw [h1] at h2
  exact Option.some.inj h2

/-- Mutual exclusion for finite runs of arbitrary length and arbitrary `n`. -/
theorem mutual_exclusion {P : Params} {n : ℕ} {s : State n} {i j : Fin n}
    (hSafe : P.b < (P.k : ℝ) * P.a) (hr : Reachable P s)
    (hi : s.core.pc i = .crit) (hj : s.core.pc j = .crit) : i = j :=
  protected_unique hSafe hr (by simp [hi]) (by simp [hj])

/-- Single-step register ownership freeze: while `i` is protected (`ready`,
`crit`, `releasing`), the register remains frozen at `some i` and no process is
poised to write until `i` itself executes `clear`. -/
theorem ownership_step {P : Params} {n : ℕ} {s s' : State n} {e : Event n} {i : Fin n}
    (hs : SafetyInv P s) (hi : (s.core.pc i).isProtected) (hstep : Step P s e s') :
    (e = .proc i ∧ s.core.pc i = .releasing ∧ s'.core.pc i = .returning ∧ s'.core.x = none) ∨
    (s'.core.x = some i ∧ (s'.core.pc i).isProtected ∧ ∀ j, s'.core.pc j ≠ .poised) := by
  have hxi : s.core.x = some i := hs.owner_x i hi
  have hnp : ∀ j, s.core.pc j ≠ .poised := hs.owner_no_poised i hi
  cases hstep with
  | tick _ _ _ =>
    right
    exact ⟨hxi, hi, hnp⟩
  | proc p _ =>
    by_cases hpi : p = i
    · subst hpi
      cases hpc : s.core.pc p with
      | rem => simp [hpc] at hi
      | poll => simp [hpc] at hi
      | poised => simp [hpc] at hi
      | delay _ => simp [hpc] at hi
      | ready =>
        right
        refine ⟨by simp [pureStep, hpc, hxi], by simp [pureStep, hpc], ?_⟩
        intro j hj
        by_cases hjp : j = p
        · subst hjp; simp [pureStep, hpc] at hj
        · simp [pureStep, hpc, hjp] at hj; exact hnp j hj
      | crit =>
        right
        refine ⟨by simp [pureStep, hpc, hxi], by simp [pureStep, hpc], ?_⟩
        intro j hj
        by_cases hjp : j = p
        · subst hjp; simp [pureStep, hpc] at hj
        · simp [pureStep, hpc, hjp] at hj; exact hnp j hj
      | releasing =>
        left
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp [pureStep, hpc]
        · simp [pureStep, hpc]
      | returning => simp [hpc] at hi
    · right
      have hip : i ≠ p := Ne.symm hpi
      have hp_not_poised : s.core.pc p ≠ .poised := hnp p
      have hp_not_rel : s.core.pc p ≠ .releasing := by
        intro hrel
        have hxp : s.core.x = some p := hs.owner_x p (by simp [hrel])
        rw [hxi] at hxp
        exact hpi (Option.some.inj hxp.symm)
      have hx' : (pureStep P.k s.core p).x = some i := by
        cases hpc : s.core.pc p with
        | rem => simp [pureStep, hpc, hxi]
        | poll => simp [pureStep, hpc, hxi]
        | poised => exact absurd hpc hp_not_poised
        | delay d =>
          cases d with
          | zero =>
            simp [pureStep, hpc, hxi, hip]
          | succ d => simp [pureStep, hpc, hxi]
        | ready => simp [pureStep, hpc, hxi]
        | crit => simp [pureStep, hpc, hxi]
        | releasing => exact absurd hpc hp_not_rel
        | returning => simp [pureStep, hpc, hxi]
      have hi' : ((pureStep P.k s.core p).pc i).isProtected := by
        rw [pureStep_pc_ne P.k s.core p i hip]
        exact hi
      have hnp' : ∀ j, (pureStep P.k s.core p).pc j ≠ .poised := by
        intro j hj
        by_cases hjp : j = p
        · subst hjp
          cases hpc : s.core.pc j with
          | rem => simp [pureStep, hpc] at hj
          | poll =>
            simp [pureStep, hpc, hxi] at hj
          | poised => exact hp_not_poised hpc
          | delay d =>
            cases d with
            | zero =>
              by_cases hxj : s.core.x = some j <;> simp [pureStep, hpc, hxj] at hj
            | succ d => simp [pureStep, hpc] at hj
          | ready => simp [pureStep, hpc] at hj
          | crit => simp [pureStep, hpc] at hj
          | releasing => exact hp_not_rel hpc
          | returning => simp [pureStep, hpc] at hj
        · rw [pureStep_pc_ne P.k s.core p j hjp] at hj
          exact hnp j hj
      exact ⟨hx', hi', hnp'⟩

end InvariantsAndSafety

section Progress

/-- An admissible (time-divergent) infinite execution starting from `State.init n`.
Notice that no fairness or phase-progress assumption is added: next-step service
for every controlled process is derived directly from `time_diverges` and the
local upper bound `b`. -/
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

lemma Exec.timingInv {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    TimingInv P (E.state m) :=
  reachable_timingInv (E.reachable m)

lemma Exec.ownerProvenance {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    OwnerProvenance (E.state m) :=
  reachable_ownerProvenance (E.reachable m)

lemma Exec.delayBound {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) :
    DelayBound P (E.state m) :=
  reachable_delayBound (E.reachable m)

lemma Exec.safetyInv {P : Params} {n : ℕ} (E : Exec P n)
    (hSafe : P.b < (P.k : ℝ) * P.a) (m : ℕ) :
    SafetyInv P (E.state m) :=
  reachable_safetyInv hSafe (E.reachable m)

lemma Exec.time_mono {P : Params} {n : ℕ} (E : Exec P n) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    (E.state m₁).now ≤ (E.state m₂).now := by
  have aux : ∀ d, (E.state m₁).now ≤ (E.state (m₁ + d)).now := by
    intro d
    induction d with
    | zero => exact le_refl _
    | succ d ih => exact le_trans ih (step_now_le (E.step_valid (m₁ + d)))
  have hm : m₂ = m₁ + (m₂ - m₁) := by omega
  rw [hm]
  exact aux (m₂ - m₁)

/-- Interval register-freeze theorem: starting from a protected owner `i` at
index `m`, as long as `i` does not execute `clear` before `m'`, the register
stays frozen at `some i`, `i` stays protected, and no process is poised. -/
theorem ownership_interval {P : Params} {n : ℕ} (E : Exec P n)
    (hSafe : P.b < (P.k : ℝ) * P.a) {m m' : ℕ} {i : Fin n}
    (hi : ((E.state m).core.pc i).isProtected)
    (hno_clear : ∀ u, m ≤ u → u < m' → ¬ (E.event u = .proc i ∧ (E.state u).core.pc i = .releasing)) :
    ∀ u, m ≤ u → u ≤ m' →
      (E.state u).core.x = some i ∧ ((E.state u).core.pc i).isProtected ∧
      ∀ j, (E.state u).core.pc j ≠ .poised := by
  have aux : ∀ d, m + d ≤ m' →
      (E.state (m + d)).core.x = some i ∧ ((E.state (m + d)).core.pc i).isProtected ∧
      ∀ j, (E.state (m + d)).core.pc j ≠ .poised := by
    intro d hd
    induction d with
    | zero =>
      have hs := E.safetyInv hSafe m
      exact ⟨hs.owner_x i hi, hi, hs.owner_no_poised i hi⟩
    | succ d ih =>
      obtain ⟨_, hprot, _⟩ := ih (by omega)
      have hstep := ownership_step (E.safetyInv hSafe (m + d)) hprot (E.step_valid (m + d))
      rcases hstep with ⟨hev, hrel, _, _⟩ | hok
      · exact absurd ⟨hev, hrel⟩ (hno_clear (m + d) (by omega) (by omega))
      · exact hok
  intro u hmu hum'
  have hu : u = m + (u - m) := by omega
  rw [hu]
  exact aux (u - m) (by omega)

/-- Derived next-step service: in any time-divergent execution, a process `i` in
a controlled phase at index `m` must take its next local step at some first
index `r ≥ m` before its deadline `(E.state m).last i + P.b`. -/
theorem controlled_must_step {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {i : Fin n} (hctrl : ((E.state m).core.pc i).isControlled) :
    ∃ r, m ≤ r ∧
      E.event r = .proc i ∧
      (∀ u, m ≤ u → u ≤ r →
        (E.state u).core.pc i = (E.state m).core.pc i ∧ (E.state u).last i = (E.state m).last i) ∧
      (E.state r).now ≤ (E.state m).last i + P.b := by
  obtain ⟨M, hM⟩ := E.time_diverges ((E.state m).last i + P.b)
  have hdl_m : (E.state m).now ≤ (E.state m).last i + P.b :=
    (E.timingInv m).deadline i hctrl
  have hmM : m < M := by
    by_contra h
    have hle : M ≤ m := by omega
    have := E.time_mono hle
    linarith
  have hex : ∃ r, r < M ∧ m ≤ r ∧ E.event r = .proc i := by
    by_contra hno
    push Not at hno
    have hstay : ∀ d, m + d ≤ M →
        (E.state (m + d)).core.pc i = (E.state m).core.pc i ∧
        (E.state (m + d)).last i = (E.state m).last i := by
      intro d hd
      induction d with
      | zero => exact ⟨rfl, rfl⟩
      | succ d ih =>
        obtain ⟨hpc, hlast⟩ := ih (by omega)
        have hne : E.event (m + d) ≠ .proc i := hno (m + d) (by omega) (by omega)
        obtain ⟨hpc', hlast'⟩ := step_other_unchanged (E.step_valid (m + d)) hne
        exact ⟨hpc'.trans hpc, hlast'.trans hlast⟩
    have hM_eq : m + (M - m) = M := by omega
    obtain ⟨hpcM, hlastM⟩ := hstay (M - m) (by omega)
    rw [hM_eq] at hpcM hlastM
    have hdlM : (E.state M).now ≤ (E.state M).last i + P.b :=
      (E.timingInv M).deadline i (by simpa [hpcM] using hctrl)
    rw [hlastM] at hdlM
    linarith
  obtain ⟨r, _, ⟨hmr, hevr⟩, hfirst⟩ := exists_first_below hex
  have hstay : ∀ u, m ≤ u → u ≤ r →
      (E.state u).core.pc i = (E.state m).core.pc i ∧
      (E.state u).last i = (E.state m).last i := by
    have aux : ∀ d, m + d ≤ r →
        (E.state (m + d)).core.pc i = (E.state m).core.pc i ∧
        (E.state (m + d)).last i = (E.state m).last i := by
      intro d hd
      induction d with
      | zero => exact ⟨rfl, rfl⟩
      | succ d ih =>
        obtain ⟨hpc, hlast⟩ := ih (by omega)
        have hne : E.event (m + d) ≠ .proc i := by
          intro hEq
          exact hfirst (m + d) (by omega) ⟨by omega, hEq⟩
        obtain ⟨hpc', hlast'⟩ := step_other_unchanged (E.step_valid (m + d)) hne
        exact ⟨hpc'.trans hpc, hlast'.trans hlast⟩
    intro u hmu hur
    have hu : u = m + (u - m) := by omega
    rw [hu]
    exact aux (u - m) (by omega)
  obtain ⟨hpcr, hlastr⟩ := hstay r hmr (le_refl r)
  have hdlr : (E.state r).now ≤ (E.state r).last i + P.b :=
    (E.timingInv r).deadline i (by simpa [hpcr] using hctrl)
  rw [hlastr] at hdlr
  exact ⟨r, hmr, hevr, hstay, hdlr⟩

/-- A releasing process clears the register within `last i + b` (hence within `b`
from the current time). -/
theorem releasing_clear_bound {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {i : Fin n} (hrel : (E.state m).core.pc i = .releasing) :
    ∃ r, m ≤ r ∧
      E.event r = .proc i ∧
      (∀ u, m ≤ u → u ≤ r → (E.state u).core.pc i = .releasing) ∧
      (E.state (r + 1)).core.pc i = .returning ∧
      (E.state (r + 1)).core.x = none ∧
      (E.state (r + 1)).last i = (E.state (r + 1)).now ∧
      (E.state (r + 1)).now ≤ (E.state m).last i + P.b ∧
      (E.state (r + 1)).now ≤ (E.state m).now + P.b := by
  obtain ⟨r, hmr, hevr, hstay, hdl⟩ :=
    controlled_must_step E (m := m) (i := i) (by simp [hrel])
  obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
  have hpcr : (E.state r).core.pc i = .releasing := by
    simpa [hrel] using (hstay r hmr (le_refl r)).1
  have hlm : (E.state m).last i ≤ (E.state m).now := (E.timingInv m).last_le_now i
  refine ⟨r, hmr, hevr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hmu hur; simpa [hrel] using (hstay u hmu hur).1
  · rw [hnext]; simp [pureStep, hpcr]
  · rw [hnext]; simp [pureStep, hpcr]
  · rw [hnext]; simp
  · rw [hnext]; exact hdl
  · rw [hnext]; linarith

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

/-- Hypothesis for contradiction arguments: no process is in `crit` at any
index `u ≥ m` with timestamp `≤ T`. -/
def NoCritBefore {P : Params} {n : ℕ} (E : Exec P n) (m : ℕ) (T : ℝ) : Prop :=
  ∀ u, m ≤ u → (E.state u).now ≤ T → ∀ j, (E.state u).core.pc j ≠ .crit

private lemma no_releasing_persists {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {T : ℝ}
    (hnc : NoCritBefore E m T)
    (hnr : ∀ j, (E.state m).core.pc j ≠ .releasing) :
    ∀ u, m ≤ u → (E.state u).now ≤ T → ∀ j, (E.state u).core.pc j ≠ .releasing := by
  have aux : ∀ d, (E.state (m + d)).now ≤ T → ∀ j, (E.state (m + d)).core.pc j ≠ .releasing := by
    intro d hd j hrel
    induction d with
    | zero => exact hnr j hrel
    | succ d ih =>
      have hd_prev : (E.state (m + d)).now ≤ T :=
        le_trans (step_now_le (E.step_valid (m + d))) hd
      cases hev : E.event (m + d) with
      | tick t =>
        obtain ⟨_, _, hnext⟩ := step_tick_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext] at hrel
        exact ih hd_prev hrel
      | proc p =>
        obtain ⟨_, hnext⟩ := step_proc_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext] at hrel
        by_cases hjp : j = p
        · subst hjp
          cases hpc : (E.state (m + d)).core.pc j with
          | rem => simp [pureStep, hpc] at hrel
          | poll =>
            cases hx0 : (E.state (m + d)).core.x with
            | none => simp [pureStep, hpc, hx0] at hrel
            | some _ => simp [pureStep, hx0, hpc] at hrel
          | poised => simp [pureStep, hpc] at hrel
          | delay d0 =>
            cases d0 with
            | zero =>
              by_cases hxj : (E.state (m + d)).core.x = some j <;>
                simp [pureStep, hpc, hxj] at hrel
            | succ d0 => simp [pureStep, hpc] at hrel
          | ready => simp [pureStep, hpc] at hrel
          | crit => exact hnc (m + d) (by omega) hd_prev j hpc
          | releasing => simp [pureStep, hpc] at hrel
          | returning => simp [pureStep, hpc] at hrel
        · simp [pureStep_pc_ne P.k _ p j hjp] at hrel
          exact ih hd_prev hrel
  intro u hmu huT j
  have hu : u = m + (u - m) := by omega
  rw [hu] at huT ⊢
  exact aux (u - m) huT j

private lemma nonempty_persists {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {T : ℝ}
    (hnc : NoCritBefore E m T)
    (hnr : ∀ j, (E.state m).core.pc j ≠ .releasing)
    (hne : (E.state m).core.x ≠ none) :
    ∀ u, m ≤ u → (E.state u).now ≤ T → (E.state u).core.x ≠ none := by
  have hnr_all := no_releasing_persists E hnc hnr
  have aux : ∀ d, (E.state (m + d)).now ≤ T → (E.state (m + d)).core.x ≠ none := by
    intro d hd
    induction d with
    | zero => exact hne
    | succ d ih =>
      have hd_prev : (E.state (m + d)).now ≤ T :=
        le_trans (step_now_le (E.step_valid (m + d))) hd
      have hne_prev := ih hd_prev
      cases hev : E.event (m + d) with
      | tick t =>
        obtain ⟨_, _, hnext⟩ := step_tick_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext]; exact hne_prev
      | proc p =>
        obtain ⟨_, hnext⟩ := step_proc_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext]
        cases hpc : (E.state (m + d)).core.pc p with
        | rem => simp [pureStep, hpc]; exact hne_prev
        | poll =>
          cases hx0 : (E.state (m + d)).core.x with
          | none => exact absurd hx0 hne_prev
          | some _ => simp [pureStep, hpc, hx0]
        | poised => simp [pureStep, hpc]
        | delay d0 =>
          cases d0 with
          | zero =>
            by_cases hxp : (E.state (m + d)).core.x = some p <;>
              · simp [pureStep, hpc, hxp, hne_prev]
          | succ d0 => simp [pureStep, hpc]; exact hne_prev
        | ready => simp [pureStep, hpc]; exact hne_prev
        | crit => simp [pureStep, hpc]; exact hne_prev
        | releasing => exact absurd hpc (hnr_all (m + d) (by omega) hd_prev p)
        | returning => simp [pureStep, hpc]; exact hne_prev
  intro u hmu huT
  have hu : u = m + (u - m) := by omega
  rw [hu] at huT ⊢
  exact aux (u - m) huT

private lemma no_new_poised {P : Params} {n : ℕ} (E : Exec P n)
    {m u : ℕ} (hmu : m ≤ u)
    (hne : ∀ v, m ≤ v → v < u → (E.state v).core.x ≠ none) :
    ∀ j, (E.state u).core.pc j = .poised →
      (E.state m).core.pc j = .poised ∧ (E.state u).last j = (E.state m).last j := by
  have aux : ∀ d, (∀ v, m ≤ v → v < m + d → (E.state v).core.x ≠ none) →
      ∀ j, (E.state (m + d)).core.pc j = .poised →
        (E.state m).core.pc j = .poised ∧ (E.state (m + d)).last j = (E.state m).last j := by
    intro d hne_d j hj
    induction d with
    | zero => exact ⟨hj, rfl⟩
    | succ d ih =>
      have hne_prev : ∀ v, m ≤ v → v < m + d → (E.state v).core.x ≠ none :=
        fun v h1 h2 => hne_d v h1 (by omega)
      cases hev : E.event (m + d) with
      | tick t =>
        obtain ⟨_, _, hnext⟩ := step_tick_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext] at hj ⊢
        exact ih hne_prev hj
      | proc p =>
        obtain ⟨_, hnext⟩ := step_proc_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext] at hj ⊢
        by_cases hjp : j = p
        · subst hjp
          cases hpc : (E.state (m + d)).core.pc j with
          | rem => simp [pureStep, hpc] at hj
          | poll =>
            cases hx0 : (E.state (m + d)).core.x with
            | none => exact absurd hx0 (hne_d (m + d) (by omega) (by omega))
            | some _ => simp [pureStep, hx0, hpc] at hj
          | poised => simp [pureStep, hpc] at hj
          | delay d0 =>
            cases d0 with
            | zero =>
              by_cases hxj : (E.state (m + d)).core.x = some j <;>
                simp [pureStep, hpc, hxj] at hj
            | succ d0 => simp [pureStep, hpc] at hj
          | ready => simp [pureStep, hpc] at hj
          | crit => simp [pureStep, hpc] at hj
          | releasing => simp [pureStep, hpc] at hj
          | returning => simp [pureStep, hpc] at hj
        · simp [pureStep_pc_ne P.k _ p j hjp] at hj
          simp [hjp]
          exact ih hne_prev hj
  have hu : u = m + (u - m) := by omega
  rw [hu] at hne ⊢
  exact aux (u - m) hne

private lemma owner_persists_if_no_write {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {T : ℝ} {w : Fin n}
    (hnc : NoCritBefore E m T)
    (hnr : ∀ j, (E.state m).core.pc j ≠ .releasing)
    (hxw : (E.state m).core.x = some w)
    (hnowrite : ∀ r, m ≤ r → (E.state r).now ≤ T →
      ∀ p, E.event r = .proc p → (E.state r).core.pc p ≠ .poised) :
    ∀ u, m ≤ u → (E.state u).now ≤ T → (E.state u).core.x = some w := by
  have hnr_all := no_releasing_persists E hnc hnr
  have aux : ∀ d, (E.state (m + d)).now ≤ T → (E.state (m + d)).core.x = some w := by
    intro d hd
    induction d with
    | zero => exact hxw
    | succ d ih =>
      have hd_prev : (E.state (m + d)).now ≤ T :=
        le_trans (step_now_le (E.step_valid (m + d))) hd
      have hxw_prev := ih hd_prev
      cases hev : E.event (m + d) with
      | tick t =>
        obtain ⟨_, _, hnext⟩ := step_tick_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext]; exact hxw_prev
      | proc p =>
        obtain ⟨_, hnext⟩ := step_proc_inv (hev ▸ E.step_valid (m + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext]
        cases hpc : (E.state (m + d)).core.pc p with
        | rem => simp [pureStep, hpc]; exact hxw_prev
        | poll =>
          cases hx0 : (E.state (m + d)).core.x with
          | none => simp [hxw_prev] at hx0
          | some q => simp [pureStep, hpc, hx0]; exact Option.some.inj (hx0.symm.trans hxw_prev)
        | poised =>
          exact absurd hpc (hnowrite (m + d) (by omega) hd_prev p hev)
        | delay d0 =>
          cases d0 with
          | zero =>
            by_cases hxp : (E.state (m + d)).core.x = some p <;>
              · simpa only [pureStep, hpc, hxp, ite_true, ite_false] using hxw_prev
          | succ d0 => simp [pureStep, hpc]; exact hxw_prev
        | ready => simp [pureStep, hpc]; exact hxw_prev
        | crit => simp [pureStep, hpc]; exact hxw_prev
        | releasing => exact absurd hpc (hnr_all (m + d) (by omega) hd_prev p)
        | returning => simp [pureStep, hpc]; exact hxw_prev
  intro u hmu huT
  have hu : u = m + (u - m) := by omega
  rw [hu] at huT ⊢
  exact aux (u - m) huT

private lemma poll_stays_while_nonempty {P : Params} {n : ℕ} (E : Exec P n)
    {a b : ℕ} {i : Fin n} (hab : a ≤ b)
    (hpoll : (E.state a).core.pc i = .poll)
    (hne : ∀ u, a ≤ u → u < b → (E.state u).core.x ≠ none) :
    (E.state b).core.pc i = .poll := by
  have aux : ∀ d, (∀ u, a ≤ u → u < a + d → (E.state u).core.x ≠ none) →
      (E.state (a + d)).core.pc i = .poll := by
    intro d hne_d
    induction d with
    | zero => exact hpoll
    | succ d ih =>
      have hprev := ih (fun u h1 h2 => hne_d u h1 (by omega))
      cases hev : E.event (a + d) with
      | tick t =>
        obtain ⟨_, _, hnext⟩ := step_tick_inv (hev ▸ E.step_valid (a + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext]; exact hprev
      | proc p =>
        obtain ⟨_, hnext⟩ := step_proc_inv (hev ▸ E.step_valid (a + d))
        simp only [Nat.add_assoc] at hnext
        rw [hnext]
        by_cases hip : i = p
        · subst hip
          cases hx0 : (E.state (a + d)).core.x with
          | none => exact absurd hx0 (hne_d (a + d) (by omega) (by omega))
          | some _ => simp [pureStep, hprev, hx0]
        · simp [pureStep_pc_ne P.k _ p i hip]; exact hprev
  have hb : b = a + (b - a) := by omega
  rw [hb] at hne ⊢
  exact aux (b - a) hne

private lemma delay_steps_to_zero {P : Params} {n : ℕ} (E : Exec P n)
    (d : ℕ) :
    ∀ m (w : Fin n), (E.state m).core.pc w = .delay d →
      ∃ u, m ≤ u ∧ (E.state u).core.pc w = .delay 0 ∧
        (E.state u).last w ≤ (E.state m).last w + (d : ℝ) * P.b := by
  induction d with
  | zero =>
    intro m w hw
    exact ⟨m, le_refl m, hw, by simp⟩
  | succ d ih =>
    intro m w hw
    obtain ⟨r, hmr, hevr, hstay, hdl⟩ :=
      controlled_must_step E (m := m) (i := w) (by simp [hw])
    obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
    have hpcr : (E.state r).core.pc w = .delay (d + 1) := by
      simpa [hw] using (hstay r hmr (le_refl r)).1
    have hpc1 : (E.state (r + 1)).core.pc w = .delay d := by
      rw [hnext]; simp [pureStep, hpcr]
    have hlast1 : (E.state (r + 1)).last w ≤ (E.state m).last w + P.b := by
      rw [hnext]; simp; exact hdl
    obtain ⟨u, hru, hpcu, hlastu⟩ := ih (r + 1) w hpc1
    have hcast : ((d + 1 : ℕ) : ℝ) * P.b = P.b + (d : ℝ) * P.b := by
      push_cast; ring
    exact ⟨u, by omega, hpcu, by linarith⟩

private lemma delay_executes_test {P : Params} {n : ℕ} (E : Exec P n)
    {m d : ℕ} {w : Fin n} (hw : (E.state m).core.pc w = .delay d) :
    ∃ r, m ≤ r ∧
      E.event r = .proc w ∧
      (E.state r).core.pc w = .delay 0 ∧
      (E.state (r + 1)).now = (E.state r).now ∧
      (E.state (r + 1)).last w = (E.state r).now ∧
      (E.state r).now ≤ (E.state m).last w + ((d + 1 : ℕ) : ℝ) * P.b := by
  obtain ⟨u, hmu, hpcu, hlastu⟩ := delay_steps_to_zero E d m w hw
  obtain ⟨r, hur, hevr, hstay, hdl⟩ :=
    controlled_must_step E (m := u) (i := w) (by simp [hpcu])
  obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
  have hpcr : (E.state r).core.pc w = .delay 0 := by
    simpa [hpcu] using (hstay r hur (le_refl r)).1
  have hcast : ((d + 1 : ℕ) : ℝ) * P.b = (d : ℝ) * P.b + P.b := by
    push_cast; ring
  refine ⟨r, by omega, hevr, hpcr, ?_, ?_, by linarith⟩
  · rw [hnext]
  · rw [hnext]; simp

private lemma ready_reaches_crit {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {w : Fin n} (hw : (E.state m).core.pc w = .ready) :
    ∃ u, m ≤ u ∧
      (E.state u).core.pc w = .crit ∧
      (E.state u).now ≤ (E.state m).last w + P.b := by
  obtain ⟨r, hmr, hevr, hstay, hdl⟩ :=
    controlled_must_step E (m := m) (i := w) (by simp [hw])
  obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
  have hpcr : (E.state r).core.pc w = .ready := by
    simpa [hw] using (hstay r hmr (le_refl r)).1
  refine ⟨r + 1, by omega, ?_, ?_⟩
  · rw [hnext]; simp [pureStep, hpcr]
  · rw [hnext]; exact hdl

private lemma frozen_owner_reaches_crit {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {T : ℝ} {w : Fin n}
    (hmT : (E.state m).now ≤ T)
    (hnc : NoCritBefore E m T)
    (hnr : ∀ j, (E.state m).core.pc j ≠ .releasing)
    (hxw : (E.state m).core.x = some w)
    (hnowrite : ∀ r, m ≤ r → (E.state r).now ≤ T →
      ∀ p, E.event r = .proc p → (E.state r).core.pc p ≠ .poised)
    (hbound : (E.state m).last w + ((P.k + 1 : ℕ) : ℝ) * P.b ≤ T) :
    False := by
  have hown : ((E.state m).core.pc w).canOwn := E.ownerProvenance m w hxw
  have hnot_crit : (E.state m).core.pc w ≠ .crit := hnc m (le_refl m) hmT w
  have hnot_rel : (E.state m).core.pc w ≠ .releasing := hnr w
  cases hpc : (E.state m).core.pc w with
  | rem => simp [hpc] at hown
  | poll => simp [hpc] at hown
  | poised => simp [hpc] at hown
  | returning => simp [hpc] at hown
  | crit => exact hnot_crit hpc
  | releasing => exact hnot_rel hpc
  | ready =>
    obtain ⟨u, hmu, hcrit, hnow⟩ := ready_reaches_crit E hpc
    have hk_ge : (1 : ℝ) ≤ ((P.k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ P.k + 1 by omega)
    have hmul : P.b ≤ ((P.k + 1 : ℕ) : ℝ) * P.b := by
      have := mul_le_mul_of_nonneg_right hk_ge (le_of_lt P.b_pos)
      linarith
    exact hnc u hmu (by linarith) w hcrit
  | delay d =>
    have hd_le : d + 1 ≤ P.k := by
      have := E.delayBound m w d hpc
      have := P.hk
      omega
    have hd_real : ((d + 1 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast hd_le
    have hdb_le : ((d + 1 : ℕ) : ℝ) * P.b ≤ (P.k : ℝ) * P.b :=
      mul_le_mul_of_nonneg_right hd_real (le_of_lt P.b_pos)
    obtain ⟨r, hmr, hevr, hpcr, hnow1, hlast1, hnowr⟩ := delay_executes_test E hpc
    have hcast : ((P.k + 1 : ℕ) : ℝ) * P.b = (P.k : ℝ) * P.b + P.b := by
      push_cast; ring
    have hrT : (E.state r).now ≤ T := by linarith [P.b_pos]
    have hxr : (E.state r).core.x = some w :=
      owner_persists_if_no_write E hnc hnr hxw hnowrite r hmr hrT
    obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
    have hready : (E.state (r + 1)).core.pc w = .ready := by
      rw [hnext]; simp [pureStep, hpcr, hxr]
    obtain ⟨u, hru, hcrit, hnowu⟩ := ready_reaches_crit E hready
    exact hnc u (by omega) (by linarith) w hcrit

/-- Core progress bound when the register is occupied and no process is
releasing or in critical: some process enters critical within `(k + 2) * b`. -/
theorem nonempty_no_releasing_progress {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ}
    (hne : (E.state m).core.x ≠ none)
    (hnr : ∀ j, (E.state m).core.pc j ≠ .releasing)
    (_hnc0 : ∀ j, (E.state m).core.pc j ≠ .crit) :
    ∃ u, m ≤ u ∧ ∃ j, (E.state u).core.pc j = .crit ∧
      (E.state u).now ≤ (E.state m).now + ((P.k + 2 : ℕ) : ℝ) * P.b := by
  let T : ℝ := (E.state m).now + ((P.k + 2 : ℕ) : ℝ) * P.b
  by_contra hcontra
  push Not at hcontra
  have hnc : NoCritBefore E m T := fun u hmu huT j hj => by
    have := hcontra u hmu j hj
    linarith
  have hmT : (E.state m).now ≤ T := by
    have hnonneg : (0 : ℝ) ≤ ((P.k + 2 : ℕ) : ℝ) * P.b :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.b_pos)
    linarith
  have hne_all := nonempty_persists E hnc hnr hne
  have hnr_all := no_releasing_persists E hnc hnr
  have hwrite_early : ∀ r, m ≤ r → (E.state r).now ≤ T →
      ∀ p, E.event r = .proc p → (E.state r).core.pc p = .poised →
        (E.state r).now ≤ (E.state m).now + P.b := by
    intro r hmr hrT p _ hpoised
    have hne_before : ∀ v, m ≤ v → v < r → (E.state v).core.x ≠ none := by
      intro v hmv hvr
      exact hne_all v hmv (le_trans (E.time_mono (le_of_lt hvr)) hrT)
    obtain ⟨_, hlast_eq⟩ := no_new_poised E hmr hne_before p hpoised
    have hdl : (E.state r).now ≤ (E.state r).last p + P.b :=
      (E.timingInv r).deadline p (by simp [hpoised])
    have hlm : (E.state m).last p ≤ (E.state m).now := (E.timingInv m).last_le_now p
    linarith
  by_cases hwrites : ∃ r, m ≤ r ∧ (E.state r).now ≤ T ∧
      ∃ p, E.event r = .proc p ∧ (E.state r).core.pc p = .poised
  · obtain ⟨M, hM⟩ := E.time_diverges T
    have hltM : ∀ r, (E.state r).now ≤ T → r < M := by
      intro r hr
      by_contra hge
      have hle : M ≤ r := by omega
      have := E.time_mono hle
      linarith
    have hexM : ∃ r, r < M ∧ m ≤ r ∧ (E.state r).now ≤ T ∧
        ∃ p, E.event r = .proc p ∧ (E.state r).core.pc p = .poised := by
      rcases hwrites with ⟨r, hmr, hrT, hp⟩
      exact ⟨r, hltM r hrT, hmr, hrT, hp⟩
    obtain ⟨r, _, ⟨hmr, hrT, w, hevr, hpoised⟩, hlast⟩ := exists_last_below hexM
    have hr_early : (E.state r).now ≤ (E.state m).now + P.b :=
      hwrite_early r hmr hrT w hevr hpoised
    obtain ⟨_, hnext⟩ := step_proc_inv (hevr ▸ E.step_valid r)
    have hnow1 : (E.state (r + 1)).now = (E.state r).now := by rw [hnext]
    have hx1 : (E.state (r + 1)).core.x = some w := by rw [hnext]; simp [pureStep, hpoised]
    have hlast1 : (E.state (r + 1)).last w = (E.state r).now := by rw [hnext]; simp
    have hnc1 : NoCritBefore E (r + 1) T := fun u hu huT j => hnc u (by omega) huT j
    have hnr1 : ∀ j, (E.state (r + 1)).core.pc j ≠ .releasing :=
      hnr_all (r + 1) (by omega) (by rw [hnow1]; exact hrT)
    have hnowrite1 : ∀ u, r + 1 ≤ u → (E.state u).now ≤ T →
        ∀ p, E.event u = .proc p → (E.state u).core.pc p ≠ .poised := by
      intro u hu huT p hevu hpu
      exact hlast u (by omega) (hltM u huT) ⟨by omega, huT, p, hevu, hpu⟩
    have hcast : ((P.k + 2 : ℕ) : ℝ) * P.b = P.b + ((P.k + 1 : ℕ) : ℝ) * P.b := by
      push_cast; ring
    have hbound1 : (E.state (r + 1)).last w + ((P.k + 1 : ℕ) : ℝ) * P.b ≤ T := by
      rw [hlast1]
      linarith
    exact frozen_owner_reaches_crit E (by rw [hnow1]; exact hrT) hnc1 hnr1 hx1 hnowrite1 hbound1
  · push Not at hwrites
    cases hx0 : (E.state m).core.x with
    | none => exact absurd hx0 hne
    | some w =>
      have hlm : (E.state m).last w ≤ (E.state m).now := (E.timingInv m).last_le_now w
      have hcast : ((P.k + 2 : ℕ) : ℝ) * P.b = P.b + ((P.k + 1 : ℕ) : ℝ) * P.b := by
        push_cast; ring
      have hbound0 : (E.state m).last w + ((P.k + 1 : ℕ) : ℝ) * P.b ≤ T := by
        linarith [P.b_pos]
      exact frozen_owner_reaches_crit E hmT hnc hnr hx0 hwrites hbound0

/-- Progress bound from polling when no process is releasing or in critical:
some process enters critical within `(k + 4) * b`. -/
theorem poll_no_releasing_progress {P : Params} {n : ℕ} (E : Exec P n)
    {m : ℕ} {i₀ : Fin n}
    (hpoll : (E.state m).core.pc i₀ = .poll)
    (hnr : ∀ j, (E.state m).core.pc j ≠ .releasing)
    (hnc0 : ∀ j, (E.state m).core.pc j ≠ .crit) :
    ∃ u, m ≤ u ∧ ∃ j, (E.state u).core.pc j = .crit ∧
      (E.state u).now ≤ (E.state m).now + ((P.k + 4 : ℕ) : ℝ) * P.b := by
  let T : ℝ := (E.state m).now + ((P.k + 4 : ℕ) : ℝ) * P.b
  by_contra hcontra
  push Not at hcontra
  have hnc : NoCritBefore E m T := fun u hmu huT j hj => by
    have := hcontra u hmu j hj
    linarith
  have hnr_all := no_releasing_persists E hnc hnr
  have hcast42 : ((P.k + 4 : ℕ) : ℝ) * P.b = 2 * P.b + ((P.k + 2 : ℕ) : ℝ) * P.b := by
    push_cast; ring
  have hcast32 : ((P.k + 4 : ℕ) : ℝ) * P.b = P.b + P.b + ((P.k + 2 : ℕ) : ℝ) * P.b := by
    push_cast; ring
  by_cases hx0 : (E.state m).core.x ≠ none
  · obtain ⟨u, hmu, j, hcrit, hnow⟩ := nonempty_no_releasing_progress E hx0 hnr hnc0
    exact hnc u hmu (by linarith [P.b_pos]) j hcrit
  · obtain ⟨r₁, hmr₁, hevr₁, hstay₁, hdl₁⟩ :=
      controlled_must_step E (m := m) (i := i₀) (by simp [hpoll])
    have hpcr₁ : (E.state r₁).core.pc i₀ = .poll := by
      simpa [hpoll] using (hstay₁ r₁ hmr₁ (le_refl r₁)).1
    have hlm : (E.state m).last i₀ ≤ (E.state m).now := (E.timingInv m).last_le_now i₀
    have hnowr₁ : (E.state r₁).now ≤ (E.state m).now + P.b := by linarith
    have hr₁T : (E.state r₁).now ≤ T := by
      have hpos : (0 : ℝ) ≤ ((P.k + 2 : ℕ) : ℝ) * P.b :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.b_pos)
      linarith [P.b_pos]
    by_cases hxr₁ : (E.state r₁).core.x ≠ none
    · obtain ⟨u, hru, j, hcrit, hnow⟩ :=
        nonempty_no_releasing_progress E hxr₁
          (hnr_all r₁ hmr₁ hr₁T) (hnc r₁ hmr₁ hr₁T)
      exact hnc u (by omega) (by linarith [P.b_pos]) j hcrit
    · push Not at hxr₁
      obtain ⟨_, hnext₁⟩ := step_proc_inv (hevr₁ ▸ E.step_valid r₁)
      have hpoised₁ : (E.state (r₁ + 1)).core.pc i₀ = .poised := by
        rw [hnext₁]; simp [pureStep, hpcr₁, hxr₁]
      have hlast₁ : (E.state (r₁ + 1)).last i₀ = (E.state r₁).now := by
        rw [hnext₁]; simp
      obtain ⟨r₂, hr₁r₂, hevr₂, hstay₂, hdl₂⟩ :=
        controlled_must_step E (m := r₁ + 1) (i := i₀) (by simp [hpoised₁])
      obtain ⟨_, hnext₂⟩ := step_proc_inv (hevr₂ ▸ E.step_valid r₂)
      have hpcr₂ : (E.state r₂).core.pc i₀ = .poised := by
        simpa [hpoised₁] using (hstay₂ r₂ hr₁r₂ (le_refl r₂)).1
      have hnow₂ : (E.state (r₂ + 1)).now ≤ (E.state m).now + 2 * P.b := by
        rw [hnext₂]; linarith
      have hr₂T : (E.state (r₂ + 1)).now ≤ T := by
        have hpos : (0 : ℝ) ≤ ((P.k + 2 : ℕ) : ℝ) * P.b :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.b_pos)
        linarith
      have hxr₂ : (E.state (r₂ + 1)).core.x ≠ none := by
        rw [hnext₂]; simp [pureStep, hpcr₂]
      obtain ⟨u, hru, j, hcrit, hnow⟩ :=
        nonempty_no_releasing_progress E hxr₂
          (hnr_all (r₂ + 1) (by omega) hr₂T) (hnc (r₂ + 1) (by omega) hr₂T)
      exact hnc u (by omega) (by linarith) j hcrit

private lemma clear_all_releasing {P : Params} {n : ℕ} (E : Exec P n)
    (hSafe : P.b < (P.k : ℝ) * P.a) {m : ℕ} :
    ∃ m₁, m ≤ m₁ ∧
      (E.state m₁).now ≤ (E.state m).now + P.b ∧
      (∀ j, (E.state m₁).core.pc j ≠ .releasing) ∧
      (∀ u, m ≤ u → u < m₁ → (E.state u).core.x ≠ none) := by
  by_cases hrel : ∃ p, (E.state m).core.pc p = .releasing
  · obtain ⟨p, hp⟩ := hrel
    obtain ⟨r₁, hmr₁, hevr₁, hstay_p, hret₁, _, _, _, hnow₁⟩ :=
      releasing_clear_bound E hp
    refine ⟨r₁ + 1, by omega, hnow₁, ?_, ?_⟩
    · intro j hj
      by_cases hjp : j = p
      · subst hjp; rw [hret₁] at hj; cases hj
      · obtain ⟨hpc_eq, _⟩ :=
          step_other_unchanged (E.step_valid r₁) (by rw [hevr₁]; intro h; exact hjp (Event.proc.inj h).symm)
        have hj_r₁ : (E.state r₁).core.pc j = .releasing := by
          simpa [hpc_eq] using hj
        have hp_r₁ : (E.state r₁).core.pc p = .releasing := hstay_p r₁ hmr₁ (le_refl r₁)
        exact hjp (protected_unique hSafe (E.reachable r₁) (by simp [hj_r₁]) (by simp [hp_r₁]))
    · intro u hmu hur
      have hpu : (E.state u).core.pc p = .releasing := hstay_p u hmu (by omega)
      have hxu : (E.state u).core.x = some p :=
        (E.safetyInv hSafe u).owner_x p (by simp [hpu])
      simp [hxu]
  · push Not at hrel
    exact ⟨m, le_refl m, by linarith [P.b_pos], hrel, fun _ h1 h2 => by omega⟩

/-- Sharp progress bound from trying-region entry (`poll`): under `b < k * a`,
if process `i₀` is in `poll` and no process is in `crit`, some process enters
`crit` within `(k + 5) * b`. -/
theorem poll_progress {P : Params} {n : ℕ} (E : Exec P n)
    (hSafe : P.b < (P.k : ℝ) * P.a) {m : ℕ} {i₀ : Fin n}
    (hpoll : (E.state m).core.pc i₀ = .poll)
    (_hnc0 : ∀ j, (E.state m).core.pc j ≠ .crit) :
    ∃ u, m ≤ u ∧ ∃ j, (E.state u).core.pc j = .crit ∧
      (E.state u).now ≤ (E.state m).now + ((P.k + 5 : ℕ) : ℝ) * P.b := by
  let T : ℝ := (E.state m).now + ((P.k + 5 : ℕ) : ℝ) * P.b
  by_contra hcontra
  push Not at hcontra
  have hnc : NoCritBefore E m T := fun u hmu huT j hj => by
    have := hcontra u hmu j hj
    linarith
  obtain ⟨m₁, hmm₁, hnow₁, hnr₁, hne_between⟩ := clear_all_releasing E hSafe (m := m)
  have hpoll₁ : (E.state m₁).core.pc i₀ = .poll :=
    poll_stays_while_nonempty E hmm₁ hpoll hne_between
  have hcast : ((P.k + 5 : ℕ) : ℝ) * P.b = P.b + ((P.k + 4 : ℕ) : ℝ) * P.b := by
    push_cast; ring
  have hm₁T : (E.state m₁).now ≤ T := by
    have hpos : (0 : ℝ) ≤ ((P.k + 4 : ℕ) : ℝ) * P.b :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.b_pos)
    linarith
  obtain ⟨u, hm₁u, j, hcrit, hnowu⟩ :=
    poll_no_releasing_progress E hpoll₁ hnr₁ (hnc m₁ hmm₁ hm₁T)
  exact hnc u (by omega) (by linarith) j hcrit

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

end Progress

section NegativeControl

private lemma delay_walk_with_poised {P : Params} {n : ℕ} (p0 p1 : Fin n) (h01 : p0 ≠ p1) :
    ∀ d (s : State n),
      s.core.x = some p0 →
      s.core.pc p0 = .delay d →
      s.core.pc p1 = .poised →
      (∀ j, j ≠ p0 → j ≠ p1 → s.core.pc j = .rem) →
      s.last p0 = s.now →
      s.now + ((d + 1 : ℕ) : ℝ) * P.a ≤ s.last p1 + P.b →
      ∃ s', Steps P s s' ∧
        s'.core.x = some p0 ∧
        s'.core.pc p0 = .delay 0 ∧
        s'.core.pc p1 = .poised ∧
        (∀ j, j ≠ p0 → j ≠ p1 → s'.core.pc j = .rem) ∧
        s'.last p0 = s'.now ∧
        s'.last p1 = s.last p1 ∧
        s'.now = s.now + (d : ℝ) * P.a := by
  intro d
  induction d with
  | zero =>
    intro s hx h0 h1 hrem hl0 _
    exact ⟨s, .refl s, hx, h0, h1, hrem, hl0, rfl, by simp⟩
  | succ d ih =>
    intro s hx h0 h1 hrem hl0 hbound
    have hpos : 0 ≤ (d : ℝ) * P.a := mul_nonneg (Nat.cast_nonneg d) (le_of_lt P.ha)
    have hcast1 : (((d + 1) + 1 : ℕ) : ℝ) * P.a = (d : ℝ) * P.a + P.a + P.a := by
      push_cast; ring
    have hstep1 : Step P s (.tick (s.now + P.a)) { s with now := s.now + P.a } := by
      refine Step.tick s (s.now + P.a) (by linarith [P.ha]) ?_
      intro j hj
      by_cases hj0 : j = p0
      · subst hj0; linarith [P.hab]
      · by_cases hj1 : j = p1
        · subst hj1; linarith [P.ha]
        · have := hrem j hj0 hj1; simp [this] at hj
    let s1 : State n := { s with now := s.now + P.a }
    have hstep2 : Step P s1 (.proc p0)
        { core := pureStep P.k s1.core p0
          now := s1.now
          last := Function.update s1.last p0 s1.now } := by
      refine Step.proc s1 p0 ?_
      intro _; simp [s1, hl0]
    let s2 : State n :=
      { core := pureStep P.k s1.core p0
        now := s1.now
        last := Function.update s1.last p0 s1.now }
    have hs2_x : s2.core.x = some p0 := by simp [s2, s1, pureStep, h0, hx]
    have hs2_0 : s2.core.pc p0 = .delay d := by simp [s2, s1, pureStep, h0]
    have hs2_1 : s2.core.pc p1 = .poised := by
      simp [s2, s1, pureStep, h0, h01.symm, h1]
    have hs2_rem : ∀ j, j ≠ p0 → j ≠ p1 → s2.core.pc j = .rem := by
      intro j hj0 hj1
      simp [s2, s1, pureStep, h0, hj0, hrem j hj0 hj1]
    have hs2_l0 : s2.last p0 = s2.now := by simp [s2]
    have hs2_l1 : s2.last p1 = s.last p1 := by simp [s2, s1, h01.symm]
    have hcast2 : ((d + 1 : ℕ) : ℝ) * P.a + P.a = (((d + 1) + 1 : ℕ) : ℝ) * P.a := by
      push_cast; ring
    have hs2_bound : s2.now + ((d + 1 : ℕ) : ℝ) * P.a ≤ s2.last p1 + P.b := by
      rw [hs2_l1]
      simp [s2, s1]
      linarith
    obtain ⟨s', hsteps', hx', h0', h1', hrem', hl0', hl1', hnow'⟩ :=
      ih s2 hs2_x hs2_0 hs2_1 hs2_rem hs2_l0 hs2_bound
    have hcast3 : ((d + 1 : ℕ) : ℝ) * P.a = P.a + (d : ℝ) * P.a := by
      push_cast; ring
    refine ⟨s', Steps.trans (.tail (.tail (.refl s) hstep1) hstep2) hsteps',
      hx', h0', h1', hrem', hl0', ?_, ?_⟩
    · rw [hl1', hs2_l1]
    · rw [hnow']; simp [s2, s1]; linarith

private lemma solo_delay_to_crit {P : Params} {n : ℕ} (p0 p1 : Fin n) (h01 : p0 ≠ p1) :
    ∀ d (s : State n),
      s.core.x = some p1 →
      s.core.pc p0 = .crit →
      s.core.pc p1 = .delay d →
      (∀ j, j ≠ p0 → j ≠ p1 → s.core.pc j = .rem) →
      s.last p1 + P.a ≤ s.now →
      ∃ s', Steps P s s' ∧ s'.core.pc p0 = .crit ∧ s'.core.pc p1 = .crit := by
  intro d
  induction d with
  | zero =>
    intro s hx h0 h1 hrem hl1
    have hstep1 : Step P s (.proc p1)
        { core := pureStep P.k s.core p1
          now := s.now
          last := Function.update s.last p1 s.now } :=
      Step.proc s p1 (fun _ => hl1)
    let s1 : State n :=
      { core := pureStep P.k s.core p1
        now := s.now
        last := Function.update s.last p1 s.now }
    have hs1_0 : s1.core.pc p0 = .crit := by
      simp [s1, pureStep, h1, hx, h01, h0]
    have hs1_1 : s1.core.pc p1 = .ready := by
      simp [s1, pureStep, h1, hx]
    have hs1_rem : ∀ j, j ≠ p0 → j ≠ p1 → s1.core.pc j = .rem := by
      intro j hj0 hj1
      simp [s1, pureStep, h1, hx, hj1, hrem j hj0 hj1]
    have hs1_l1 : s1.last p1 = s1.now := by simp [s1]
    have hstep2 : Step P s1 (.tick (s1.now + P.a)) { s1 with now := s1.now + P.a } := by
      refine Step.tick s1 (s1.now + P.a) (by linarith [P.ha]) ?_
      intro j hj
      by_cases hj1 : j = p1
      · subst hj1; linarith [P.hab]
      · by_cases hj0 : j = p0
        · subst hj0; simp [hs1_0] at hj
        · have := hs1_rem j hj0 hj1; simp [this] at hj
    let s2 : State n := { s1 with now := s1.now + P.a }
    have hstep3 : Step P s2 (.proc p1)
        { core := pureStep P.k s2.core p1
          now := s2.now
          last := Function.update s2.last p1 s2.now } := by
      refine Step.proc s2 p1 ?_
      intro _; simp [s2, hs1_l1]
    refine ⟨_, .tail (.tail (.tail (.refl s) hstep1) hstep2) hstep3, ?_, ?_⟩
    · simp [s2, pureStep, hs1_1, h01, hs1_0]
    · simp [s2, pureStep, hs1_1]
  | succ d ih =>
    intro s hx h0 h1 hrem hl1
    have hstep1 : Step P s (.proc p1)
        { core := pureStep P.k s.core p1
          now := s.now
          last := Function.update s.last p1 s.now } :=
      Step.proc s p1 (fun _ => hl1)
    let s1 : State n :=
      { core := pureStep P.k s.core p1
        now := s.now
        last := Function.update s.last p1 s.now }
    have hs1_x : s1.core.x = some p1 := by simp [s1, pureStep, h1, hx]
    have hs1_0 : s1.core.pc p0 = .crit := by
      simp [s1, pureStep, h1, h01, h0]
    have hs1_1 : s1.core.pc p1 = .delay d := by
      simp [s1, pureStep, h1]
    have hs1_rem : ∀ j, j ≠ p0 → j ≠ p1 → s1.core.pc j = .rem := by
      intro j hj0 hj1
      simp [s1, pureStep, h1, hj1, hrem j hj0 hj1]
    have hs1_l1 : s1.last p1 = s1.now := by simp [s1]
    have hstep2 : Step P s1 (.tick (s1.now + P.a)) { s1 with now := s1.now + P.a } := by
      refine Step.tick s1 (s1.now + P.a) (by linarith [P.ha]) ?_
      intro j hj
      by_cases hj1 : j = p1
      · subst hj1; linarith [P.hab]
      · by_cases hj0 : j = p0
        · subst hj0; simp [hs1_0] at hj
        · have := hs1_rem j hj0 hj1; simp [this] at hj
    let s2 : State n := { s1 with now := s1.now + P.a }
    have hs2_l1 : s2.last p1 + P.a ≤ s2.now := by simp [s2, hs1_l1]
    obtain ⟨s', hsteps', h0', h1'⟩ := ih s2 hs1_x hs1_0 hs1_1 hs1_rem hs2_l1
    exact ⟨s', Steps.trans (.tail (.tail (.refl s) hstep1) hstep2) hsteps', h0', h1'⟩

/-- Non-strict boundary negative control: for any `n ≥ 2` and any parameters
satisfying `k * a ≤ b` (including the exact boundary `k * a = b`), there is a
reachable state in which two distinct processes simultaneously occupy `crit`,
exploiting tied same-time events (`p0`'s `testOk` followed immediately by `p1`'s
`write` at `t = 2a + k*a ≤ 2a + b`). -/
theorem boundary_mutual_exclusion_violation {P : Params} {n : ℕ}
    (hn : 2 ≤ n) (hNonStrict : (P.k : ℝ) * P.a ≤ P.b) :
    ∃ s : State n, Reachable P s ∧
      ∃ i j : Fin n, i ≠ j ∧ s.core.pc i = .crit ∧ s.core.pc j = .crit := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have h01 : p0 ≠ p1 := by
    intro h
    have := congrArg Fin.val h
    simp [p0, p1] at this
  -- s0: initial state at t = 0
  let s0 : State n := State.init n
  have hr0 : Reachable P s0 := .init
  -- s1: p0 requests at t = 0
  have hstep1 : Step P s0 (.proc p0)
      { core := pureStep P.k s0.core p0
        now := s0.now
        last := Function.update s0.last p0 s0.now } :=
    Step.proc s0 p0 (fun h => by simp [s0, State.init, CoreState.init] at h)
  let s1 : State n :=
    { core := pureStep P.k s0.core p0
      now := s0.now
      last := Function.update s0.last p0 s0.now }
  have hr1 : Reachable P s1 := .step hr0 hstep1
  have hs1_x : s1.core.x = none := by simp [s1, s0, State.init, CoreState.init, pureStep]
  have hs1_0 : s1.core.pc p0 = .poll := by
    simp [s1, s0, State.init, CoreState.init, pureStep]
  have hs1_1 : s1.core.pc p1 = .rem := by
    simp [s1, s0, State.init, CoreState.init, pureStep, h01.symm]
  have hs1_rem : ∀ j, j ≠ p0 → j ≠ p1 → s1.core.pc j = .rem := by
    intro j hj0 _
    simp [s1, s0, State.init, CoreState.init, pureStep, hj0]
  have hs1_l0 : s1.last p0 = 0 := by simp [s1, s0, State.init]
  have hs1_now : s1.now = 0 := rfl
  -- s2: tick to t = a
  have hstep2 : Step P s1 (.tick P.a) { s1 with now := P.a } := by
    refine Step.tick s1 P.a (by linarith [P.ha]) ?_
    intro j hj
    by_cases hj0 : j = p0
    · subst hj0; linarith [P.hab]
    · by_cases hj1 : j = p1
      · subst hj1; simp [hs1_1] at hj
      · have := hs1_rem j hj0 hj1; simp [this] at hj
  let s2 : State n := { s1 with now := P.a }
  have hr2 : Reachable P s2 := .step hr1 hstep2
  -- s3: p0 polls empty at t = a -> poised
  have hstep3 : Step P s2 (.proc p0)
      { core := pureStep P.k s2.core p0
        now := s2.now
        last := Function.update s2.last p0 s2.now } :=
    Step.proc s2 p0 (fun _ => by simp [s2, hs1_l0])
  let s3 : State n :=
    { core := pureStep P.k s2.core p0
      now := s2.now
      last := Function.update s2.last p0 s2.now }
  have hr3 : Reachable P s3 := .step hr2 hstep3
  have hs3_x : s3.core.x = none := by simp [s3, s2, pureStep, hs1_0, hs1_x]
  have hs3_0 : s3.core.pc p0 = .poised := by simp [s3, s2, pureStep, hs1_0, hs1_x]
  have hs3_1 : s3.core.pc p1 = .rem := by
    simp [s3, s2, pureStep, hs1_0, hs1_x, h01.symm, hs1_1]
  have hs3_rem : ∀ j, j ≠ p0 → j ≠ p1 → s3.core.pc j = .rem := by
    intro j hj0 hj1
    simp [s3, s2, pureStep, hs1_0, hs1_x, hj0, hs1_rem j hj0 hj1]
  have hs3_l0 : s3.last p0 = P.a := by simp [s3, s2]
  -- s4: p1 requests at t = a -> poll
  have hstep4 : Step P s3 (.proc p1)
      { core := pureStep P.k s3.core p1
        now := s3.now
        last := Function.update s3.last p1 s3.now } :=
    Step.proc s3 p1 (fun h => by simp [hs3_1] at h)
  let s4 : State n :=
    { core := pureStep P.k s3.core p1
      now := s3.now
      last := Function.update s3.last p1 s3.now }
  have hr4 : Reachable P s4 := .step hr3 hstep4
  have hs4_x : s4.core.x = none := by simp [s4, pureStep, hs3_1, hs3_x]
  have hs4_0 : s4.core.pc p0 = .poised := by simp [s4, pureStep, hs3_1, h01, hs3_0]
  have hs4_1 : s4.core.pc p1 = .poll := by simp [s4, pureStep, hs3_1]
  have hs4_rem : ∀ j, j ≠ p0 → j ≠ p1 → s4.core.pc j = .rem := by
    intro j hj0 hj1
    simp [s4, pureStep, hs3_1, hj1, hs3_rem j hj0 hj1]
  have hs4_l0 : s4.last p0 = P.a := by simp [s4, h01, hs3_l0]
  have hs4_l1 : s4.last p1 = P.a := by simp [s4, s3, s2]
  have hs4_now : s4.now = P.a := rfl
  -- s5: tick to t = 2 * a
  have hstep5 : Step P s4 (.tick (2 * P.a)) { s4 with now := 2 * P.a } := by
    refine Step.tick s4 (2 * P.a) (by linarith [P.ha]) ?_
    intro j hj
    by_cases hj0 : j = p0
    · subst hj0; linarith [P.hab]
    · by_cases hj1 : j = p1
      · subst hj1; linarith [P.hab]
      · have := hs4_rem j hj0 hj1; simp [this] at hj
  let s5 : State n := { s4 with now := 2 * P.a }
  have hr5 : Reachable P s5 := .step hr4 hstep5
  -- s6: p1 polls empty at t = 2 * a -> poised (ordered before p0's write at the same time)
  have hstep6 : Step P s5 (.proc p1)
      { core := pureStep P.k s5.core p1
        now := s5.now
        last := Function.update s5.last p1 s5.now } :=
    Step.proc s5 p1 (fun _ => by simp [s5, hs4_l1]; linarith)
  let s6 : State n :=
    { core := pureStep P.k s5.core p1
      now := s5.now
      last := Function.update s5.last p1 s5.now }
  have hr6 : Reachable P s6 := .step hr5 hstep6
  have hs6_0 : s6.core.pc p0 = .poised := by
    simp [s6, s5, pureStep, hs4_1, hs4_x, h01, hs4_0]
  have hs6_1 : s6.core.pc p1 = .poised := by
    simp [s6, s5, pureStep, hs4_1, hs4_x]
  have hs6_rem : ∀ j, j ≠ p0 → j ≠ p1 → s6.core.pc j = .rem := by
    intro j hj0 hj1
    simp [s6, s5, pureStep, hs4_1, hs4_x, hj1, hs4_rem j hj0 hj1]
  have hs6_l0 : s6.last p0 = P.a := by simp [s6, s5, h01, hs4_l0]
  have hs6_l1 : s6.last p1 = 2 * P.a := by simp [s6, s5]
  -- s7: p0 writes x := some p0 at t = 2 * a -> delay (k - 1)
  have hstep7 : Step P s6 (.proc p0)
      { core := pureStep P.k s6.core p0
        now := s6.now
        last := Function.update s6.last p0 s6.now } :=
    Step.proc s6 p0 (fun _ => by simp [s6, s5]; linarith)
  let s7 : State n :=
    { core := pureStep P.k s6.core p0
      now := s6.now
      last := Function.update s6.last p0 s6.now }
  have hr7 : Reachable P s7 := .step hr6 hstep7
  have hs7_x : s7.core.x = some p0 := by simp [s7, pureStep, hs6_0]
  have hs7_0 : s7.core.pc p0 = .delay (P.k - 1) := by simp [s7, pureStep, hs6_0]
  have hs7_1 : s7.core.pc p1 = .poised := by
    simp [s7, pureStep, hs6_0, h01.symm, hs6_1]
  have hs7_rem : ∀ j, j ≠ p0 → j ≠ p1 → s7.core.pc j = .rem := by
    intro j hj0 hj1
    simp [s7, pureStep, hs6_0, hj0, hs6_rem j hj0 hj1]
  have hs7_l0 : s7.last p0 = s7.now := by simp [s7]
  have hs7_l1 : s7.last p1 = 2 * P.a := by simp [s7, h01.symm, hs6_l1]
  have hs7_now : s7.now = 2 * P.a := rfl
  have hs7_bound : s7.now + ((P.k - 1 + 1 : ℕ) : ℝ) * P.a ≤ s7.last p1 + P.b := by
    rw [P.k_sub_one_add_one, hs7_now, hs7_l1]
    linarith
  -- s8: p0 completes its k - 1 no-op steps while p1 remains poised
  obtain ⟨s8, hsteps8, hs8_x, hs8_0, hs8_1, hs8_rem, hs8_l0, hs8_l1, hs8_now⟩ :=
    delay_walk_with_poised p0 p1 h01 (P.k - 1) s7 hs7_x hs7_0 hs7_1 hs7_rem hs7_l0 hs7_bound
  have hr8 : Reachable P s8 := hr7.of_steps hsteps8
  have hk_add : (((P.k - 1 : ℕ) : ℝ) + 1) = (P.k : ℝ) := by
    exact_mod_cast P.k_sub_one_add_one
  have hs8_next_now : s8.now + P.a = 2 * P.a + (P.k : ℝ) * P.a := by
    calc
      s8.now + P.a = (2 * P.a + ((P.k - 1 : ℕ) : ℝ) * P.a) + P.a := by rw [hs8_now, hs7_now]
      _ = 2 * P.a + (((P.k - 1 : ℕ) : ℝ) + 1) * P.a := by ring
      _ = 2 * P.a + (P.k : ℝ) * P.a := by rw [hk_add]
  -- s9: tick to t = 2 * a + k * a (≤ 2 * a + b = s8.last p1 + b)
  have hstep9 : Step P s8 (.tick (s8.now + P.a)) { s8 with now := s8.now + P.a } := by
    refine Step.tick s8 (s8.now + P.a) (by linarith [P.ha]) ?_
    intro j hj
    by_cases hj0 : j = p0
    · subst hj0; linarith [P.hab]
    · by_cases hj1 : j = p1
      · subst hj1; rw [hs8_next_now, hs8_l1, hs7_l1]; linarith
      · have := hs8_rem j hj0 hj1; simp [this] at hj
  let s9 : State n := { s8 with now := s8.now + P.a }
  have hr9 : Reachable P s9 := .step hr8 hstep9
  -- s10: p0 executes testOk at t = 2 * a + k * a -> ready
  have hstep10 : Step P s9 (.proc p0)
      { core := pureStep P.k s9.core p0
        now := s9.now
        last := Function.update s9.last p0 s9.now } :=
    Step.proc s9 p0 (fun _ => by simp [s9, hs8_l0])
  let s10 : State n :=
    { core := pureStep P.k s9.core p0
      now := s9.now
      last := Function.update s9.last p0 s9.now }
  have hr10 : Reachable P s10 := .step hr9 hstep10
  have hs10_0 : s10.core.pc p0 = .ready := by
    simp [s10, s9, pureStep, hs8_0, hs8_x]
  have hs10_1 : s10.core.pc p1 = .poised := by
    simp [s10, s9, pureStep, hs8_0, hs8_x, h01.symm, hs8_1]
  have hs10_rem : ∀ j, j ≠ p0 → j ≠ p1 → s10.core.pc j = .rem := by
    intro j hj0 hj1
    simp [s10, s9, pureStep, hs8_0, hs8_x, hj0, hs8_rem j hj0 hj1]
  have hs10_l0 : s10.last p0 = s10.now := by simp [s10]
  have hs10_l1 : s10.last p1 = 2 * P.a := by simp [s10, s9, h01.symm, hs8_l1, hs7_l1]
  have hs10_now : s10.now = 2 * P.a + (P.k : ℝ) * P.a := hs8_next_now
  -- s11: p1 writes x := some p1 at the SAME timestamp t = 2 * a + k * a!
  have hka : P.a ≤ (P.k : ℝ) * P.a := by
    have := mul_le_mul_of_nonneg_right P.one_le_k_real (le_of_lt P.ha)
    linarith
  have hstep11 : Step P s10 (.proc p1)
      { core := pureStep P.k s10.core p1
        now := s10.now
        last := Function.update s10.last p1 s10.now } :=
    Step.proc s10 p1 (fun _ => by rw [hs10_l1, hs10_now]; linarith)
  let s11 : State n :=
    { core := pureStep P.k s10.core p1
      now := s10.now
      last := Function.update s10.last p1 s10.now }
  have hr11 : Reachable P s11 := .step hr10 hstep11
  have hs11_x : s11.core.x = some p1 := by simp [s11, pureStep, hs10_1]
  have hs11_0 : s11.core.pc p0 = .ready := by
    simp [s11, pureStep, hs10_1, h01, hs10_0]
  have hs11_1 : s11.core.pc p1 = .delay (P.k - 1) := by
    simp [s11, pureStep, hs10_1]
  have hs11_rem : ∀ j, j ≠ p0 → j ≠ p1 → s11.core.pc j = .rem := by
    intro j hj0 hj1
    simp [s11, pureStep, hs10_1, hj1, hs10_rem j hj0 hj1]
  have hs11_l0 : s11.last p0 = s11.now := by simp [s11, h01, hs10_l0]
  have hs11_l1 : s11.last p1 = s11.now := by simp [s11]
  -- s12: tick by a so p0 can enter crit
  have hstep12 : Step P s11 (.tick (s11.now + P.a)) { s11 with now := s11.now + P.a } := by
    refine Step.tick s11 (s11.now + P.a) (by linarith [P.ha]) ?_
    intro j hj
    by_cases hj0 : j = p0
    · subst hj0; linarith [P.hab]
    · by_cases hj1 : j = p1
      · subst hj1; linarith [P.hab]
      · have := hs11_rem j hj0 hj1; simp [this] at hj
  let s12 : State n := { s11 with now := s11.now + P.a }
  have hr12 : Reachable P s12 := .step hr11 hstep12
  -- s13: p0 enters crit -> user-controlled, no further deadlines for p0
  have hstep13 : Step P s12 (.proc p0)
      { core := pureStep P.k s12.core p0
        now := s12.now
        last := Function.update s12.last p0 s12.now } :=
    Step.proc s12 p0 (fun _ => by simp [s12, hs11_l0])
  let s13 : State n :=
    { core := pureStep P.k s12.core p0
      now := s12.now
      last := Function.update s12.last p0 s12.now }
  have hr13 : Reachable P s13 := .step hr12 hstep13
  have hs13_x : s13.core.x = some p1 := by simp [s13, s12, pureStep, hs11_0, hs11_x]
  have hs13_0 : s13.core.pc p0 = .crit := by simp [s13, s12, pureStep, hs11_0]
  have hs13_1 : s13.core.pc p1 = .delay (P.k - 1) := by
    simp [s13, s12, pureStep, hs11_0, h01.symm, hs11_1]
  have hs13_rem : ∀ j, j ≠ p0 → j ≠ p1 → s13.core.pc j = .rem := by
    intro j hj0 hj1
    simp [s13, s12, pureStep, hs11_0, hj0, hs11_rem j hj0 hj1]
  have hs13_l1 : s13.last p1 + P.a ≤ s13.now := by
    simp [s13, s12, h01.symm, hs11_l1]
  -- s14: p1 runs its remaining k - 1 no-ops, passes testOk, and enters crit while p0 stays in crit
  obtain ⟨sFinal, hstepsFinal, h0Final, h1Final⟩ :=
    solo_delay_to_crit p0 p1 h01 (P.k - 1) s13 hs13_x hs13_0 hs13_1 hs13_rem hs13_l1
  exact ⟨sFinal, hr13.of_steps hstepsFinal, p0, p1, h01, h0Final, h1Final⟩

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

end NegativeControl

end DistributedAlgorithms.SharedMemory.Fischer

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import DistributedAlgorithms.MutualExclusion.Model

/-!
# Timed One-Register Mutual Exclusion Lower Bound

This module establishes the two-process mutual exclusion lower bound for a single atomic
multi-writer read/write register in a real-time model with step-time bounds
`0 < lower ≤ upper`: no protocol satisfying mutual exclusion on all legal finite timed
prefixes and basic local/user enabledness can guarantee an inclusive trying-region elapsed
deadline of `(upper / lower) * upper` across all time-divergent admissible executions.
This is Lynch, Distributed Algorithms, §24.4.1, Theorem 24.6.

## Main Results

* `replay_solo_trace`: Replays any untimed controlled solo trace at any admissible fixed
  step duration `d ∈ [lower, upper]` inside a combined two-process timed execution prefix,
  with exact timestamp correspondence `scheduleSolo_getElem`.
* `slow_solo_witness`: Explicitly constructs a time-divergent slow solo execution (step gap
  `upper`) for each process from `CtrlEnabled` and `UserEnabled`, and extracts its minimal
  solo-to-grant trace bounded by the given progress deadline.
* `solo_to_grant_has_write`: Shows that mutual exclusion forces the first process's
  solo-to-grant trace to perform at least one write.
* `first_write_measured_splice`: Splits the first trace immediately before its first write,
  runs the second process to its critical region at step gap `lower` within the first
  process's `[lower, upper]` window (ordering a fast grant at exact equality before the slow
  write), overwrites the register with the pending write, and completes the first trace to
  reach an unsafe simultaneous-critical state.
* `no_progress_at_ratio_bound`: Rules out inclusive elapsed trying deadline
  `(upper / lower) * upper`.
-/

namespace DistributedAlgorithms.SharedMemory.TimedOneRegisterLowerBound

universe u v

/-! ### Two-process indexing helpers -/

lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  have h : val = 0 ∨ val = 1 := by omega
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The other process in a two-process system. -/
def other (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

@[simp] lemma other_zero : other 0 = 1 := rfl
@[simp] lemma other_one : other 1 = 0 := rfl

lemma other_ne (i : Fin 2) : other i ≠ i := by
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> decide

lemma eq_or_eq_other (i k : Fin 2) : k = i ∨ k = other i := by
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    decide

/-- Update a two-process map at a single process index. -/
def setProc {α : Type*} (f : Fin 2 → α) (i : Fin 2) (x : α) : Fin 2 → α :=
  fun k => if k = i then x else f k

@[simp] lemma setProc_self {α : Type*} (f : Fin 2 → α) (i : Fin 2) (x : α) :
    setProc f i x i = x := by
  simp [setProc]

lemma setProc_ne {α : Type*} (f : Fin 2 → α) {i k : Fin 2} (h : k ≠ i) (x : α) :
    setProc f i x k = f k := by
  simp [setProc, h]

@[simp] lemma setProc_other {α : Type*} (f : Fin 2 → α) (i : Fin 2) (x : α) :
    setProc f i x (other i) = f (other i) :=
  setProc_ne f (other_ne i) x

@[simp] lemma setProc_zero_one {α : Type*} (f : Fin 2 → α) (x : α) :
    setProc f 0 x 1 = f 1 :=
  setProc_ne f (by decide) x

@[simp] lemma setProc_one_zero {α : Type*} (f : Fin 2 → α) (x : α) :
    setProc f 1 x 0 = f 0 :=
  setProc_ne f (by decide) x

@[simp] lemma setProc_setProc {α : Type*} (f : Fin 2 → α) (i : Fin 2) (x y : α) :
    setProc (setProc f i x) i y = setProc f i y := by
  funext k
  by_cases h : k = i
  · subst h
    simp [setProc]
  · simp [setProc, h]

/-! ### Mutual-exclusion regions, actions, and untimed one-register protocol semantics -/

abbrev Region := DistributedAlgorithms.MutualExclusion.Region

/-- `trying` and `exit` are controlled by the protocol; `remainder` and `critical` are under
user control. -/
def Region.isControlled : Region → Bool
  | .remainder => false
  | .trying => true
  | .critical => false
  | .exit => true

/-- Process actions in a one-register atomic read/write mutual exclusion protocol.
No action carries or depends on a clock value. -/
inductive Action (Local : Type u) (Reg : Type v) where
  | request (s' : Local)
  | read (v : Reg) (s' : Local)
  | write (s' : Local) (v' : Reg)
  | internal (s' : Local)
  | grant (s' : Local)
  | release (s' : Local)
  | ret (s' : Local)

/-- Whether an action is controlled by the protocol (as opposed to user `request`/`release`). -/
def Action.isControlled {Local : Type u} {Reg : Type v} : Action Local Reg → Bool
  | .request _ => false
  | .release _ => false
  | .read _ _ => true
  | .write _ _ => true
  | .internal _ => true
  | .grant _ => true
  | .ret _ => true

def Action.isWrite {Local : Type u} {Reg : Type v} : Action Local Reg → Bool
  | .write _ _ => true
  | _ => false

def Action.isGrant {Local : Type u} {Reg : Type v} : Action Local Reg → Bool
  | .grant _ => true
  | _ => false

/-- General nondeterministic two-process protocol over one atomic multi-writer read/write
register with no clock access. Only `readStep` depends on the prior register value; `writeStep`
updates the local state and register independently of the prior register value; all other
transitions are register-independent and leave the register unchanged. -/
structure Protocol (Local : Type u) (Reg : Type v) where
  initLocal : Fin 2 → Local
  initReg : Reg
  requestStep : Fin 2 → Local → Local → Prop
  readStep : Fin 2 → Region → Local → Reg → Local → Prop
  writeStep : Fin 2 → Region → Local → Local → Reg → Prop
  internalStep : Fin 2 → Region → Local → Local → Prop
  grantStep : Fin 2 → Local → Local → Prop
  releaseStep : Fin 2 → Local → Local → Prop
  returnStep : Fin 2 → Local → Local → Prop

/-- Single-process untimed operational semantics enforcing exact region transitions and
register-access restrictions. -/
inductive LocalStep {Local : Type u} {Reg : Type v} (P : Protocol Local Reg) (i : Fin 2) :
    Region → Local → Reg → Action Local Reg → Region → Local → Reg → Prop where
  | request {s s' : Local} {v : Reg} :
      P.requestStep i s s' →
      LocalStep P i .remainder s v (.request s') .trying s' v
  | read {r : Region} {s s' : Local} {v : Reg} :
      r.isControlled = true →
      P.readStep i r s v s' →
      LocalStep P i r s v (.read v s') r s' v
  | write {r : Region} {s s' : Local} {v v' : Reg} :
      r.isControlled = true →
      P.writeStep i r s s' v' →
      LocalStep P i r s v (.write s' v') r s' v'
  | internal {r : Region} {s s' : Local} {v : Reg} :
      r.isControlled = true →
      P.internalStep i r s s' →
      LocalStep P i r s v (.internal s') r s' v
  | grant {s s' : Local} {v : Reg} :
      P.grantStep i s s' →
      LocalStep P i .trying s v (.grant s') .critical s' v
  | release {s s' : Local} {v : Reg} :
      P.releaseStep i s s' →
      LocalStep P i .critical s v (.release s') .exit s' v
  | ret {s s' : Local} {v : Reg} :
      P.returnStep i s s' →
      LocalStep P i .exit s v (.ret s') .remainder s' v

lemma LocalStep.reg_eq_of_not_write {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {r r' : Region} {s s' : Local} {v v' : Reg} {a : Action Local Reg}
    (h : LocalStep P i r s v a r' s' v') (hnw : a.isWrite = false) :
    v' = v := by
  cases h with
  | write _ _ => simp [Action.isWrite] at hnw
  | request _ | read _ _ | internal _ _ | grant _ | release _ | ret _ => rfl

lemma LocalStep.write_overwrite {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {r r' : Region} {s s' sw : Local} {v v' vw : Reg}
    (h : LocalStep P i r s v (.write sw vw) r' s' v') (u : Reg) :
    LocalStep P i r s u (.write sw vw) r' s' v' := by
  cases h with
  | write hrc hws => exact .write hrc hws

lemma LocalStep.isControlled_iff {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {r r' : Region} {s s' : Local} {v v' : Reg} {a : Action Local Reg}
    (h : LocalStep P i r s v a r' s' v') :
    a.isControlled = r.isControlled := by
  cases h with
  | request _ => rfl
  | read hrc _ => simpa [Action.isControlled] using hrc.symm
  | write hrc _ => simpa [Action.isControlled] using hrc.symm
  | internal hrc _ => simpa [Action.isControlled] using hrc.symm
  | grant _ => rfl
  | release _ => rfl
  | ret _ => rfl

lemma LocalStep.from_remainder {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {s s' : Local} {v v' : Reg} {a : Action Local Reg} {r' : Region}
    (h : LocalStep P i .remainder s v a r' s' v') :
    a = .request s' ∧ r' = .trying ∧ v' = v ∧ P.requestStep i s s' := by
  cases h with
  | request hreq => exact ⟨rfl, rfl, rfl, hreq⟩
  | read hrc _ | write hrc _ | internal hrc _ =>
    simp [Region.isControlled] at hrc

lemma LocalStep.stay_trying {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {s s' : Local} {v v' : Reg} {a : Action Local Reg} {r' : Region}
    (h : LocalStep P i .trying s v a r' s' v') (hng : a.isGrant = false) :
    r' = .trying := by
  cases h with
  | read _ _ | write _ _ | internal _ _ => rfl
  | grant _ => simp [Action.isGrant] at hng

lemma LocalStep.grant_region {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {r r' : Region} {s s' : Local} {v v' : Reg} {a : Action Local Reg}
    (h : LocalStep P i r s v a r' s' v') (hg : a.isGrant = true) :
    r = .trying ∧ r' = .critical := by
  cases h with
  | grant _ => exact ⟨rfl, rfl⟩
  | request _ | read _ _ | write _ _ | internal _ _ | release _ | ret _ =>
    simp [Action.isGrant] at hg

/-- List-indexed untimed solo execution trace of a single process. -/
inductive SoloTrace {Local : Type u} {Reg : Type v} (P : Protocol Local Reg) (i : Fin 2) :
    Region → Local → Reg → List (Action Local Reg) → Region → Local → Reg → Prop where
  | nil {r : Region} {s : Local} {v : Reg} :
      SoloTrace P i r s v [] r s v
  | cons {r₁ r₂ r₃ : Region} {s₁ s₂ s₃ : Local} {v₁ v₂ v₃ : Reg}
      {a : Action Local Reg} {tr : List (Action Local Reg)} :
      LocalStep P i r₁ s₁ v₁ a r₂ s₂ v₂ →
      SoloTrace P i r₂ s₂ v₂ tr r₃ s₃ v₃ →
      SoloTrace P i r₁ s₁ v₁ (a :: tr) r₃ s₃ v₃

lemma SoloTrace.reg_eq_of_no_write {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {r r' : Region} {s s' : Local} {v v' : Reg} {tr : List (Action Local Reg)}
    (h : SoloTrace P i r s v tr r' s' v') (hnw : ∀ a ∈ tr, a.isWrite = false) :
    v' = v := by
  induction h with
  | nil => rfl
  | @cons r₁ r₂ r₃ s₁ s₂ s₃ v₁ v₂ v₃ a rest hstep hrest ih =>
    have haw : a.isWrite = false := hnw a (by simp)
    have hv : v₂ = v₁ := hstep.reg_eq_of_not_write haw
    have hrest_nw : ∀ b ∈ rest, b.isWrite = false := fun b hb => hnw b (by simp [hb])
    rw [ih hrest_nw, hv]

/-- Split any solo trace containing a write immediately before its first write. -/
theorem SoloTrace.split_first_write {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {i : Fin 2} {r r' : Region} {s s' : Local} {v v' : Reg} {tr : List (Action Local Reg)}
    (h : SoloTrace P i r s v tr r' s' v')
    (hw : ∃ a ∈ tr, a.isWrite = true) :
    ∃ (pre : List (Action Local Reg)) (r_mid : Region) (s_mid s_after : Local)
      (v_after : Reg) (suf : List (Action Local Reg)),
      tr = pre ++ .write s_after v_after :: suf ∧
      (∀ a ∈ pre, a.isWrite = false) ∧
      SoloTrace P i r s v pre r_mid s_mid v ∧
      LocalStep P i r_mid s_mid v (.write s_after v_after) r_mid s_after v_after ∧
      SoloTrace P i r_mid s_after v_after suf r' s' v' := by
  induction h with
  | nil =>
    rcases hw with ⟨a, ha, _⟩
    simp at ha
  | @cons r₁ r₂ r₃ s₁ s₂ s₃ v₁ v₂ v₃ a rest hstep hrest ih =>
    by_cases haw : a.isWrite = true
    · cases a with
      | write sw vw =>
        cases hstep with
        | write hrc hws =>
          exact ⟨[], r₁, s₁, s₂, v₂, rest, rfl,
            fun _ hx => by simp at hx,
            .nil, .write hrc hws, hrest⟩
      | request _ | read _ _ | internal _ | grant _ | release _ | ret _ =>
        simp [Action.isWrite] at haw
    · have haw' : a.isWrite = false := by
        cases ha : a.isWrite
        · rfl
        · exact absurd ha haw
      have hv : v₂ = v₁ := hstep.reg_eq_of_not_write haw'
      have hw_rest : ∃ b ∈ rest, b.isWrite = true := by
        rcases hw with ⟨b, hb, hbw⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd hbw haw
        · exact ⟨b, hb', hbw⟩
      obtain ⟨pre, r_mid, s_mid, s_after, v_after, suf, htr, hpre_nw, hpre, hwrite, hsuf⟩ :=
        ih hw_rest
      subst hv
      refine ⟨a :: pre, r_mid, s_mid, s_after, v_after, suf, ?_, ?_, .cons hstep hpre,
        hwrite, hsuf⟩
      · simp [htr]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact haw'
        · exact hpre_nw b hb'

/-! ### Timed system state, finite prefixes, and time-divergent executions -/

/-- Combined two-process timed state with explicit regions, last event timestamp per process,
and current global timestamp. -/
structure TimedState (Local : Type u) (Reg : Type v) where
  region : Fin 2 → Region
  loc : Fin 2 → Local
  reg : Reg
  time : ℝ
  lastTime : Fin 2 → ℝ

/-- Fixed all-remainder initial timed state at time `0`. -/
def initTimedState {Local : Type u} {Reg : Type v} (P : Protocol Local Reg) :
    TimedState Local Reg where
  region := fun _ => .remainder
  loc := P.initLocal
  reg := P.initReg
  time := 0
  lastTime := fun _ => 0

/-- A timestamped action event in a two-process execution prefix. -/
abbrev TimedEvent (Local : Type u) (Reg : Type v) := Fin 2 × Action Local Reg × ℝ

/-- Legal timed transition:
* timestamps are nondecreasing (`σ.time ≤ t`, allowing simultaneous events in either order);
* the upper deadline `lastTime k + upper` is respected at `t` for every controlled process `k`
  (both actor and non-actor);
* any controlled action respects the closed lower bound `lastTime i + lower ≤ t`;
* the actor performs a legal untimed `LocalStep` and updates its `lastTime` to `t`. -/
def TimedStep {Local : Type u} {Reg : Type v} (P : Protocol Local Reg) (lower upper : ℝ)
    (σ : TimedState Local Reg) (i : Fin 2) (a : Action Local Reg) (t : ℝ)
    (σ' : TimedState Local Reg) : Prop :=
  σ.time ≤ t ∧
  (∀ k : Fin 2, (σ.region k).isControlled = true → t ≤ σ.lastTime k + upper) ∧
  (a.isControlled = true → σ.lastTime i + lower ≤ t) ∧
  ∃ r' s' v',
    LocalStep P i (σ.region i) (σ.loc i) σ.reg a r' s' v' ∧
    σ' = {
      region := setProc σ.region i r'
      loc := setProc σ.loc i s'
      reg := v'
      time := t
      lastTime := setProc σ.lastTime i t
    }

/-- Legal finite timed execution prefixes. -/
inductive TimedRun {Local : Type u} {Reg : Type v} (P : Protocol Local Reg) (lower upper : ℝ) :
    TimedState Local Reg → List (TimedEvent Local Reg) → TimedState Local Reg → Prop where
  | nil (σ : TimedState Local Reg) :
      TimedRun P lower upper σ [] σ
  | cons {σ₁ σ₂ σ₃ : TimedState Local Reg} {i : Fin 2} {a : Action Local Reg} {t : ℝ}
      {es : List (TimedEvent Local Reg)} :
      TimedStep P lower upper σ₁ i a t σ₂ →
      TimedRun P lower upper σ₂ es σ₃ →
      TimedRun P lower upper σ₁ ((i, a, t) :: es) σ₃

lemma TimedRun.single {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper : ℝ} {σ₁ σ₂ : TimedState Local Reg} {i : Fin 2}
    {a : Action Local Reg} {t : ℝ}
    (h : TimedStep P lower upper σ₁ i a t σ₂) :
    TimedRun P lower upper σ₁ [(i, a, t)] σ₂ :=
  .cons h (.nil σ₂)

lemma TimedRun.trans {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper : ℝ} {σ₁ σ₂ σ₃ : TimedState Local Reg}
    {es₁ es₂ : List (TimedEvent Local Reg)}
    (h₁ : TimedRun P lower upper σ₁ es₁ σ₂)
    (h₂ : TimedRun P lower upper σ₂ es₂ σ₃) :
    TimedRun P lower upper σ₁ (es₁ ++ es₂) σ₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- An infinite time-divergent admissible timed execution starting from `initTimedState P`. -/
structure TimedExec {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (lower upper : ℝ) where
  state : ℕ → TimedState Local Reg
  actor : ℕ → Fin 2
  action : ℕ → Action Local Reg
  time : ℕ → ℝ
  init : state 0 = initTimedState P
  step : ∀ n : ℕ, TimedStep P lower upper (state n) (actor n) (action n) (time n) (state (n + 1))
  divergent : ∀ T : ℝ, ∃ n : ℕ, T ≤ (state n).time

/-- The first `n` timed events of an infinite execution. -/
def TimedExec.prefixEvents {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper : ℝ} (E : TimedExec P lower upper) : ℕ → List (TimedEvent Local Reg)
  | 0 => []
  | n + 1 => E.prefixEvents n ++ [(E.actor n, E.action n, E.time n)]

/-- Every finite prefix of an infinite admissible execution is a legal `TimedRun`. -/
theorem TimedExec.prefix_timedRun {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper : ℝ} (E : TimedExec P lower upper) (n : ℕ) :
    TimedRun P lower upper (initTimedState P) (E.prefixEvents n) (E.state n) := by
  induction n with
  | zero =>
    rw [E.init]
    exact .nil _
  | succ n ih =>
    exact ih.trans (.single (E.step n))

/-! ### Enabledness, safety, and bounded progress specifications -/

/-- Controlled-region enabledness: in `trying` or `exit`, every process has an enabled local
step for every register value. -/
def CtrlEnabled {Local : Type u} {Reg : Type v} (P : Protocol Local Reg) : Prop :=
  ∀ (i : Fin 2) (r : Region) (s : Local) (v : Reg),
    r.isControlled = true →
    ∃ (a : Action Local Reg) (r' : Region) (s' : Local) (v' : Reg),
      LocalStep P i r s v a r' s' v'

/-- Input/user enabledness: users may always `request` from `remainder` and `release` from
`critical`. -/
def UserEnabled {Local : Type u} {Reg : Type v} (P : Protocol Local Reg) : Prop :=
  (∀ (i : Fin 2) (s : Local), ∃ s' : Local, P.requestStep i s s') ∧
  (∀ (i : Fin 2) (s : Local), ∃ s' : Local, P.releaseStep i s s')

/-- Safety: no reachable finite timed prefix from `initTimedState P` puts both processes in
`critical` simultaneously. -/
def MutualExclusion {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (lower upper : ℝ) : Prop :=
  ∀ (es : List (TimedEvent Local Reg)) (σ : TimedState Local Reg),
    TimedRun P lower upper (initTimedState P) es σ →
    ¬ (σ.region 0 = .critical ∧ σ.region 1 = .critical)

/-- If a contender is trying and the critical region is empty, some process
enters within the inclusive elapsed time bound. The process that enters may
differ from the original contender. -/
def BoundedProgress {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (lower upper bound : ℝ) : Prop :=
  ∀ (E : TimedExec P lower upper) (k : ℕ) (i : Fin 2),
    (E.state k).region i = .trying →
    (∀ p, (E.state k).region p ≠ .critical) →
    ∃ j : ℕ, k ≤ j ∧ (E.action j).isGrant = true ∧
      E.time j - (E.state k).time ≤ bound

/-! ### Fixed-duration solo scheduler and replay correspondence -/

/-- Assigns fixed-duration timestamps `t₀ + d, t₀ + 2*d, ..., t₀ + m*d` to a solo action list. -/
def scheduleSolo {Local : Type u} {Reg : Type v} (i : Fin 2) (d t₀ : ℝ) :
    List (Action Local Reg) → List (TimedEvent Local Reg)
  | [] => []
  | a :: rest => (i, a, t₀ + d) :: scheduleSolo i d (t₀ + d) rest

lemma scheduleSolo_length {Local : Type u} {Reg : Type v} (i : Fin 2) (d t₀ : ℝ)
    (tr : List (Action Local Reg)) :
    (scheduleSolo i d t₀ tr).length = tr.length := by
  induction tr generalizing t₀ with
  | nil => rfl
  | cons a rest ih => simp [scheduleSolo, ih]

/-- Exact elementwise correspondence between `scheduleSolo` and the fixed-rate timestamp formula
`t₀ + (k + 1) * d`. -/
theorem scheduleSolo_getElem {Local : Type u} {Reg : Type v} (i : Fin 2) (d t₀ : ℝ)
    (tr : List (Action Local Reg)) (k : ℕ) (hk : k < tr.length) :
    (scheduleSolo i d t₀ tr)[k]'(by rw [scheduleSolo_length]; exact hk) =
      (i, tr[k]'hk, t₀ + ((k + 1 : ℕ) : ℝ) * d) := by
  induction tr generalizing t₀ k with
  | nil => cases hk
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [scheduleSolo, List.getElem_cons_zero]
      exact congrArg (fun t => (i, a, t)) (by push_cast; ring)
    | succ k =>
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      simp only [scheduleSolo, List.getElem_cons_succ]
      rw [ih (t₀ + d) k hk']
      exact congrArg (fun t => (i, rest[k]'hk', t)) (by push_cast; ring)

/-- Replays any controlled untimed solo trace of process `i` at fixed step duration
`d ∈ [lower, upper]` inside a combined two-process state, provided the final timestamp
`t₀ + tr.length * d` respects the non-actor's upper deadline whenever the non-actor is in a
controlled region. -/
theorem replay_solo_trace {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper d : ℝ}
    (hd_pos : 0 < d) (hd_low : lower ≤ d) (hd_up : d ≤ upper)
    {i : Fin 2} {r r' : Region} {s s' : Local} {v v' : Reg}
    {tr : List (Action Local Reg)}
    (hSolo : SoloTrace P i r s v tr r' s' v')
    (hCtrl : ∀ a ∈ tr, a.isControlled = true)
    (σ : TimedState Local Reg) (t₀ : ℝ)
    (hregi : σ.region i = r)
    (hloci : σ.loc i = s)
    (hreg : σ.reg = v)
    (htime : σ.time = t₀)
    (hlast : σ.lastTime i = t₀)
    (hNonActor : (σ.region (other i)).isControlled = true →
      t₀ + (tr.length : ℝ) * d ≤ σ.lastTime (other i) + upper) :
    ∃ σ' : TimedState Local Reg,
      TimedRun P lower upper σ (scheduleSolo i d t₀ tr) σ' ∧
      σ'.region i = r' ∧
      σ'.loc i = s' ∧
      σ'.region (other i) = σ.region (other i) ∧
      σ'.loc (other i) = σ.loc (other i) ∧
      σ'.reg = v' ∧
      σ'.time = t₀ + (tr.length : ℝ) * d ∧
      σ'.lastTime i = t₀ + (tr.length : ℝ) * d ∧
      σ'.lastTime (other i) = σ.lastTime (other i) := by
  induction hSolo generalizing σ t₀ with
  | nil =>
    refine ⟨σ, .nil σ, hregi, hloci, rfl, rfl, hreg, ?_, ?_, rfl⟩
    · simp [htime]
    · simp [hlast]
  | @cons r₁ r₂ r₃ s₁ s₂ s₃ v₁ v₂ v₃ a rest hstep hrest ih =>
    have hrestCtrl : ∀ b ∈ rest, b.isControlled = true :=
      fun b hb => hCtrl b (by simp [hb])
    let σ₂ : TimedState Local Reg := {
      region := setProc σ.region i r₂
      loc := setProc σ.loc i s₂
      reg := v₂
      time := t₀ + d
      lastTime := setProc σ.lastTime i (t₀ + d)
    }
    have hmul : ((a :: rest).length : ℝ) * d = (rest.length : ℝ) * d + d := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    have hstepTimed : TimedStep P lower upper σ i a (t₀ + d) σ₂ := by
      refine ⟨by linarith, ?_, ?_, r₂, s₂, v₂, ?_, rfl⟩
      · intro k hk
        rcases eq_or_eq_other i k with rfl | rfl
        · linarith
        · have hna := hNonActor hk
          have hnonneg : (0 : ℝ) ≤ (rest.length : ℝ) * d :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt hd_pos)
          linarith
      · intro _
        linarith
      · rw [hregi, hloci, hreg]
        exact hstep
    have hna₂ : (σ₂.region (other i)).isControlled = true →
        (t₀ + d) + (rest.length : ℝ) * d ≤ σ₂.lastTime (other i) + upper := by
      intro hk
      have hk' : (σ.region (other i)).isControlled = true := by
        simpa [σ₂] using hk
      have hna := hNonActor hk'
      have hlastOther : σ₂.lastTime (other i) = σ.lastTime (other i) := by
        simp [σ₂]
      rw [hlastOther]
      linarith
    obtain ⟨σ', hrun, hr', hs', hro', hlo', hv', ht', hl', hlo_t'⟩ :=
      ih hrestCtrl σ₂ (t₀ + d) (by simp [σ₂]) (by simp [σ₂]) rfl rfl (by simp [σ₂]) hna₂
    refine ⟨σ', .cons hstepTimed hrun, hr', hs', ?_, ?_, hv', ?_, ?_, ?_⟩
    · simpa [σ₂] using hro'
    · simpa [σ₂] using hlo'
    · rw [ht']
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    · rw [hl']
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    · simpa [σ₂] using hlo_t'

/-! ### Explicit slow solo time-divergent execution and witness extraction -/

lemma exists_min_nat {Q : ℕ → Prop} (h : ∃ n : ℕ, Q n) :
    ∃ m : ℕ, Q m ∧ ∀ k : ℕ, k < m → ¬ Q k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, Q k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

lemma exists_local_step {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P)
    (i : Fin 2) (r : Region) (s : Local) (v : Reg) :
    ∃ step : Action Local Reg × Region × Local × Reg,
      LocalStep P i r s v step.1 step.2.1 step.2.2.1 step.2.2.2 := by
  cases r with
  | remainder =>
    obtain ⟨s', hs'⟩ := hUser.1 i s
    exact ⟨(.request s', .trying, s', v), .request hs'⟩
  | trying =>
    obtain ⟨a, r', s', v', h⟩ := hCtrl i .trying s v rfl
    exact ⟨(a, r', s', v'), h⟩
  | critical =>
    obtain ⟨s', hs'⟩ := hUser.2 i s
    exact ⟨(.release s', .exit, s', v), .release hs'⟩
  | exit =>
    obtain ⟨a, r', s', v', h⟩ := hCtrl i .exit s v rfl
    exact ⟨(a, r', s', v'), h⟩

noncomputable def chooseStep {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P)
    (i : Fin 2) (r : Region) (s : Local) (v : Reg) :
    Action Local Reg × Region × Local × Reg :=
  Classical.choose (exists_local_step P hCtrl hUser i r s v)

lemma chooseStep_spec {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P)
    (i : Fin 2) (r : Region) (s : Local) (v : Reg) :
    let st := chooseStep P hCtrl hUser i r s v
    LocalStep P i r s v st.1 st.2.1 st.2.2.1 st.2.2.2 :=
  Classical.choose_spec (exists_local_step P hCtrl hUser i r s v)

/-- Untimed infinite solo configuration sequence of process `i` starting from
`(.remainder, P.initLocal i, P.initReg)`. -/
noncomputable def soloCfg {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P) (i : Fin 2) :
    ℕ → Region × Local × Reg
  | 0 => (.remainder, P.initLocal i, P.initReg)
  | n + 1 =>
    let cur := soloCfg P hCtrl hUser i n
    let st := chooseStep P hCtrl hUser i cur.1 cur.2.1 cur.2.2
    (st.2.1, st.2.2.1, st.2.2.2)

noncomputable def soloAct {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P) (i : Fin 2) (n : ℕ) :
    Action Local Reg :=
  let cur := soloCfg P hCtrl hUser i n
  (chooseStep P hCtrl hUser i cur.1 cur.2.1 cur.2.2).1

lemma soloCfg_step {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P) (i : Fin 2) (n : ℕ) :
    LocalStep P i
      (soloCfg P hCtrl hUser i n).1
      (soloCfg P hCtrl hUser i n).2.1
      (soloCfg P hCtrl hUser i n).2.2
      (soloAct P hCtrl hUser i n)
      (soloCfg P hCtrl hUser i (n + 1)).1
      (soloCfg P hCtrl hUser i (n + 1)).2.1
      (soloCfg P hCtrl hUser i (n + 1)).2.2 :=
  chooseStep_spec P hCtrl hUser i
    (soloCfg P hCtrl hUser i n).1
    (soloCfg P hCtrl hUser i n).2.1
    (soloCfg P hCtrl hUser i n).2.2

/-- Slice `len` consecutive actions starting at index `start`. -/
def sliceActions {Local : Type u} {Reg : Type v} (f : ℕ → Action Local Reg) :
    ℕ → ℕ → List (Action Local Reg)
  | _, 0 => []
  | start, len + 1 => f start :: sliceActions f (start + 1) len

lemma sliceActions_length {Local : Type u} {Reg : Type v} (f : ℕ → Action Local Reg)
    (start len : ℕ) :
    (sliceActions f start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp [sliceActions, ih]

lemma sliceActions_mem {Local : Type u} {Reg : Type v} (f : ℕ → Action Local Reg)
    (start len : ℕ) {a : Action Local Reg} (ha : a ∈ sliceActions f start len) :
    ∃ k : ℕ, start ≤ k ∧ k < start + len ∧ a = f k := by
  induction len generalizing start with
  | zero => simp [sliceActions] at ha
  | succ len ih =>
    simp only [sliceActions] at ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨start, le_rfl, by omega, rfl⟩
    · obtain ⟨k, hk1, hk2, hfk⟩ := ih (start + 1) ha'
      exact ⟨k, by omega, by omega, hfk⟩

lemma soloCfg_slice_trace {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P) (i : Fin 2) (start len : ℕ) :
    SoloTrace P i
      (soloCfg P hCtrl hUser i start).1
      (soloCfg P hCtrl hUser i start).2.1
      (soloCfg P hCtrl hUser i start).2.2
      (sliceActions (soloAct P hCtrl hUser i) start len)
      (soloCfg P hCtrl hUser i (start + len)).1
      (soloCfg P hCtrl hUser i (start + len)).2.1
      (soloCfg P hCtrl hUser i (start + len)).2.2 := by
  induction len generalizing start with
  | zero => exact .nil
  | succ len ih =>
    have hstep := soloCfg_step P hCtrl hUser i start
    have hrest := ih (start + 1)
    have hidx : start + 1 + len = start + (len + 1) := by omega
    rw [hidx] at hrest
    exact .cons hstep hrest

/-- Timed state sequence for a slow solo execution of process `i` at maximum step gap `upper`.
Step `0` is `request i` at time `0`; step `n` occurs at time `n * upper`. -/
noncomputable def soloTimedState {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    (upper : ℝ) (hCtrl : CtrlEnabled P) (hUser : UserEnabled P) (i : Fin 2) :
    ℕ → TimedState Local Reg
  | 0 => initTimedState P
  | n + 1 =>
    let cfg := soloCfg P hCtrl hUser i (n + 1)
    { region := setProc (fun _ => .remainder) i cfg.1
      loc := setProc P.initLocal i cfg.2.1
      reg := cfg.2.2
      time := (n : ℝ) * upper
      lastTime := setProc (fun _ => 0) i ((n : ℝ) * upper) }

/-- Explicit time-divergent admissible solo execution of process `i` running at step gap
`upper`, independently of any progress assumption. -/
noncomputable def slowSoloExec {Local : Type u} {Reg : Type v} (P : Protocol Local Reg)
    {lower upper : ℝ} (hlow : 0 < lower) (hlu : lower ≤ upper)
    (hCtrl : CtrlEnabled P) (hUser : UserEnabled P) (i : Fin 2) :
    TimedExec P lower upper where
  state := soloTimedState P upper hCtrl hUser i
  actor := fun _ => i
  action := soloAct P hCtrl hUser i
  time := fun n => (n : ℝ) * upper
  init := rfl
  step := fun n => by
    have hup : 0 < upper := lt_of_lt_of_le hlow hlu
    cases n with
    | zero =>
      have hlocal := soloCfg_step P hCtrl hUser i 0
      refine ⟨by simp [soloTimedState, initTimedState], ?_, ?_,
        (soloCfg P hCtrl hUser i 1).1,
        (soloCfg P hCtrl hUser i 1).2.1,
        (soloCfg P hCtrl hUser i 1).2.2, ?_, ?_⟩
      · intro k hk
        simp [soloTimedState, initTimedState, Region.isControlled] at hk
      · intro ha
        rw [hlocal.isControlled_iff] at ha
        simp [soloCfg, Region.isControlled] at ha
      · simpa [soloTimedState, initTimedState, soloCfg] using hlocal
      · rfl
    | succ k =>
      have hlocal := soloCfg_step P hCtrl hUser i (k + 1)
      refine ⟨?_, ?_, ?_,
        (soloCfg P hCtrl hUser i (k + 2)).1,
        (soloCfg P hCtrl hUser i (k + 2)).2.1,
        (soloCfg P hCtrl hUser i (k + 2)).2.2, ?_, ?_⟩
      · simp only [soloTimedState, Nat.cast_add, Nat.cast_one]
        linarith
      · intro j hj
        rcases eq_or_eq_other i j with rfl | rfl
        · simp only [soloTimedState, setProc_self, Nat.cast_add, Nat.cast_one]
          linarith
        · simp [soloTimedState, Region.isControlled] at hj
      · intro _
        simp only [soloTimedState, setProc_self, Nat.cast_add, Nat.cast_one]
        linarith
      · simpa [soloTimedState] using hlocal
      · simp only [soloTimedState, setProc_setProc]
  divergent := fun T => by
    have hup : 0 < upper := lt_of_lt_of_le hlow hlu
    obtain ⟨k, hk⟩ := exists_nat_gt (T / upper)
    refine ⟨k + 1, ?_⟩
    change T ≤ (k : ℝ) * upper
    have hmul : (T / upper) * upper < (k : ℝ) * upper :=
      mul_lt_mul_of_pos_right hk hup
    have hdiv : (T / upper) * upper = T := by
      have hne : upper ≠ 0 := ne_of_gt hup
      field_simp
    linarith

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

/-! ### Ordered-field bound conversion and splice lemmas -/

/-- If a slow solo trace of `m` steps finishes by `(upper / lower) * upper`, then running the
same `m` steps at speed `lower` finishes by `upper`. -/
lemma step_count_fast_bound {lower upper : ℝ} (hlow : 0 < lower) (hlu : lower ≤ upper)
    {m : ℕ} (h : (m : ℝ) * upper ≤ (upper / lower) * upper) :
    (m : ℝ) * lower ≤ upper := by
  have hup : 0 < upper := lt_of_lt_of_le hlow hlu
  have hmq : (m : ℝ) ≤ upper / lower := le_of_mul_le_mul_right h hup
  have hmul : (m : ℝ) * lower ≤ (upper / lower) * lower :=
    mul_le_mul_of_nonneg_right hmq (le_of_lt hlow)
  have hdiv : (upper / lower) * lower = upper := by
    have hne : lower ≠ 0 := ne_of_gt hlow
    field_simp
  linarith

/-- If process `0` reaches `critical` via a write-free controlled solo trace, running process `1`
from the unchanged register while process `0` stays in `critical` violates mutual exclusion. -/
theorem no_write_splice {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper : ℝ} (hlow : 0 < lower) (hlu : lower ≤ upper)
    {s_req0 s_end0 s_req1 s_end1 : Local} {v_end0 v_end1 : Reg}
    {tr0 tr1 : List (Action Local Reg)}
    (hreq0 : P.requestStep 0 (P.initLocal 0) s_req0)
    (htr0 : SoloTrace P 0 .trying s_req0 P.initReg tr0 .critical s_end0 v_end0)
    (hctrl0 : ∀ a ∈ tr0, a.isControlled = true)
    (hnw0 : ∀ a ∈ tr0, a.isWrite = false)
    (hreq1 : P.requestStep 1 (P.initLocal 1) s_req1)
    (htr1 : SoloTrace P 1 .trying s_req1 P.initReg tr1 .critical s_end1 v_end1)
    (hctrl1 : ∀ a ∈ tr1, a.isControlled = true) :
    ∃ (es : List (TimedEvent Local Reg)) (σ : TimedState Local Reg),
      TimedRun P lower upper (initTimedState P) es σ ∧
      σ.region 0 = .critical ∧ σ.region 1 = .critical := by
  have hup : 0 < upper := lt_of_lt_of_le hlow hlu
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
  obtain ⟨σ₂, hrun₂, hσ2_r0, _, hσ2_r1, hσ2_l1, hσ2_reg, hσ2_t, _, _⟩ :=
    replay_solo_trace hup hlu le_rfl htr0 hctrl0 σ₁ 0
      (by simp [σ₁]) (by simp [σ₁]) rfl rfl (by simp [σ₁])
      (fun hk => by simp [σ₁, Region.isControlled] at hk)
  have hv0 : v_end0 = P.initReg := htr0.reg_eq_of_no_write hnw0
  rw [hv0] at hσ2_reg
  have hσ2_r1' : σ₂.region 1 = .remainder := by simpa [σ₁] using hσ2_r1
  have hσ2_l1' : σ₂.loc 1 = P.initLocal 1 := by simpa [σ₁] using hσ2_l1
  let t_g : ℝ := 0 + (tr0.length : ℝ) * upper
  let σ₃ : TimedState Local Reg := {
    region := setProc σ₂.region 1 .trying
    loc := setProc σ₂.loc 1 s_req1
    reg := σ₂.reg
    time := t_g
    lastTime := setProc σ₂.lastTime 1 t_g
  }
  have hstep1 : TimedStep P lower upper σ₂ 1 (.request s_req1) t_g σ₃ := by
    refine ⟨by linarith, ?_, ?_, .trying, s_req1, σ₂.reg, ?_, rfl⟩
    · intro k hk
      rcases fin2_eq_zero_or_one k with rfl | rfl
      · rw [hσ2_r0] at hk
        simp [Region.isControlled] at hk
      · rw [hσ2_r1'] at hk
        simp [Region.isControlled] at hk
    · intro ha
      simp [Action.isControlled] at ha
    · rw [hσ2_r1', hσ2_l1']
      exact .request hreq1
  obtain ⟨σ₄, hrun₄, hσ4_r1, _, hσ4_r0, _, _, _, _, _⟩ :=
    replay_solo_trace hup hlu le_rfl htr1 hctrl1 σ₃ t_g
      (by simp [σ₃]) (by simp [σ₃]) (by simp [σ₃, hσ2_reg]) rfl (by simp [σ₃])
      (fun hk => by
        have : σ₃.region 0 = .critical := by simp [σ₃, hσ2_r0]
        simp [this, Region.isControlled] at hk)
  have hσ4_r0' : σ₄.region 0 = .critical := by
    have h0 : σ₃.region 0 = .critical := by simp [σ₃, hσ2_r0]
    simpa [h0] using hσ4_r0
  exact ⟨_, σ₄,
    (TimedRun.single hstep0).trans (hrun₂.trans ((TimedRun.single hstep1).trans hrun₄)),
    hσ4_r0', hσ4_r1⟩

/-- Under mutual exclusion, process `0`'s solo-to-grant trace must perform at least one write. -/
theorem solo_to_grant_has_write {Local : Type u} {Reg : Type v} {P : Protocol Local Reg}
    {lower upper : ℝ} (hlow : 0 < lower) (hlu : lower ≤ upper)
    (hSafe : MutualExclusion P lower upper)
    {s_req0 s_end0 s_req1 s_end1 : Local} {v_end0 v_end1 : Reg}
    {tr0 tr1 : List (Action Local Reg)}
    (hreq0 : P.requestStep 0 (P.initLocal 0) s_req0)
    (htr0 : SoloTrace P 0 .trying s_req0 P.initReg tr0 .critical s_end0 v_end0)
    (hctrl0 : ∀ a ∈ tr0, a.isControlled = true)
    (hreq1 : P.requestStep 1 (P.initLocal 1) s_req1)
    (htr1 : SoloTrace P 1 .trying s_req1 P.initReg tr1 .critical s_end1 v_end1)
    (hctrl1 : ∀ a ∈ tr1, a.isControlled = true) :
    ∃ a ∈ tr0, a.isWrite = true := by
  by_contra hno
  have hnw0 : ∀ a ∈ tr0, a.isWrite = false := by
    intro a ha
    cases haw : a.isWrite
    · rfl
    · exact absurd ⟨a, ha, haw⟩ hno
  obtain ⟨es, σ, hrun, hr0, hr1⟩ :=
    no_write_splice hlow hlu hreq0 htr0 hctrl0 hnw0 hreq1 htr1 hctrl1
  exact hSafe es σ hrun ⟨hr0, hr1⟩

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

/-! ### Main lower bound theorem -/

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

end DistributedAlgorithms.SharedMemory.TimedOneRegisterLowerBound

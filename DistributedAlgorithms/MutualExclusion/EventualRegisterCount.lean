import DistributedAlgorithms.MutualExclusion.RegisterCount
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Eventually bounded step timing for atomic read/write mutual exclusion.
After an arbitrary finite prefix ending at a stabilization boundary time `t₀`,
every active process resets its clock at `t₀` and subsequently takes owned
protocol actions at intervals in `[lower, upper]` (`0 < lower ≤ upper`),
measured from activation or its previous owned action. -/
namespace DistributedAlgorithms.MutualExclusion.EventualRegisterCount

open IOA SharedMemory.LocalReplay RegisterCount

variable {n : Nat} {M : Signature n}

/-! ### Elementary execution, list, and arithmetic helpers -/

private theorem execAppend {U : Collection M} {A : Machine M}
    {s u t : Config U} {as bs : List (Label M)}
    (h1 : Execution (closed A U) s as u) (h2 : Execution (closed A U) u bs t) :
    Execution (closed A U) s (as ++ bs) t := by
  induction h1 with
  | nil => exact h2
  | cons st _ ih => exact .cons st (ih h2)

private theorem mem_replicate_eq {α : Type*} {m : Nat} {a b : α}
    (h : b ∈ List.replicate m a) : b = a := by
  induction m with
  | zero => cases h
  | succ m ih =>
    cases h with
    | head => rfl
    | tail _ h' => exact ih h'

private theorem pairwise_le_replicate (m : Nat) (t₀ : ℝ) :
    (List.replicate m t₀).Pairwise (· ≤ ·) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rw [mem_replicate_eq hy]

private theorem div_mod_unique {m q r k : Nat} (hm : 0 < m)
    (heq : m * q + r = k) (hr : r < m) :
    k / m = q ∧ k % m = r := by
  have hdm : m * (k / m) + k % m = k := Nat.div_add_mod k m
  have hlt : k % m < m := Nat.mod_lt k hm
  have hq : k / m = q := by
    rcases Nat.lt_trichotomy (k / m) q with h1 | h1 | h1
    · have hle : m * (k / m + 1) ≤ m * q := Nat.mul_le_mul_left m h1
      rw [Nat.mul_succ] at hle
      omega
    · exact h1
    · have hle : m * (q + 1) ≤ m * (k / m) := Nat.mul_le_mul_left m h1
      rw [Nat.mul_succ] at hle
      omega
  refine ⟨hq, ?_⟩
  rw [hq] at hdm
  omega

private theorem div_mod_succ_lt {m k : Nat} (hm : 0 < m) (h : k % m + 1 < m) :
    (k + 1) / m = k / m ∧ (k + 1) % m = k % m + 1 :=
  div_mod_unique hm (by have := Nat.div_add_mod k m; omega) h

private theorem div_mod_succ_eq {m k : Nat} (hm : 0 < m) (h : k % m + 1 = m) :
    (k + 1) / m = k / m + 1 ∧ (k + 1) % m = 0 :=
  div_mod_unique hm (by have := Nat.div_add_mod k m; rw [Nat.mul_succ]; omega) hm

private theorem div_le_div_succ {m : Nat} (hm : 0 < m) (k : Nat) :
    k / m ≤ (k + 1) / m := by
  have hlt : k % m < m := Nat.mod_lt k hm
  by_cases h : k % m + 1 < m
  · rw [(div_mod_succ_lt hm h).1]
  · rw [(div_mod_succ_eq (k := k) hm (by omega)).1]
    exact Nat.le_succ _

private theorem add_cast_zero_mul (t₀ δ : ℝ) :
    t₀ + ((0 : Nat) : ℝ) * δ = t₀ := by
  rw [Nat.cast_zero, zero_mul, add_zero]

private theorem add_cast_succ_mul (t₀ δ : ℝ) (r : Nat) :
    t₀ + ((r + 1 : Nat) : ℝ) * δ = (t₀ + (r : ℝ) * δ) + δ := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

private theorem add_cast_one_mul (t₀ δ : ℝ) :
    t₀ + ((0 + 1 : Nat) : ℝ) * δ = t₀ + δ := by
  rw [add_cast_succ_mul, add_cast_zero_mul]

/-! ### Timed prefixes, sparse timed suffixes, and eventual timing bounds -/

/-- A finite initial execution on `cyclic M` paired with arbitrary nondecreasing
nonnegative real timestamps bounded above by the stabilization time `boundTime`. -/
structure TimedPrefix (A : Machine M) (s : Config (cyclic M)) where
  init : Config (cyclic M)
  actions : List (Label M)
  exec : InitialExecution (closed A (cyclic M)) init actions s
  times : List ℝ
  times_len : times.length = actions.length
  times_mono : times.Pairwise (· ≤ ·)
  boundTime : ℝ
  bound_nonneg : 0 ≤ boundTime
  times_in_bounds : ∀ t ∈ times, 0 ≤ t ∧ t ≤ boundTime

theorem TimedPrefix.reachable {A : Machine M} {s : Config (cyclic M)}
    (pref : TimedPrefix A s) : Reachable A (cyclic M) s :=
  ⟨pref.init, pref.actions, pref.exec⟩

/-- Any reachable configuration admits a timed prefix ending at an arbitrary
nonnegative stabilization time `t₀`. -/
noncomputable def TimedPrefix.ofReachable {A : Machine M} {s : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) s) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) : TimedPrefix A s :=
  let z := Classical.choose hreach
  let as := Classical.choose (Classical.choose_spec hreach)
  { init := z
    actions := as
    exec := Classical.choose_spec (Classical.choose_spec hreach)
    times := List.replicate as.length t₀
    times_len := List.length_replicate
    times_mono := pairwise_le_replicate as.length t₀
    boundTime := t₀
    bound_nonneg := ht₀
    times_in_bounds := fun _ ht => ⟨(mem_replicate_eq ht).symm ▸ ht₀, (mem_replicate_eq ht).le⟩ }

/-- Sparse timed continuation: step `k` transitions `state k` to `state (k + 1)`
at real timestamp `time k`, with `action k = none` representing a stutter. -/
structure TimedSuffix (M : Signature n) where
  state : Nat → Config (cyclic M)
  action : Nat → Option (Label M)
  time : Nat → ℝ

/-- Nondecreasing timestamps and legal `closed A (cyclic M)` transitions or stutters. -/
def TimedSuffix.Legal (A : Machine M) (σ : TimedSuffix M) : Prop :=
  (∀ k, σ.time k ≤ σ.time (k + 1)) ∧
  ∀ k, match σ.action k with
    | none => σ.state (k + 1) = σ.state k
    | some a => (closed A (cyclic M)).step (σ.state k) a (σ.state (k + 1))

/-- Unbounded real time (non-Zeno). -/
def TimedSuffix.TimeDivergent (σ : TimedSuffix M) : Prop :=
  ∀ B : ℝ, ∃ k : Nat, B ≤ σ.time k

def TimedSuffix.Emits (σ : TimedSuffix M) (k : Nat) (b : Reply) : Prop :=
  ∃ i : Fin n, σ.action k = some ⟨i, .port .output b⟩

def TimedSuffix.OwnedAt (σ : TimedSuffix M) (i : Fin n) (k : Nat) : Prop :=
  ∃ a, σ.action k = some a ∧ Owned i a

/-- User liveness in `cyclic M`: every user in `.critical` eventually releases. -/
def TimedSuffix.UserReleases (σ : TimedSuffix M) : Prop :=
  ∀ k (i : Fin n), regionAt (cyclic M) (σ.state k) i = .critical →
    ∃ l ≥ k, σ.action l = some ⟨i, .port .input .release⟩

def TimedSuffix.NoFreshTry (σ : TimedSuffix M) : Prop :=
  ∀ k (i : Fin n), σ.action k ≠ some ⟨i, .port .input .tryEntry⟩

def TimedSuffix.RemainderFrozen (σ : TimedSuffix M) (s : Config (cyclic M)) : Prop :=
  ∀ k (i : Fin n), regionAt (cyclic M) s i = .remainder →
    regionAt (cyclic M) (σ.state k) i = .remainder ∧
    ∀ a, σ.action k = some a → a.1 ≠ i

/-- Finite list of non-stutter actions occurring strictly before step `m`. -/
def TimedSuffix.actionsUpTo (σ : TimedSuffix M) : Nat → List (Label M)
  | 0 => []
  | m + 1 =>
    match σ.action m with
    | none => σ.actionsUpTo m
    | some a => σ.actionsUpTo m ++ [a]

theorem TimedSuffix.exec_actionsUpTo {A : Machine M} {σ : TimedSuffix M}
    (hleg : σ.Legal A) (m : Nat) :
    Execution (closed A (cyclic M)) (σ.state 0) (σ.actionsUpTo m) (σ.state m) := by
  induction m with
  | zero => exact .nil _
  | succ m ih =>
    have hstep := hleg.2 m
    unfold TimedSuffix.actionsUpTo
    cases ha : σ.action m with
    | none =>
      rw [ha] at hstep
      exact hstep.symm ▸ ih
    | some a =>
      rw [ha] at hstep
      exact ih.snoc hstep

theorem TimedSuffix.mem_actionsUpTo_iff (σ : TimedSuffix M) (m : Nat) (a : Label M) :
    a ∈ σ.actionsUpTo m ↔ ∃ k < m, σ.action k = some a := by
  induction m with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨k, hk, _⟩; omega
  | succ m ih =>
    unfold TimedSuffix.actionsUpTo
    cases ha : σ.action m with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨k, hk, h⟩; exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
      · rintro ⟨k, hk, h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · exact ⟨k, hlt, h⟩
        · rw [ha] at h; cases h
    | some b =>
      rw [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨k, hk, h⟩ | rfl)
        · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
        · exact ⟨m, Nat.lt_succ_self m, ha⟩
      · rintro ⟨k, hk, h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · exact Or.inl ⟨k, hlt, h⟩
        · rw [ha] at h
          injection h with hba
          exact Or.inr hba.symm

theorem TimedSuffix.actors_nonRemainder_of_frozen {σ : TimedSuffix M}
    {s : Config (cyclic M)} (hfrozen : σ.RemainderFrozen s) (m : Nat) :
    ∀ a ∈ σ.actionsUpTo m, regionAt (cyclic M) s a.1 ≠ .remainder := by
  intro a ha hrem
  obtain ⟨k, _, hk⟩ := (σ.mem_actionsUpTo_iff m a).mp ha
  exact (hfrozen k a.1 hrem).2 a hk rfl

open Classical in
/-- Per-process reference clock for active intervals. At the stabilization boundary
`k = 0`, all clocks start at `t₀`. Whenever process `i` is inactive at `k` (so
becoming active on step `k` stamps its activation time `σ.time k`) or executes an
owned action at `k`, its clock resets to `σ.time k`; otherwise (including on
stutters and other actors' steps) its clock is unchanged. -/
noncomputable def processClock (σ : TimedSuffix M) (t₀ : ℝ) (i : Fin n) : Nat → ℝ
  | 0 => t₀
  | k + 1 =>
    if ¬ Active (regionAt (cyclic M) (σ.state k) i) ∨ σ.OwnedAt i k then
      σ.time k
    else
      processClock σ t₀ i k

theorem processClock_zero (σ : TimedSuffix M) (t₀ : ℝ) (i : Fin n) :
    processClock σ t₀ i 0 = t₀ := rfl

theorem processClock_succ_reset {σ : TimedSuffix M} {t₀ : ℝ} {i : Fin n} {k : Nat}
    (h : ¬ Active (regionAt (cyclic M) (σ.state k) i) ∨ σ.OwnedAt i k) :
    processClock σ t₀ i (k + 1) = σ.time k := by
  rw [processClock]
  rw [ite_eq_left h]

theorem processClock_succ_keep {σ : TimedSuffix M} {t₀ : ℝ} {i : Fin n} {k : Nat}
    (hact : Active (regionAt (cyclic M) (σ.state k) i))
    (hno : ¬ σ.OwnedAt i k) :
    processClock σ t₀ i (k + 1) = processClock σ t₀ i k := by
  rw [processClock]
  rw [ite_eq_right (by intro hor; rcases hor with hna | ho; exact hna hact; exact hno ho)]

/-- Every owned action of `i` occurs at least `lower` after `i`'s last activation
or previous owned action. -/
def TimedSuffix.LowerBounded (lower t₀ : ℝ) (σ : TimedSuffix M) : Prop :=
  ∀ k (i : Fin n), σ.OwnedAt i k → processClock σ t₀ i k + lower ≤ σ.time k

/-- Global time never overruns the deadline `processClock + upper` of any active
process `i`. Combined with `TimeDivergent`, this enforces eventual service with no
liveness gap. -/
def TimedSuffix.UpperBounded (upper t₀ : ℝ) (σ : TimedSuffix M) : Prop :=
  ∀ k (i : Fin n), Active (regionAt (cyclic M) (σ.state k) i) →
    σ.time k ≤ processClock σ t₀ i k + upper

/-- Complete timing and legality specification for a suffix starting at `(s, t₀)`. -/
structure TimedSuffix.EventuallyTimed (A : Machine M) (lower upper : ℝ)
    (s : Config (cyclic M)) (t₀ : ℝ) (σ : TimedSuffix M) : Prop where
  start : σ.state 0 = s
  time_start : t₀ ≤ σ.time 0
  legal : σ.Legal A
  divergent : σ.TimeDivergent
  lowerBounded : σ.LowerBounded lower t₀
  upperBounded : σ.UpperBounded upper t₀

/-- Full eventually timed execution: an arbitrary reachable prefix with arbitrary
nondecreasing nonnegative timestamps up to `prefixRun.boundTime`, followed by a legal,
time-divergent, `[lower, upper]`-bounded, user-releasing timed suffix. -/
structure EventuallyTimedExecution (A : Machine M) (lower upper : ℝ) where
  boundary : Config (cyclic M)
  prefixRun : TimedPrefix A boundary
  suffix : TimedSuffix M
  timed : suffix.EventuallyTimed A lower upper boundary prefixRun.boundTime
  userReleases : suffix.UserReleases

/-- Mutual exclusion specification under eventual step-time bounds
`0 < lower ≤ upper`: asynchronous safety, well-formedness, and exact active
enabledness, paired with collective entry and exit progress across all eventually
timed executions. -/
structure EventualSolves (A : Machine M) (lower upper : ℝ) : Prop where
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  mutex : ∀ s, Reachable A (cyclic M) s → ∀ i j,
    regionAt (cyclic M) s i = .critical →
    regionAt (cyclic M) s j = .critical → i = j
  wellFormed : ∀ s, Reachable A (cyclic M) s → ∀ i b t,
    (closed A (cyclic M)).step s ⟨i, .port .output b⟩ t →
    regionAt (cyclic M) s i = b.source
  activeEnabled : ∀ s, Reachable A (cyclic M) s → ∀ i,
    Enabled A (cyclic M) s i ↔ Active (regionAt (cyclic M) s i)
  entryProgress : ∀ (e : EventuallyTimedExecution A lower upper) (k : Nat),
    (∃ i, regionAt (cyclic M) (e.suffix.state k) i = .trying) →
    (∀ i, regionAt (cyclic M) (e.suffix.state k) i ≠ .critical) →
    ∃ l ≥ k, e.suffix.Emits l .grant
  exitProgress : ∀ (e : EventuallyTimedExecution A lower upper) (k : Nat),
    (∃ i, regionAt (cyclic M) (e.suffix.state k) i = .exit) →
    ∃ l ≥ k, e.suffix.Emits l .done

/-! ### Periodic cyclic round scheduler with release subslots -/

private noncomputable def releaseNext (A : Machine M) (s : Config (cyclic M)) (i : Fin n) :
    Config (cyclic M) :=
  let q := Classical.choose (A.procInput (i := i) Request.release (s.1.proc i))
  (⟨Function.update s.1.proc i q, s.1.heap⟩, Function.update s.2 i .exit)

private theorem releaseNext_step (A : Machine M) {s : Config (cyclic M)} {i : Fin n}
    (hcrit : regionAt (cyclic M) s i = .critical) :
    (closed A (cyclic M)).step s ⟨i, .port .input .release⟩ (releaseNext A s i) := by
  have hq := Classical.choose_spec (A.procInput (i := i) Request.release (s.1.proc i))
  refine ⟨⟨⟨?_, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
    ⟨hcrit, Function.update_self ..⟩, fun _ ne => Function.update_of_ne ne ..⟩
  simpa [releaseNext] using hq

private def slotActor (hn : 0 < n) (k : Nat) : Fin n :=
  ⟨(k % (2 * n)) / 2, by
    have hlt : k % (2 * n) < 2 * n := Nat.mod_lt k (by omega)
    omega⟩

private theorem slotActor_eq_of_even {hn : 0 < n} {k : Nat} {i : Fin n}
    (h : k % (2 * n) = 2 * i.val) : slotActor hn k = i := by
  apply Fin.ext
  change (k % (2 * n)) / 2 = i.val
  omega

private theorem slotActor_eq_of_odd {hn : 0 < n} {k : Nat} {i : Fin n}
    (h : k % (2 * n) = 2 * i.val + 1) : slotActor hn k = i := by
  apply Fin.ext
  change (k % (2 * n)) / 2 = i.val
  omega

private theorem slotActor_ne_of_ne {hn : 0 < n} {k : Nat} {i : Fin n}
    (h0 : k % (2 * n) ≠ 2 * i.val) (h1 : k % (2 * n) ≠ 2 * i.val + 1) :
    slotActor hn k ≠ i := by
  intro heq
  have hv : (k % (2 * n)) / 2 = i.val := congrArg Fin.val heq
  omega

open Classical in
/-- Each round of length `2 * n` visits each actor `i` in two adjacent subslots
at the same round timestamp: even slot `2 * i` performs an enabled owned protocol
action when `i` is active, and odd slot `2 * i + 1` issues `.release` when `i` is
`.critical`. Fresh `.tryEntry` requests are never issued. -/
private noncomputable def roundStep (A : Machine M) (hn : 0 < n)
    (s : Config (cyclic M)) (k : Nat) : Option (Label M) × Config (cyclic M) :=
  let i := slotActor hn k
  if (k % (2 * n)) % 2 = 0 then
    if h : Active (regionAt (cyclic M) s i) ∧ Enabled A (cyclic M) s i then
      (some (Classical.choose h.2), Classical.choose (Classical.choose_spec h.2))
    else
      (none, s)
  else
    if regionAt (cyclic M) s i = .critical then
      (some ⟨i, .port .input .release⟩, releaseNext A s i)
    else
      (none, s)

private theorem roundStep_even_active {A : Machine M} {hn : 0 < n}
    {s : Config (cyclic M)} {k : Nat}
    (heven : (k % (2 * n)) % 2 = 0)
    (hact : Active (regionAt (cyclic M) s (slotActor hn k)))
    (hen : Enabled A (cyclic M) s (slotActor hn k)) :
    roundStep A hn s k =
      (some (Classical.choose hen), Classical.choose (Classical.choose_spec hen)) := by
  unfold roundStep
  dsimp only
  rw [ite_eq_left heven, dite_eq_left ⟨hact, hen⟩]

private theorem roundStep_even_stutter {A : Machine M} {hn : 0 < n}
    {s : Config (cyclic M)} {k : Nat}
    (heven : (k % (2 * n)) % 2 = 0)
    (hno : ¬ (Active (regionAt (cyclic M) s (slotActor hn k)) ∧
      Enabled A (cyclic M) s (slotActor hn k))) :
    roundStep A hn s k = (none, s) := by
  unfold roundStep
  dsimp only
  rw [ite_eq_left heven, dite_eq_right hno]

private theorem roundStep_odd_crit {A : Machine M} {hn : 0 < n}
    {s : Config (cyclic M)} {k : Nat}
    (hodd : (k % (2 * n)) % 2 ≠ 0)
    (hcrit : regionAt (cyclic M) s (slotActor hn k) = .critical) :
    roundStep A hn s k =
      (some ⟨slotActor hn k, .port .input .release⟩, releaseNext A s (slotActor hn k)) := by
  unfold roundStep
  dsimp only
  rw [ite_eq_right hodd, ite_eq_left hcrit]

private theorem roundStep_odd_stutter {A : Machine M} {hn : 0 < n}
    {s : Config (cyclic M)} {k : Nat}
    (hodd : (k % (2 * n)) % 2 ≠ 0)
    (hncrit : regionAt (cyclic M) s (slotActor hn k) ≠ .critical) :
    roundStep A hn s k = (none, s) := by
  unfold roundStep
  dsimp only
  rw [ite_eq_right hodd, ite_eq_right hncrit]

private theorem roundStep_none {A : Machine M} {hn : 0 < n}
    {s : Config (cyclic M)} {k : Nat}
    (h : (roundStep A hn s k).1 = none) :
    (roundStep A hn s k).2 = s := by
  by_cases heven : (k % (2 * n)) % 2 = 0
  · by_cases hact : Active (regionAt (cyclic M) s (slotActor hn k)) ∧
        Enabled A (cyclic M) s (slotActor hn k)
    · rw [roundStep_even_active heven hact.1 hact.2] at h
      dsimp only at h
      cases h
    · rw [roundStep_even_stutter heven hact]
  · by_cases hcrit : regionAt (cyclic M) s (slotActor hn k) = .critical
    · rw [roundStep_odd_crit heven hcrit] at h
      dsimp only at h
      cases h
    · rw [roundStep_odd_stutter heven hcrit]

private theorem roundStep_some {A : Machine M} {hn : 0 < n}
    {s : Config (cyclic M)} {k : Nat} {a : Label M}
    (h : (roundStep A hn s k).1 = some a) :
    (closed A (cyclic M)).step s a (roundStep A hn s k).2 := by
  by_cases heven : (k % (2 * n)) % 2 = 0
  · by_cases hact : Active (regionAt (cyclic M) s (slotActor hn k)) ∧
        Enabled A (cyclic M) s (slotActor hn k)
    · rw [roundStep_even_active heven hact.1 hact.2] at h ⊢
      dsimp only at h ⊢
      cases h
      exact (Classical.choose_spec (Classical.choose_spec hact.2)).2
    · rw [roundStep_even_stutter heven hact] at h
      dsimp only at h
      cases h
  · by_cases hcrit : regionAt (cyclic M) s (slotActor hn k) = .critical
    · rw [roundStep_odd_crit heven hcrit] at h ⊢
      dsimp only at h ⊢
      cases h
      exact releaseNext_step A hcrit
    · rw [roundStep_odd_stutter heven hcrit] at h
      dsimp only at h
      cases h

private theorem roundStep_actor {A : Machine M} (hn : 0 < n)
    (s : Config (cyclic M)) (k : Nat) {a : Label M}
    (ha : (roundStep A hn s k).1 = some a) :
    a.1 = slotActor hn k ∧
    (∀ i : Fin n, a ≠ ⟨i, .port .input .tryEntry⟩) ∧
    ((k % (2 * n)) % 2 = 0 →
      Owned (slotActor hn k) a ∧ Active (regionAt (cyclic M) s (slotActor hn k))) ∧
    ((k % (2 * n)) % 2 ≠ 0 →
      a = ⟨slotActor hn k, .port .input .release⟩ ∧
      regionAt (cyclic M) s (slotActor hn k) = .critical) := by
  by_cases heven : (k % (2 * n)) % 2 = 0
  · by_cases hact : Active (regionAt (cyclic M) s (slotActor hn k)) ∧
        Enabled A (cyclic M) s (slotActor hn k)
    · rw [roundStep_even_active heven hact.1 hact.2] at ha
      dsimp only at ha
      cases ha
      have hown : Owned (slotActor hn k) (Classical.choose hact.2) :=
        (Classical.choose_spec (Classical.choose_spec hact.2)).1
      refine ⟨hown.1, ?_, fun _ => ⟨hown, hact.1⟩, fun hne => (hne heven).elim⟩
      intro i heq
      have hp := hown.2
      rw [heq] at hp
      exact Bool.noConfusion hp
    · rw [roundStep_even_stutter heven hact] at ha
      dsimp only at ha
      cases ha
  · by_cases hcrit : regionAt (cyclic M) s (slotActor hn k) = .critical
    · rw [roundStep_odd_crit heven hcrit] at ha
      dsimp only at ha
      cases ha
      refine ⟨rfl, ?_, fun h => (heven h).elim, fun _ => ⟨rfl, hcrit⟩⟩
      intro i heq
      cases heq
    · rw [roundStep_odd_stutter heven hcrit] at ha
      dsimp only at ha
      cases ha

private noncomputable def roundState (A : Machine M) (hn : 0 < n)
    (s₀ : Config (cyclic M)) : Nat → Config (cyclic M)
  | 0 => s₀
  | k + 1 => (roundStep A hn (roundState A hn s₀ k) k).2

/-- Periodic cyclic round suffix for `0 < n`, assigning round `r` the timestamp
`t₀ + (r + 1) * δ`. -/
noncomputable def roundSuffixPos (A : Machine M) (hn : 0 < n)
    (s₀ : Config (cyclic M)) (t₀ δ : ℝ) : TimedSuffix M where
  state := roundState A hn s₀
  action k := (roundStep A hn (roundState A hn s₀ k) k).1
  time k := t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ

/-- Degenerate time-divergent stutter suffix for `n = 0`. -/
def stutterSuffix (s₀ : Config (cyclic M)) (t₀ δ : ℝ) : TimedSuffix M where
  state _ := s₀
  action _ := none
  time k := t₀ + (((k + 1 : Nat)) : ℝ) * δ

/-- Canonical periodic timed suffix of period `δ` starting at `(s₀, t₀)`. -/
noncomputable def roundSuffix (A : Machine M)
    (s₀ : Config (cyclic M)) (t₀ δ : ℝ) : TimedSuffix M :=
  if hn : 0 < n then
    roundSuffixPos A hn s₀ t₀ δ
  else
    stutterSuffix s₀ t₀ δ

private theorem roundSuffixPos_legal (A : Machine M) (hn : 0 < n)
    (s₀ : Config (cyclic M)) (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (roundSuffixPos A hn s₀ t₀ δ).Legal A := by
  have hm : 0 < 2 * n := by omega
  refine ⟨fun k => ?_, fun k => ?_⟩
  · show t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ ≤
      t₀ + ((((k + 1) / (2 * n) + 1 : Nat)) : ℝ) * δ
    have hdiv : k / (2 * n) + 1 ≤ (k + 1) / (2 * n) + 1 :=
      Nat.add_le_add_right (div_le_div_succ hm k) 1
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiv) (le_of_lt hδ))
  · change match (roundStep A hn (roundState A hn s₀ k) k).1 with
      | none => roundState A hn s₀ (k + 1) = roundState A hn s₀ k
      | some a => (closed A (cyclic M)).step (roundState A hn s₀ k) a
          (roundState A hn s₀ (k + 1))
    cases ha : (roundStep A hn (roundState A hn s₀ k) k).1 with
    | none => exact roundStep_none ha
    | some a => exact roundStep_some ha

private theorem roundSuffixPos_reachable {A : Machine M} (hn : 0 < n)
    {s₀ : Config (cyclic M)} (hreach : Reachable A (cyclic M) s₀)
    (t₀ δ : ℝ) (k : Nat) :
    Reachable A (cyclic M) ((roundSuffixPos A hn s₀ t₀ δ).state k) := by
  induction k with
  | zero => exact hreach
  | succ k ih =>
    obtain ⟨z, as, hinit, hexec⟩ := ih
    cases ha : (roundStep A hn (roundState A hn s₀ k) k).1 with
    | none =>
      have heq : roundState A hn s₀ (k + 1) = roundState A hn s₀ k := roundStep_none ha
      change Reachable A (cyclic M) (roundState A hn s₀ (k + 1))
      rw [heq]
      exact ⟨z, as, hinit, hexec⟩
    | some a =>
      have hst := roundStep_some ha
      exact ⟨z, as ++ [a], hinit, hexec.snoc hst⟩

private theorem roundSuffixPos_timeDivergent (A : Machine M) (hn : 0 < n)
    (s₀ : Config (cyclic M)) (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (roundSuffixPos A hn s₀ t₀ δ).TimeDivergent := by
  have hm : 0 < 2 * n := by omega
  intro B
  obtain ⟨r, hr⟩ := Archimedean.arch (B - t₀) hδ
  rw [nsmul_eq_mul] at hr
  refine ⟨(2 * n) * r, ?_⟩
  have hdiv : ((2 * n) * r) / (2 * n) = r :=
    (div_mod_unique hm (Nat.add_zero ((2 * n) * r)) hm).1
  show B ≤ t₀ + ((((2 * n) * r) / (2 * n) + 1 : Nat) : ℝ) * δ
  rw [hdiv, add_cast_succ_mul]
  have h1 : B - t₀ + t₀ ≤ (r : ℝ) * δ + t₀ := add_le_add hr le_rfl
  rw [sub_add_cancel, add_comm] at h1
  exact le_trans h1 (le_add_of_nonneg_right (le_of_lt hδ))

private theorem roundSuffixPos_noFreshTry (A : Machine M) (hn : 0 < n)
    (s₀ : Config (cyclic M)) (t₀ δ : ℝ) :
    (roundSuffixPos A hn s₀ t₀ δ).NoFreshTry := by
  intro k i ha
  exact (roundStep_actor hn (roundState A hn s₀ k) k ha).2.1 i rfl

private theorem roundSuffixPos_remainderFrozen (A : Machine M) (hn : 0 < n)
    (s₀ : Config (cyclic M)) (t₀ δ : ℝ) :
    (roundSuffixPos A hn s₀ t₀ δ).RemainderFrozen s₀ := by
  have hstay : ∀ k (i : Fin n), regionAt (cyclic M) s₀ i = .remainder →
      regionAt (cyclic M) (roundState A hn s₀ k) i = .remainder := by
    intro k
    induction k with
    | zero => intro i h; exact h
    | succ k ih =>
      intro i hrem₀
      have hrem := ih i hrem₀
      cases ha : (roundStep A hn (roundState A hn s₀ k) k).1 with
      | none =>
        have heq : roundState A hn s₀ (k + 1) = roundState A hn s₀ k := roundStep_none ha
        exact heq.symm ▸ hrem
      | some a =>
        have hst := roundStep_some ha
        have hact := roundStep_actor hn (roundState A hn s₀ k) k ha
        have hne : a.1 ≠ i := by
          intro eq
          have hslot : slotActor hn k = i := hact.1.symm.trans eq
          by_cases heven : (k % (2 * n)) % 2 = 0
          · have hA := (hact.2.2.1 heven).2
            rw [hslot, hrem] at hA
            rcases hA with h1 | h1 <;> exact Region.noConfusion h1
          · have hC := (hact.2.2.2 heven).2
            rw [hslot, hrem] at hC
            exact Region.noConfusion hC
        exact (step_frame_other hst hne).2.trans hrem
  intro k i hrem₀
  have hrem := hstay k i hrem₀
  refine ⟨hrem, ?_⟩
  intro a ha eq
  have hact := roundStep_actor hn (roundState A hn s₀ k) k ha
  have hslot : slotActor hn k = i := hact.1.symm.trans eq
  by_cases heven : (k % (2 * n)) % 2 = 0
  · have hA := (hact.2.2.1 heven).2
    rw [hslot, hrem] at hA
    rcases hA with h1 | h1 <;> exact Region.noConfusion h1
  · have hC := (hact.2.2.2 heven).2
    rw [hslot, hrem] at hC
    exact Region.noConfusion hC

private theorem roundSuffixPos_userReleases (A : Machine M) (hn : 0 < n)
    (s₀ : Config (cyclic M)) (t₀ δ : ℝ) :
    (roundSuffixPos A hn s₀ t₀ δ).UserReleases := by
  have hm : 0 < 2 * n := by omega
  intro k i hcrit
  have hdm : (2 * n) * (k / (2 * n)) + k % (2 * n) = k := Nat.div_add_mod k (2 * n)
  have hml : k % (2 * n) < 2 * n := Nat.mod_lt k hm
  have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
  have hnext : ∃ l ≥ k, l % (2 * n) = 2 * i.val + 1 ∧
      ∀ j, k ≤ j → j < l → j % (2 * n) ≠ 2 * i.val + 1 := by
    by_cases hle : k % (2 * n) ≤ 2 * i.val + 1
    · refine ⟨(2 * n) * (k / (2 * n)) + (2 * i.val + 1), by omega,
        (div_mod_unique hm rfl hilt).2, ?_⟩
      intro j hkj hjl
      have hmodJ : j % (2 * n) = j - (2 * n) * (k / (2 * n)) :=
        (div_mod_unique (q := k / (2 * n)) hm (by omega) (by omega)).2
      omega
    · have hms : (2 * n) * (k / (2 * n) + 1) = (2 * n) * (k / (2 * n)) + (2 * n) :=
        Nat.mul_succ (2 * n) (k / (2 * n))
      refine ⟨(2 * n) * (k / (2 * n) + 1) + (2 * i.val + 1), by omega,
        (div_mod_unique hm rfl hilt).2, ?_⟩
      intro j hkj hjl
      by_cases hsplit : j < (2 * n) * (k / (2 * n) + 1)
      · have hmodJ : j % (2 * n) = j - (2 * n) * (k / (2 * n)) :=
          (div_mod_unique (q := k / (2 * n)) hm (by omega) (by omega)).2
        omega
      · have hmodJ : j % (2 * n) = j - (2 * n) * (k / (2 * n) + 1) :=
          (div_mod_unique (q := k / (2 * n) + 1) hm (by omega) (by omega)).2
        omega
  obtain ⟨l, hkl, hmodL, hnoRel⟩ := hnext
  have hstayCrit : ∀ d, k + d ≤ l →
      regionAt (cyclic M) (roundState A hn s₀ (k + d)) i = .critical := by
    intro d
    induction d with
    | zero => intro _; exact hcrit
    | succ d ih =>
      intro hle
      have hc := ih (by omega)
      have hneRel : (k + d) % (2 * n) ≠ 2 * i.val + 1 := hnoRel (k + d) (by omega) (by omega)
      cases ha : (roundStep A hn (roundState A hn s₀ (k + d)) (k + d)).1 with
      | none =>
        have heq : roundState A hn s₀ (k + d + 1) = roundState A hn s₀ (k + d) :=
          roundStep_none ha
        exact heq.symm ▸ hc
      | some a =>
        have hst := roundStep_some ha
        have hact := roundStep_actor hn (roundState A hn s₀ (k + d)) (k + d) ha
        have hne : a.1 ≠ i := by
          intro eq
          have hslot : slotActor hn (k + d) = i := hact.1.symm.trans eq
          by_cases heven : ((k + d) % (2 * n)) % 2 = 0
          · have hA := (hact.2.2.1 heven).2
            rw [hslot, hc] at hA
            rcases hA with h1 | h1 <;> exact Region.noConfusion h1
          · have hv : ((k + d) % (2 * n)) / 2 = i.val := congrArg Fin.val hslot
            omega
        exact (step_frame_other hst hne).2.trans hc
  have hcritL : regionAt (cyclic M) (roundState A hn s₀ l) i = .critical := by
    have hkd : k + (l - k) = l := by omega
    rw [← hkd]
    exact hstayCrit (l - k) (by omega)
  refine ⟨l, hkl, ?_⟩
  have hoddL : (l % (2 * n)) % 2 ≠ 0 := by omega
  have hslotL : slotActor hn l = i := slotActor_eq_of_odd hmodL
  have hcritSlot : regionAt (cyclic M) (roundState A hn s₀ l) (slotActor hn l) = .critical := by
    rw [hslotL]; exact hcritL
  show (roundStep A hn (roundState A hn s₀ l) l).1 = some ⟨i, .port .input .release⟩
  rw [roundStep_odd_crit hoddL hcritSlot, hslotL]

/-- Phase invariant for `processClock` in the periodic round scheduler: before
actor `i`'s owned slot `2 * i` in round `r`, an active `i` has clock `t₀ + r * δ`;
after slot `2 * i` in round `r`, an active `i` has clock `t₀ + (r + 1) * δ`. -/
private noncomputable def expectedClock (_hn : 0 < n) (t₀ δ : ℝ) (i : Fin n) (k : Nat) : ℝ :=
  if k % (2 * n) ≤ 2 * i.val then
    t₀ + ((k / (2 * n) : Nat) : ℝ) * δ
  else
    t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ

private theorem expectedClock_of_le (hn : 0 < n) (t₀ δ : ℝ) (i : Fin n) {k : Nat}
    (h : k % (2 * n) ≤ 2 * i.val) :
    expectedClock hn t₀ δ i k = t₀ + ((k / (2 * n) : Nat) : ℝ) * δ := by
  unfold expectedClock
  rw [ite_eq_left h]

private theorem expectedClock_of_gt (hn : 0 < n) (t₀ δ : ℝ) (i : Fin n) {k : Nat}
    (h : 2 * i.val < k % (2 * n)) :
    expectedClock hn t₀ δ i k = t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ := by
  unfold expectedClock
  rw [ite_eq_right (by omega)]

private theorem roundSuffixPos_expectedClock {A : Machine M} (hn : 0 < n)
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i)
    {s₀ : Config (cyclic M)} (hreach₀ : Reachable A (cyclic M) s₀)
    (t₀ δ : ℝ) :
    ∀ k (i : Fin n),
      Active (regionAt (cyclic M) ((roundSuffixPos A hn s₀ t₀ δ).state k) i) →
      processClock (roundSuffixPos A hn s₀ t₀ δ) t₀ i k = expectedClock hn t₀ δ i k := by
  have hm : 0 < 2 * n := by omega
  let σ := roundSuffixPos A hn s₀ t₀ δ
  intro k
  induction k with
  | zero =>
    intro i _
    rw [processClock_zero, expectedClock_of_le hn t₀ δ i (by rw [Nat.zero_mod]; exact Nat.zero_le _),
      Nat.zero_div, add_cast_zero_mul]
  | succ k ih =>
    intro i hActNext
    have hml : k % (2 * n) < 2 * n := Nat.mod_lt k hm
    have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
    by_cases hs0 : k % (2 * n) = 2 * i.val
    · have hsucc := div_mod_succ_lt (k := k) hm (by omega)
      have hexp : expectedClock hn t₀ δ i (k + 1) = σ.time k := by
        rw [expectedClock_of_gt hn t₀ δ i (by omega), hsucc.1]
        rfl
      rw [hexp]
      by_cases hActK : Active (regionAt (cyclic M) (σ.state k) i)
      · have hEnK : Enabled A (cyclic M) (σ.state k) i :=
          hact _ (roundSuffixPos_reachable hn hreach₀ t₀ δ k) i hActK
        have heven : (k % (2 * n)) % 2 = 0 := by omega
        have hslot : slotActor hn k = i := slotActor_eq_of_even hs0
        have hActSlot : Active (regionAt (cyclic M) (σ.state k) (slotActor hn k)) := by
          rw [hslot]; exact hActK
        have hEnSlot : Enabled A (cyclic M) (σ.state k) (slotActor hn k) := by
          rw [hslot]; exact hEnK
        have hown : σ.OwnedAt i k := by
          refine ⟨Classical.choose hEnSlot, ?_, ?_⟩
          · exact congrArg Prod.fst (roundStep_even_active (A := A) heven hActSlot hEnSlot)
          · have ho := (Classical.choose_spec (Classical.choose_spec hEnSlot)).1
            exact ⟨ho.1.trans hslot, ho.2⟩
        exact processClock_succ_reset (Or.inr hown)
      · exact processClock_succ_reset (Or.inl hActK)
    · by_cases hs1 : k % (2 * n) = 2 * i.val + 1
      · have hexpNext : expectedClock hn t₀ δ i (k + 1) = σ.time k := by
          by_cases hlt : k % (2 * n) + 1 < 2 * n
          · have hsucc := div_mod_succ_lt hm hlt
            rw [expectedClock_of_gt hn t₀ δ i (by omega), hsucc.1]
            rfl
          · have hsucc := div_mod_succ_eq (k := k) hm (by omega)
            rw [expectedClock_of_le hn t₀ δ i (by omega), hsucc.1]
            rfl
        have hexpCurr : expectedClock hn t₀ δ i k = σ.time k := by
          rw [expectedClock_of_gt hn t₀ δ i (by omega)]
          rfl
        rw [hexpNext]
        by_cases hActK : Active (regionAt (cyclic M) (σ.state k) i)
        · have hodd : (k % (2 * n)) % 2 ≠ 0 := by omega
          have hslot : slotActor hn k = i := slotActor_eq_of_odd hs1
          have hncrit : regionAt (cyclic M) (σ.state k) (slotActor hn k) ≠ .critical := by
            rw [hslot]
            intro hc
            rw [hc] at hActK
            rcases hActK with h1 | h1 <;> exact Region.noConfusion h1
          have hnone : σ.action k = none :=
            congrArg Prod.fst (roundStep_odd_stutter (A := A) hodd hncrit)
          have hnoOwn : ¬ σ.OwnedAt i k := by
            rintro ⟨a, ha, _⟩
            rw [hnone] at ha
            cases ha
          rw [processClock_succ_keep hActK hnoOwn, ih i hActK, hexpCurr]
        · exact processClock_succ_reset (Or.inl hActK)
      · have hslotNe : slotActor hn k ≠ i := slotActor_ne_of_ne hs0 hs1
        have hregEq : regionAt (cyclic M) (σ.state (k + 1)) i =
            regionAt (cyclic M) (σ.state k) i := by
          cases ha : (roundStep A hn (roundState A hn s₀ k) k).1 with
          | none =>
            have heq : roundState A hn s₀ (k + 1) = roundState A hn s₀ k := roundStep_none ha
            exact congrArg (fun u => regionAt (cyclic M) u i) heq
          | some a =>
            have hst := roundStep_some ha
            have hactA := roundStep_actor hn (roundState A hn s₀ k) k ha
            have hne : a.1 ≠ i := by rw [hactA.1]; exact hslotNe
            exact (step_frame_other hst hne).2
        have hActK : Active (regionAt (cyclic M) (σ.state k) i) := hregEq ▸ hActNext
        have hnoOwn : ¬ σ.OwnedAt i k := by
          rintro ⟨a, ha, hown⟩
          have hactA := roundStep_actor hn (roundState A hn s₀ k) k ha
          exact hslotNe (hactA.1.symm.trans hown.1)
        rw [processClock_succ_keep hActK hnoOwn, ih i hActK]
        by_cases hltI : k % (2 * n) < 2 * i.val
        · have hsucc := div_mod_succ_lt (k := k) hm (by omega)
          rw [expectedClock_of_le hn t₀ δ i (by omega),
            expectedClock_of_le hn t₀ δ i (by omega), hsucc.1]
        · have hgtI : 2 * i.val + 1 < k % (2 * n) := by omega
          rw [expectedClock_of_gt hn t₀ δ i (by omega)]
          by_cases hlt : k % (2 * n) + 1 < 2 * n
          · have hsucc := div_mod_succ_lt hm hlt
            rw [expectedClock_of_gt hn t₀ δ i (by omega), hsucc.1]
          · have hsucc := div_mod_succ_eq (k := k) hm (by omega)
            rw [expectedClock_of_le hn t₀ δ i (by omega), hsucc.1]

private theorem roundSuffixPos_lowerBounded {A : Machine M} (hn : 0 < n)
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i)
    {s₀ : Config (cyclic M)} (hreach₀ : Reachable A (cyclic M) s₀)
    (t₀ : ℝ) {lower δ : ℝ} (hδlo : lower ≤ δ) :
    (roundSuffixPos A hn s₀ t₀ δ).LowerBounded lower t₀ := by
  intro k i ⟨a, ha, hown⟩
  have hactA := roundStep_actor hn (roundState A hn s₀ k) k ha
  have hslot : slotActor hn k = i := hactA.1.symm.trans hown.1
  have heven : (k % (2 * n)) % 2 = 0 := by
    by_contra hodd
    have hrel := (hactA.2.2.2 hodd).1
    have hp := hown.2
    rw [hrel] at hp
    exact Bool.noConfusion hp
  have hActK : Active (regionAt (cyclic M) ((roundSuffixPos A hn s₀ t₀ δ).state k) i) := by
    have hA := (hactA.2.2.1 heven).2
    rw [hslot] at hA
    exact hA
  have hmod : k % (2 * n) = 2 * i.val := by
    have hv : (k % (2 * n)) / 2 = i.val := congrArg Fin.val hslot
    omega
  rw [roundSuffixPos_expectedClock hn hact hreach₀ t₀ δ k i hActK,
    expectedClock_of_le hn t₀ δ i (by omega)]
  show (t₀ + ((k / (2 * n) : Nat) : ℝ) * δ) + lower ≤
    t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ
  rw [add_cast_succ_mul]
  exact add_le_add le_rfl hδlo

private theorem roundSuffixPos_upperBounded {A : Machine M} (hn : 0 < n)
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i)
    {s₀ : Config (cyclic M)} (hreach₀ : Reachable A (cyclic M) s₀)
    (t₀ : ℝ) {upper δ : ℝ} (hδhi : δ ≤ upper) (hup : 0 ≤ upper) :
    (roundSuffixPos A hn s₀ t₀ δ).UpperBounded upper t₀ := by
  intro k i hActK
  rw [roundSuffixPos_expectedClock hn hact hreach₀ t₀ δ k i hActK]
  by_cases hle : k % (2 * n) ≤ 2 * i.val
  · rw [expectedClock_of_le hn t₀ δ i hle]
    show t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ ≤
      (t₀ + ((k / (2 * n) : Nat) : ℝ) * δ) + upper
    rw [add_cast_succ_mul]
    exact add_le_add le_rfl hδhi
  · rw [expectedClock_of_gt hn t₀ δ i (by omega)]
    show t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ ≤
      (t₀ + (((k / (2 * n) + 1 : Nat)) : ℝ) * δ) + upper
    exact le_add_of_nonneg_right hup

/-! ### Reusable prefix-extension theorems and non-vacuity of bounds -/

/-- For any period `δ ∈ [lower, upper]` (`0 < lower`) and any boundary shift `t₀`,
`roundSuffix` yields a legal, time-divergent, `[lower, upper]`-bounded,
user-releasing suffix that issues no fresh `.tryEntry` and keeps initially
`.remainder` actors frozen. -/
theorem roundSuffix_eventuallyTimed {A : Machine M}
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i)
    {s₀ : Config (cyclic M)} (hreach₀ : Reachable A (cyclic M) s₀)
    (t₀ : ℝ) {lower upper δ : ℝ}
    (hlo : 0 < lower) (hδlo : lower ≤ δ) (hδhi : δ ≤ upper) :
    (roundSuffix A s₀ t₀ δ).EventuallyTimed A lower upper s₀ t₀ ∧
    (roundSuffix A s₀ t₀ δ).UserReleases ∧
    (roundSuffix A s₀ t₀ δ).NoFreshTry ∧
    (roundSuffix A s₀ t₀ δ).RemainderFrozen s₀ := by
  have hδ : 0 < δ := lt_of_lt_of_le hlo hδlo
  have hup : 0 ≤ upper := le_of_lt (lt_of_lt_of_le hδ hδhi)
  by_cases hn : 0 < n
  · unfold roundSuffix
    rw [dite_eq_left hn]
    refine ⟨⟨rfl, ?_, roundSuffixPos_legal A hn s₀ t₀ hδ,
      roundSuffixPos_timeDivergent A hn s₀ t₀ hδ,
      roundSuffixPos_lowerBounded hn hact hreach₀ t₀ hδlo,
      roundSuffixPos_upperBounded hn hact hreach₀ t₀ hδhi hup⟩,
      roundSuffixPos_userReleases A hn s₀ t₀ δ,
      roundSuffixPos_noFreshTry A hn s₀ t₀ δ,
      roundSuffixPos_remainderFrozen A hn s₀ t₀ δ⟩
    show t₀ ≤ t₀ + (((0 / (2 * n) + 1 : Nat)) : ℝ) * δ
    rw [Nat.zero_div, add_cast_one_mul]
    exact le_add_of_nonneg_right (le_of_lt hδ)
  · unfold roundSuffix
    rw [dite_eq_right hn]
    have hnoFin : ∀ i : Fin n, False :=
      fun i => hn (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
    refine ⟨⟨rfl, ?_, ⟨?_, fun _ => rfl⟩, ?_,
      fun _ i => (hnoFin i).elim, fun _ i => (hnoFin i).elim⟩,
      fun _ i => (hnoFin i).elim, fun _ i => (hnoFin i).elim,
      fun _ i => (hnoFin i).elim⟩
    · show t₀ ≤ t₀ + ((0 + 1 : Nat) : ℝ) * δ
      rw [add_cast_one_mul]
      exact le_add_of_nonneg_right (le_of_lt hδ)
    · intro k
      show t₀ + ((k + 1 : Nat) : ℝ) * δ ≤ t₀ + ((k + 1 + 1 : Nat) : ℝ) * δ
      have hle : k + 1 ≤ k + 1 + 1 := Nat.le_succ _
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hδ))
    · intro B
      obtain ⟨r, hr⟩ := Archimedean.arch (B - t₀) hδ
      rw [nsmul_eq_mul] at hr
      refine ⟨r, ?_⟩
      show B ≤ t₀ + ((r + 1 : Nat) : ℝ) * δ
      rw [add_cast_succ_mul]
      have h1 : B - t₀ + t₀ ≤ (r : ℝ) * δ + t₀ := add_le_add hr le_rfl
      rw [sub_add_cancel, add_comm] at h1
      exact le_trans h1 (le_add_of_nonneg_right (le_of_lt hδ))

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

/-- Prefix extension at the minimum legal period `δ = lower`. -/
theorem prefix_extension {A : Machine M}
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i)
    {s : Config (cyclic M)} (pref : TimedPrefix A s)
    {lower upper : ℝ} (hlo : 0 < lower) (hlohi : lower ≤ upper) :
    ∃ e : EventuallyTimedExecution A lower upper,
      e.boundary = s ∧
      e.prefixRun.actions = pref.actions ∧
      e.prefixRun.times = pref.times ∧
      e.prefixRun.boundTime = pref.boundTime ∧
      e.suffix.NoFreshTry ∧
      e.suffix.RemainderFrozen s := by
  obtain ⟨e, hb, ha, ht, hbt, _, hnoTry, hfrozen⟩ :=
    prefix_extension_of_period hact pref hlo le_rfl hlohi
  exact ⟨e, hb, ha, ht, hbt, hnoTry, hfrozen⟩

/-- Extend any reachable cyclic configuration at an arbitrary nonnegative stabilization time `t₀`. -/
theorem prefix_extension_of_reachable {A : Machine M}
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i)
    {s : Config (cyclic M)} (hreach : Reachable A (cyclic M) s)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {lower upper : ℝ} (hlo : 0 < lower) (hlohi : lower ≤ upper) :
    ∃ e : EventuallyTimedExecution A lower upper,
      e.boundary = s ∧
      e.prefixRun.boundTime = t₀ ∧
      e.suffix.NoFreshTry ∧
      e.suffix.RemainderFrozen s := by
  let pref := TimedPrefix.ofReachable hreach t₀ ht₀
  obtain ⟨e, hb, _, _, hbt, hnoTry, hfrozen⟩ := prefix_extension hact pref hlo hlohi
  exact ⟨e, hb, hbt, hnoTry, hfrozen⟩

/-- Non-vacuity of the lower bound: from any reachable state with an active
process, a period `δ < lower` violates `LowerBounded`. -/
theorem roundSuffix_not_lowerBounded_of_lt {A : Machine M}
    (hact : ∀ u, Reachable A (cyclic M) u → ∀ j,
      Active (regionAt (cyclic M) u j) → Enabled A (cyclic M) u j)
    {s : Config (cyclic M)} (hreach : Reachable A (cyclic M) s)
    {i : Fin n} (hi : Active (regionAt (cyclic M) s i))
    (t₀ : ℝ) {lower δ : ℝ} (hδlt : δ < lower) :
    ¬ (roundSuffix A s t₀ δ).LowerBounded lower t₀ := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hm : 0 < 2 * n := by omega
  unfold roundSuffix
  rw [dite_eq_left hn]
  intro hlo
  let σ := roundSuffixPos A hn s t₀ δ
  have hstay : ∀ j ≤ 2 * i.val,
      regionAt (cyclic M) (roundState A hn s j) i = regionAt (cyclic M) s i := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hle
      have hreg := ih (by omega)
      have hmodJ : j % (2 * n) = j :=
        (div_mod_unique hm (by rw [Nat.mul_zero, Nat.zero_add]) (by have := i.isLt; omega)).2
      have hslotNe : slotActor hn j ≠ i := slotActor_ne_of_ne (by omega) (by omega)
      cases ha : (roundStep A hn (roundState A hn s j) j).1 with
      | none =>
        have heq : roundState A hn s (j + 1) = roundState A hn s j := roundStep_none ha
        exact heq.symm ▸ hreg
      | some a =>
        have hst := roundStep_some ha
        have hactA := roundStep_actor hn (roundState A hn s j) j ha
        have hne : a.1 ≠ i := by rw [hactA.1]; exact hslotNe
        exact (step_frame_other hst hne).2.trans hreg
  have hActK : Active (regionAt (cyclic M) (σ.state (2 * i.val)) i) := by
    have hreg := hstay (2 * i.val) le_rfl
    exact hreg.symm ▸ hi
  have hEnK : Enabled A (cyclic M) (σ.state (2 * i.val)) i :=
    hact _ (roundSuffixPos_reachable hn hreach t₀ δ (2 * i.val)) i hActK
  have hdm : (2 * i.val) / (2 * n) = 0 ∧ (2 * i.val) % (2 * n) = 2 * i.val :=
    div_mod_unique hm (by rw [Nat.mul_zero, Nat.zero_add]) (by have := i.isLt; omega)
  have heven : ((2 * i.val) % (2 * n)) % 2 = 0 := by omega
  have hslot : slotActor hn (2 * i.val) = i := slotActor_eq_of_even hdm.2
  have hActSlot : Active (regionAt (cyclic M) (σ.state (2 * i.val)) (slotActor hn (2 * i.val))) := by
    rw [hslot]; exact hActK
  have hEnSlot : Enabled A (cyclic M) (σ.state (2 * i.val)) (slotActor hn (2 * i.val)) := by
    rw [hslot]; exact hEnK
  have hown : σ.OwnedAt i (2 * i.val) := by
    refine ⟨Classical.choose hEnSlot, ?_, ?_⟩
    · exact congrArg Prod.fst (roundStep_even_active (A := A) heven hActSlot hEnSlot)
    · have ho := (Classical.choose_spec (Classical.choose_spec hEnSlot)).1
      exact ⟨ho.1.trans hslot, ho.2⟩
  have hbound := hlo (2 * i.val) i hown
  rw [roundSuffixPos_expectedClock hn hact hreach t₀ δ (2 * i.val) i hActK,
    expectedClock_of_le hn t₀ δ i (by omega), hdm.1, add_cast_zero_mul] at hbound
  have htime : σ.time (2 * i.val) = t₀ + δ := by
    show t₀ + (((2 * i.val) / (2 * n) + 1 : Nat) : ℝ) * δ = t₀ + δ
    rw [hdm.1, add_cast_one_mul]
  rw [htime] at hbound
  exact lt_irrefl _ (lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl hδlt) hbound)

/-- Non-vacuity of the upper bound: from any state with an active process, a
period `δ > upper` violates `UpperBounded`. -/
theorem roundSuffix_not_upperBounded_of_gt {A : Machine M}
    {s : Config (cyclic M)} {i : Fin n} (hi : Active (regionAt (cyclic M) s i))
    (t₀ : ℝ) {upper δ : ℝ} (hδgt : upper < δ) :
    ¬ (roundSuffix A s t₀ δ).UpperBounded upper t₀ := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  unfold roundSuffix
  rw [dite_eq_left hn]
  intro hup
  have hbound := hup 0 i hi
  rw [processClock_zero] at hbound
  have htime : (roundSuffixPos A hn s t₀ δ).time 0 = t₀ + δ := by
    show t₀ + (((0 / (2 * n) + 1 : Nat)) : ℝ) * δ = t₀ + δ
    rw [Nat.zero_div, add_cast_one_mul]
  rw [htime] at hbound
  exact lt_irrefl _ (lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl hδgt) hbound)

/-! ### Finite progress and drain witnesses on `cyclic M` -/

/-- Remaining region weight for `cyclic M`, matching `Drain.lean`. -/
def cyclicRemaining (s : Config (cyclic M)) : Nat :=
  ∑ i : Fin n, weight (regionAt (cyclic M) s i)

/-- Every non-`tryEntry` legal step on `cyclic M` weakly decreases
`cyclicRemaining`, and every port step strictly decreases it. -/
theorem cyclicRemaining_step_of_noFreshTry {A : Machine M}
    (wf : ∀ s, Reachable A (cyclic M) s → ∀ i b t,
      (closed A (cyclic M)).step s ⟨i, .port .output b⟩ t →
        regionAt (cyclic M) s i = b.source)
    {s t : Config (cyclic M)} {a : Label M}
    (hreach : Reachable A (cyclic M) s)
    (st : (closed A (cyclic M)).step s a t)
    (hnoTry : ∀ i : Fin n, a ≠ ⟨i, .port .input .tryEntry⟩) :
    cyclicRemaining t ≤ cyclicRemaining s ∧
    (isPort a.2 = true → cyclicRemaining t < cyclicRemaining s) := by
  obtain ⟨i, op⟩ := a
  let cost (u : Config (cyclic M)) (j : Fin n) := weight (regionAt (cyclic M) u j)
  have away (j : Fin n) (ne : j ≠ i) : cost t j = cost s j :=
    congrArg weight (st.2.2 j ne)
  have own : cost t i ≤ cost s i ∧ (isPort op = true → cost t i < cost s i) := by
    have h := st.2.1
    cases op with
    | port d b =>
      cases d with
      | input =>
        change Request at b
        cases b with
        | tryEntry => exact False.elim (hnoTry i rfl)
        | release =>
          change weight (t.2 i) ≤ weight (s.2 i) ∧
            (_ → weight (t.2 i) < weight (s.2 i))
          rw [h.1, h.2]
          exact ⟨by decide, fun _ => by decide⟩
      | output =>
        have src := wf s hreach i b t st
        have dst : regionAt (cyclic M) t i = b.target := h
        change weight (regionAt (cyclic M) t i) ≤ weight (regionAt (cyclic M) s i) ∧
          (_ → weight (regionAt (cyclic M) t i) < weight (regionAt (cyclic M) s i))
        rw [src, dst]
        change Reply at b
        cases b <;> exact ⟨by decide, fun _ => by decide⟩
    | user _ =>
      exact ⟨(congrArg weight h).le, fun he => by cases he⟩
    | internal _ =>
      exact ⟨(congrArg weight h).le, fun he => by cases he⟩
    | access _ _ =>
      exact ⟨(congrArg weight h).le, fun he => by cases he⟩
  have all (j : Fin n) (_ : j ∈ Finset.univ) : cost t j ≤ cost s j := by
    by_cases eq : j = i
    · exact eq ▸ own.1
    · exact (away j eq).le
  exact ⟨Finset.sum_le_sum all,
    fun port => Finset.sum_lt_sum all ⟨i, Finset.mem_univ i, own.2 port⟩⟩

/-- Finite directed entry witness: from any reachable `cyclic M` state with some
process trying and no critical holder, produce a finite execution ending right
after a `.grant` to some `j`, involving only initially non-remainder actors. -/
theorem eventualEntryFinite {A : Machine M} {lower upper : ℝ}
    (sol : EventualSolves A lower upper) {s : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) s)
    (htry : ∃ i : Fin n, regionAt (cyclic M) s i = .trying)
    (hnocrit : ∀ i : Fin n, regionAt (cyclic M) s i ≠ .critical) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)) (j : Fin n),
      Execution (closed A (cyclic M)) s as t ∧
      regionAt (cyclic M) t j = .critical ∧
      ⟨j, .port .output .grant⟩ ∈ as ∧
      ∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder := by
  have hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i :=
    fun u hu i => (sol.activeEnabled u hu i).mpr
  obtain ⟨e, hb, _, _, hfrozen⟩ :=
    prefix_extension_of_reachable hact hreach 0 le_rfl sol.lower_pos sol.lower_le_upper
  have hstart : e.suffix.state 0 = s := e.timed.start.trans hb
  have htry0 : ∃ i : Fin n, regionAt (cyclic M) (e.suffix.state 0) i = .trying := by
    rw [hstart]; exact htry
  have hnocrit0 : ∀ i : Fin n, regionAt (cyclic M) (e.suffix.state 0) i ≠ .critical := by
    rw [hstart]; exact hnocrit
  obtain ⟨l, _, j, hgrant⟩ := sol.entryProgress e 0 htry0 hnocrit0
  have hleg := e.timed.legal
  have hexec : Execution (closed A (cyclic M)) s
      (e.suffix.actionsUpTo (l + 1)) (e.suffix.state (l + 1)) :=
    hstart ▸ e.suffix.exec_actionsUpTo hleg (l + 1)
  have hlegL := hleg.2 l
  rw [hgrant] at hlegL
  have hcritJ : regionAt (cyclic M) (e.suffix.state (l + 1)) j = .critical := hlegL.2.1
  have hmem : ⟨j, .port .output .grant⟩ ∈ e.suffix.actionsUpTo (l + 1) :=
    (e.suffix.mem_actionsUpTo_iff (l + 1) ⟨j, .port .output .grant⟩).mpr
      ⟨l, Nat.lt_succ_self l, hgrant⟩
  exact ⟨e.suffix.actionsUpTo (l + 1), e.suffix.state (l + 1), j,
    hexec, hcritJ, hmem, e.suffix.actors_nonRemainder_of_frozen hfrozen (l + 1)⟩

/-- Finite directed exit witness: from any reachable `cyclic M` state with some
process in `.exit`, produce a finite execution ending right after a `.done` for
some initially non-remainder actor `j`, involving only initially non-remainder
actors. -/
theorem eventualExitFinite {A : Machine M} {lower upper : ℝ}
    (sol : EventualSolves A lower upper) {s : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) s)
    (hexit : ∃ i : Fin n, regionAt (cyclic M) s i = .exit) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)) (j : Fin n),
      Execution (closed A (cyclic M)) s as t ∧
      regionAt (cyclic M) s j ≠ .remainder ∧
      regionAt (cyclic M) t j = .remainder ∧
      ⟨j, .port .output .done⟩ ∈ as ∧
      ∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder := by
  have hact : ∀ u, Reachable A (cyclic M) u → ∀ i,
      Active (regionAt (cyclic M) u i) → Enabled A (cyclic M) u i :=
    fun u hu i => (sol.activeEnabled u hu i).mpr
  obtain ⟨e, hb, _, _, hfrozen⟩ :=
    prefix_extension_of_reachable hact hreach 0 le_rfl sol.lower_pos sol.lower_le_upper
  have hstart : e.suffix.state 0 = s := e.timed.start.trans hb
  have hexit0 : ∃ i : Fin n, regionAt (cyclic M) (e.suffix.state 0) i = .exit := by
    rw [hstart]; exact hexit
  obtain ⟨l, _, j, hdone⟩ := sol.exitProgress e 0 hexit0
  have hleg := e.timed.legal
  have hexec : Execution (closed A (cyclic M)) s
      (e.suffix.actionsUpTo (l + 1)) (e.suffix.state (l + 1)) :=
    hstart ▸ e.suffix.exec_actionsUpTo hleg (l + 1)
  have hlegL := hleg.2 l
  rw [hdone] at hlegL
  have hremJ : regionAt (cyclic M) (e.suffix.state (l + 1)) j = .remainder := hlegL.2.1
  have hmem : ⟨j, .port .output .done⟩ ∈ e.suffix.actionsUpTo (l + 1) :=
    (e.suffix.mem_actionsUpTo_iff (l + 1) ⟨j, .port .output .done⟩).mpr
      ⟨l, Nat.lt_succ_self l, hdone⟩
  have hnonrem := e.suffix.actors_nonRemainder_of_frozen hfrozen (l + 1)
  exact ⟨e.suffix.actionsUpTo (l + 1), e.suffix.state (l + 1), j,
    hexec, hnonrem ⟨j, .port .output .done⟩ hmem, hremJ, hmem, hnonrem⟩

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
/-- The two finite progress witnesses needed when the peer is at remainder. -/
private theorem peer_to_critical {A : Machine M}
    (hn : 2 ≤ n)
    (entry : ∀ {s : Config (cyclic M)}, Reachable A (cyclic M) s →
      (∃ j, regionAt (cyclic M) s j = .trying) →
      (∀ j, regionAt (cyclic M) s j ≠ .critical) →
      ∃ (j : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
        Execution (closed A (cyclic M)) s as t ∧
        (∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder) ∧
        regionAt (cyclic M) s j ≠ .remainder ∧ regionAt (cyclic M) t j = .critical)
    (exiting : ∀ {s : Config (cyclic M)}, Reachable A (cyclic M) s →
      (∃ j, regionAt (cyclic M) s j = .exit) →
      ∃ (j : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
        Execution (closed A (cyclic M)) s as t ∧
        (∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder) ∧
        regionAt (cyclic M) s j ≠ .remainder ∧ regionAt (cyclic M) t j = .remainder)
    {s : Config (cyclic M)} {i : Fin n}
    (reachable : Reachable A (cyclic M) s)
    (remainder_i : regionAt (cyclic M) s i = .remainder) :
    ∃ (j : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
      j ≠ i ∧ Execution (closed A (cyclic M)) s as t ∧
      (∀ a ∈ as, a.1 ≠ i) ∧ regionAt (cyclic M) t j = .critical := by
  have not_i :
      ∀ (u : Config (cyclic M)), regionAt (cyclic M) u i = .remainder →
        ∀ j, regionAt (cyclic M) u j ≠ .remainder → j ≠ i :=
    fun _ hi _ hj eq => hj (eq ▸ hi)
  have fromTrying {u : Config (cyclic M)}
      (ru : Reachable A (cyclic M) u) (iu : regionAt (cyclic M) u i = .remainder)
      (trying : ∃ j, regionAt (cyclic M) u j = .trying)
      (empty : ∀ j, regionAt (cyclic M) u j ≠ .critical) :
      ∃ (j : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
        j ≠ i ∧ Execution (closed A (cyclic M)) u as t ∧
        (∀ a ∈ as, a.1 ≠ i) ∧ regionAt (cyclic M) t j = .critical := by
    obtain ⟨j, as, t, exec, actors, hj, target⟩ := entry ru trying empty
    exact ⟨j, as, t, not_i u iu j hj, exec, fun a ha => not_i u iu a.1 (actors a ha), target⟩
  have fromRemainder {u : Config (cyclic M)} {j : Fin n}
      (ru : Reachable A (cyclic M) u) (iu : regionAt (cyclic M) u i = .remainder)
      (jne : j ≠ i) (jr : regionAt (cyclic M) u j = .remainder)
      (empty : ∀ k, regionAt (cyclic M) u k ≠ .critical) :
      ∃ (k : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
        k ≠ i ∧ Execution (closed A (cyclic M)) u as t ∧
        (∀ a ∈ as, a.1 ≠ i) ∧ regionAt (cyclic M) t k = .critical := by
    obtain ⟨v, request, jtry, other, _⟩ := try_step_cyclic A jr
    obtain ⟨z, pref, init, prefExec⟩ := ru
    have rv : Reachable A (cyclic M) v :=
      ⟨z, pref ++ [⟨j, .port .input .tryEntry⟩], init, prefExec.snoc request⟩
    have empty_v : ∀ k, regionAt (cyclic M) v k ≠ .critical := by
      intro k
      by_cases h : k = j
      · subst k
        simp [jtry]
      · rw [other k h]
        exact empty k
    obtain ⟨k, as, t, kne, exec, actors, target⟩ :=
      fromTrying rv ((other i jne.symm).trans iu) ⟨j, jtry⟩ empty_v
    refine ⟨k, _, t, kne, .cons request exec, ?_, target⟩
    intro a ha
    rcases List.mem_cons.mp ha with eq | mem
    · subst a
      exact jne
    · exact actors a mem
  have fromNotExit {u : Config (cyclic M)} {j : Fin n}
      (ru : Reachable A (cyclic M) u) (iu : regionAt (cyclic M) u i = .remainder)
      (jne : j ≠ i) (not_exit : regionAt (cyclic M) u j ≠ .exit) :
      ∃ (k : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
        k ≠ i ∧ Execution (closed A (cyclic M)) u as t ∧
        (∀ a ∈ as, a.1 ≠ i) ∧ regionAt (cyclic M) t k = .critical := by
    by_cases crit : ∃ k, regionAt (cyclic M) u k = .critical
    · obtain ⟨k, hk⟩ := crit
      exact ⟨k, [], u, not_i u iu k (by rw [hk]; decide), .nil _, by simp, hk⟩
    have empty : ∀ k, regionAt (cyclic M) u k ≠ .critical := fun k h => crit ⟨k, h⟩
    cases hj : regionAt (cyclic M) u j with
    | remainder => exact fromRemainder ru iu jne hj empty
    | trying => exact fromTrying ru iu ⟨j, hj⟩ empty
    | critical => exact (empty j hj).elim
    | exit => exact (not_exit hj).elim
  by_cases h : ∃ j, j ≠ i ∧ regionAt (cyclic M) s j ≠ .exit
  · obtain ⟨j, jne, jnot⟩ := h
    exact fromNotExit reachable remainder_i jne jnot
  have somePeer : ∃ j : Fin n, j ≠ i := by
    let p : Fin n := ⟨0, by omega⟩
    let q : Fin n := ⟨1, by omega⟩
    by_cases eq : p = i
    · exact ⟨q, fun e => by have heq := congrArg Fin.val (eq.trans e.symm); change 0 = 1 at heq; omega⟩
    · exact ⟨p, eq⟩
  have has_exit : ∃ j, regionAt (cyclic M) s j = .exit := by
    obtain ⟨j, jne⟩ := somePeer
    exact ⟨j, Classical.byContradiction fun he => h ⟨j, jne, he⟩⟩
  obtain ⟨j, as, u, exec, actors, jstarted, jrem⟩ := exiting reachable has_exit
  have unaffected : ∀ a ∈ as, a.1 ≠ i := fun a ha => not_i s remainder_i a.1 (actors a ha)
  have iu : regionAt (cyclic M) u i = .remainder :=
    (congrArg (cyclic M).region (exec_frame_other exec (fun a ha => unaffected a ha)).2).trans remainder_i
  obtain ⟨z, pref, init, prefExec⟩ := reachable
  have ru : Reachable A (cyclic M) u := ⟨z, pref ++ as, init, execAppend prefExec exec⟩
  obtain ⟨k, bs, t, kne, tail, owners, target⟩ :=
    fromNotExit ru iu (not_i s remainder_i j jstarted) (by simp [jrem])
  refine ⟨k, as ++ bs, t, kne, execAppend exec tail, ?_, target⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (unaffected a) (owners a)

private theorem solo_from_entry {A : Machine M}
    (entry : ∀ {s : Config (cyclic M)}, Reachable A (cyclic M) s →
      (∃ j, regionAt (cyclic M) s j = .trying) →
      (∀ j, regionAt (cyclic M) s j ≠ .critical) →
      ∃ (j : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
        Execution (closed A (cyclic M)) s as t ∧
        (∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder) ∧
        regionAt (cyclic M) s j ≠ .remainder ∧ regionAt (cyclic M) t j = .critical)
    {s : Config (cyclic M)} (reachable : Reachable A (cyclic M) s)
    (idle : Idle (cyclic M) s) (i : Fin n) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧ (∀ a ∈ as, a.1 = i) ∧
      regionAt (cyclic M) t i = .critical := by
  obtain ⟨z, pref, init, run⟩ := reachable
  obtain ⟨u, request, trying, other, _⟩ := try_step_cyclic A (idle i)
  have reached : Reachable A (cyclic M) u :=
    ⟨z, pref ++ [⟨i, .port .input .tryEntry⟩], init, run.snoc request⟩
  have frozen {j : Fin n} (hne : j ≠ i) : regionAt (cyclic M) u j = .remainder :=
    (other j hne).trans (idle j)
  have empty : ∀ j, regionAt (cyclic M) u j ≠ .critical := by
    intro j
    by_cases eq : j = i
    · subst j
      simp [trying]
    · rw [frozen eq]
      decide
  obtain ⟨j, as, t, exec, actors, hj, critical⟩ := entry reached ⟨i, trying⟩ empty
  have eq : j = i := Classical.byContradiction fun h => hj (frozen h)
  subst j
  refine ⟨_, t, .cons request exec, ?_, critical⟩
  intro a ha
  rcases List.mem_cons.mp ha with eq | mem
  · subst a
    rfl
  · exact Classical.byContradiction fun h => actors a mem (frozen h)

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

end DistributedAlgorithms.MutualExclusion.EventualRegisterCount

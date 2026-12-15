import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import DistributedAlgorithms.IOA.AsyncFailureDetector

/-!
# Timed crash-stop heartbeat failure detector

Every live process periodically broadcasts to its peers. An observer counts
its own ticks since the last receipt and reports a peer once its counter reaches
the timeout threshold. A report persists, and a stopped observer stops updating.

An execution orders events by cut index and assigns nondecreasing real times
to the cuts. Thus simultaneous events may be ordered, but each receipt must
follow its own named send. The timing contract bounds sender and observer ticks
and reliable FIFO transit. The proofs derive accuracy and a real-time crash
detection deadline before exporting the perfect failure detector history.
-/

namespace DistributedAlgorithms.IOA.TimedHeartbeatDetector

open DistributedAlgorithms.IOA.AsyncFailureDetector

/-- Timing parameters for the timed heartbeat failure detector. -/
structure TimingParams where
  /-- Minimum real time between two consecutive ticks of the same process. -/
  a : ℝ
  /-- Maximum real-time gap before a live process performs its next tick. -/
  b : ℝ
  /-- Maximum message delivery delay on each FIFO point-to-point channel. -/
  d : ℝ
  /-- Number of observer ticks without a heartbeat required to trigger suspicion. -/
  m : ℕ
  ha_pos : 0 < a
  ha_le_b : a ≤ b
  hd_nonneg : 0 ≤ d
  hm_ge_two : 2 ≤ m


/-- Sufficient timeout threshold under the process and channel bounds. -/
def TimingParams.SafeTimeout (P : TimingParams) : Prop :=
  P.d + 2 * P.b < ((P.m : ℝ) - 1) * P.a

/-- Global events occurring at nonzero cuts of an execution. -/
inductive Event (n : ℕ) where
  /-- Process `p` takes a local heartbeat tick, broadcasting to all distinct peers. -/
  | tick (p : Fin n)
  /-- Process `dst` receives the heartbeat broadcast by `src` at cut `sendCut`. -/
  | recv (dst src : Fin n) (sendCut : ℕ)
  /-- Process `p` crashes and stops permanently. -/
  | crash (p : Fin n)
  /-- Stuttering / internal idle step (also assigned to cut `0`). -/
  | idle
  deriving DecidableEq

/-- Process `p` is alive at cut `k` iff it has not crashed at any cut `j ≤ k`. -/
def aliveOf {n : ℕ} (event : ℕ → Event n) (k : ℕ) (p : Fin n) : Prop :=
  ∀ j ≤ k, event j ≠ Event.crash p

/-- A timed crash-stop execution with reliable FIFO channels and bounded tick rates. -/
structure Execution (n : ℕ) (P : TimingParams) where
  /-- Real timestamp of each cut. -/
  time : ℕ → ℝ
  /-- Event occurring at each cut (`event 0 = Event.idle`). -/
  event : ℕ → Event n
  time_zero : time 0 = 0
  time_mono : ∀ {u v : ℕ}, u ≤ v → time u ≤ time v
  time_divergent : ∀ T : ℝ, ∃ k : ℕ, T < time k
  event_zero : event 0 = Event.idle
  /-- Each process can crash at most once. -/
  crash_unique : ∀ {k₁ k₂ : ℕ} {p : Fin n},
    event k₁ = Event.crash p → event k₂ = Event.crash p → k₁ = k₂
  /-- A process can only tick while alive. -/
  tick_alive : ∀ {k : ℕ} {p : Fin n},
    event k = Event.tick p → aliveOf event k p
  /-- Every receipt matches a unique earlier tick of a distinct sender with delay at most `d`. -/
  recv_valid : ∀ {r s : ℕ} {dst src : Fin n},
    event r = Event.recv dst src s →
      dst ≠ src ∧ event s = Event.tick src ∧ s < r ∧ time r ≤ time s + P.d
  /-- Every tick is reliably delivered to every distinct peer (possibly after the peer crashes). -/
  recv_deliver : ∀ {s : ℕ} {src dst : Fin n},
    event s = Event.tick src → dst ≠ src →
      ∃ r : ℕ, event r = Event.recv dst src s
  /-- Each broadcast token is delivered at most once to each target. -/
  recv_unique : ∀ {r₁ r₂ s : ℕ} {dst src : Fin n},
    event r₁ = Event.recv dst src s → event r₂ = Event.recv dst src s → r₁ = r₂
  /-- Channel delivery preserves FIFO order per sender-receiver pair. -/
  recv_fifo : ∀ {r₁ r₂ s₁ s₂ : ℕ} {dst src : Fin n},
    event r₁ = Event.recv dst src s₁ → event r₂ = Event.recv dst src s₂ →
      s₁ < s₂ → r₁ < r₂
  /-- Minimum spacing `a` between any two distinct ticks of the same process. -/
  tick_spacing : ∀ {u v : ℕ} {p : Fin n},
    u < v → event u = Event.tick p → event v = Event.tick p →
      time u + P.a ≤ time v
  /-- Primitive maximum tick gap: if `time u + b < time v` and `p` is alive at `v`,
      then some tick of `p` lies in `(u, v]` with timestamp at most `time u + b`. -/
  tick_max_gap : ∀ {u v : ℕ} {p : Fin n},
    u ≤ v → time u + P.b < time v → aliveOf event v p →
      ∃ w : ℕ, u < w ∧ w ≤ v ∧ event w = Event.tick p ∧ time w ≤ time u + P.b

private lemma cast_sub_one_eq {k : ℕ} (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  have h : (k - 1) + 1 = k := by omega
  have hc : (((k - 1) + 1 : ℕ) : ℝ) = (k : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at hc
  linarith

namespace Execution

open Classical

variable {n : ℕ} {P : TimingParams}

/-- Process `p` is alive at cut `k` in execution `E`. -/
def alive (E : Execution n P) (k : ℕ) (p : Fin n) : Prop :=
  aliveOf E.event k p

/-- Every process starts alive at cut `0`. -/
theorem alive_zero (E : Execution n P) (p : Fin n) : E.alive 0 p := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [E.event_zero]
  intro h
  cases h

/-- Liveness is downward-closed in cut order. -/
theorem alive_mono (E : Execution n P) {s t : ℕ} {p : Fin n}
    (hst : s ≤ t) (ht : E.alive t p) : E.alive s p :=
  fun j hj => ht j (le_trans hj hst)

/-- A process is not alive at or after its crash cut. -/
theorem not_alive_of_crash (E : Execution n P) {c k : ℕ} {p : Fin n}
    (hc : E.event c = Event.crash p) (hck : c ≤ k) : ¬ E.alive k p := by
  intro halive
  exact halive c hck hc

/-- A process is alive strictly before its unique crash cut. -/
theorem alive_before_crash (E : Execution n P) {c k : ℕ} {p : Fin n}
    (hc : E.event c = Event.crash p) (hkc : k < c) : E.alive k p := by
  intro j hjk hjc
  have hEq : j = c := E.crash_unique hjc hc
  omega

/-- Every faulty process has an actual crash cut. -/
theorem exists_crash_of_not_correct (E : Execution n P) {p : Fin n}
    (hnc : ¬ ∀ k, E.alive k p) : ∃ c, E.event c = Event.crash p := by
  push Not at hnc
  rcases hnc with ⟨k, hk⟩
  unfold alive aliveOf at hk
  push Not at hk
  rcases hk with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

/-- Any tick of `p` occurs strictly before `p`'s crash cut. -/
theorem tick_lt_crash (E : Execution n P) {k c : ℕ} {p : Fin n}
    (htick : E.event k = Event.tick p) (hcrash : E.event c = Event.crash p) : k < c := by
  by_contra h
  have hck : c ≤ k := by omega
  exact E.not_alive_of_crash hcrash hck (E.tick_alive htick)

/-- Ticks only occur at nonzero cuts. -/
theorem pos_of_tick (E : Execution n P) {k : ℕ} {p : Fin n}
    (htick : E.event k = Event.tick p) : 0 < k := by
  by_contra h
  have hk0 : k = 0 := by omega
  subst hk0
  rw [E.event_zero] at htick
  cases htick

/-- All cut timestamps are nonnegative. -/
theorem time_nonneg (E : Execution n P) (k : ℕ) : 0 ≤ E.time k := by
  have h := E.time_mono (Nat.zero_le k)
  rwa [E.time_zero] at h

/-- Strict inequality of real timestamps implies strict inequality of cuts. -/
theorem lt_of_time_lt (E : Execution n P) {u v : ℕ}
    (hlt : E.time u < E.time v) : u < v := by
  by_contra h
  have hvu : v ≤ u := by omega
  have hle : E.time v ≤ E.time u := E.time_mono hvu
  linarith

/-! ### Heartbeat Age Counter and Persistent Timeout Latch -/

/-- Per-pair heartbeat age counter at cut `k` for observer `q` monitoring peer `p`.
    Remains `0` when `q = p`, freezes once `q` stops, increments on live ticks of `q`,
    and resets to `0` on live receipts from `p`. -/
noncomputable def age (E : Execution n P) : ℕ → Fin n → Fin n → ℕ
  | 0, _, _ => 0
  | k + 1, q, p =>
    if q = p then 0
    else if ¬ E.alive (k + 1) q then age E k q p
    else
      match E.event (k + 1) with
      | Event.tick r => if r = q then age E k q p + 1 else age E k q p
      | Event.recv dst src _ => if dst = q ∧ src = p then 0 else age E k q p
      | Event.crash _ => age E k q p
      | Event.idle => age E k q p

/-- Persistent Boolean suspicion latch: starts `false` and latches to `true` when
    a live tick of `q` (with `q ≠ p`) produces `m ≤ age`. -/
noncomputable def reported (E : Execution n P) : ℕ → Fin n → Fin n → Bool
  | 0, _, _ => false
  | k + 1, q, p =>
    if reported E k q p = true then true
    else if q ≠ p ∧ E.alive (k + 1) q ∧ E.event (k + 1) = Event.tick q ∧ P.m ≤ E.age (k + 1) q p
      then true
    else false

theorem age_zero (E : Execution n P) (q p : Fin n) : E.age 0 q p = 0 := rfl

theorem age_self (E : Execution n P) (k : ℕ) (q : Fin n) : E.age k q q = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [age]

theorem age_succ_of_dead (E : Execution n P) {k : ℕ} {q p : Fin n}
    (hq : q ≠ p) (hdead : ¬ E.alive (k + 1) q) :
    E.age (k + 1) q p = E.age k q p := by
  simp only [age]
  rw [ite_eq_right hq, ite_eq_left hdead]

theorem age_succ_tick (E : Execution n P) {k : ℕ} {q p : Fin n}
    (hq : q ≠ p) (htick : E.event (k + 1) = Event.tick q) :
    E.age (k + 1) q p = E.age k q p + 1 := by
  have halive : E.alive (k + 1) q := E.tick_alive htick
  simp [age, hq, halive, htick]

theorem age_succ_recv (E : Execution n P) {k s : ℕ} {q p : Fin n}
    (halive : E.alive (k + 1) q) (hrecv : E.event (k + 1) = Event.recv q p s) :
    E.age (k + 1) q p = 0 := by
  have hqp : q ≠ p := (E.recv_valid hrecv).1
  simp [age, hqp, halive, hrecv]

theorem age_succ_other (E : Execution n P) {k : ℕ} {q p : Fin n}
    (hq : q ≠ p) (hntick : E.event (k + 1) ≠ Event.tick q)
    (hnrecv : ∀ s, E.event (k + 1) ≠ Event.recv q p s) :
    E.age (k + 1) q p = E.age k q p := by
  simp only [age]
  rw [ite_eq_right hq]
  by_cases hdead : ¬ E.alive (k + 1) q
  · rw [ite_eq_left hdead]
  · rw [ite_eq_right hdead]
    cases hev : E.event (k + 1) with
    | tick r =>
      have hr : r ≠ q := by
        intro h
        subst h
        exact hntick hev
      simp [hr]
    | recv dst src s =>
      have hne : ¬ (dst = q ∧ src = p) := by
        rintro ⟨rfl, rfl⟩
        exact hnrecv s hev
      simp [hne]
    | crash _ => rfl
    | idle => rfl

theorem age_at_tick (E : Execution n P) {w : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (htick : E.event w = Event.tick q) :
    E.age w q p = E.age (w - 1) q p + 1 := by
  have hwpos : 0 < w := E.pos_of_tick htick
  have hw : w = (w - 1) + 1 := by omega
  have htick' : E.event ((w - 1) + 1) = Event.tick q := by rwa [← hw]
  have hstep := E.age_succ_tick hqp htick'
  rwa [← hw] at hstep

theorem reported_zero (E : Execution n P) (q p : Fin n) : E.reported 0 q p = false := rfl

/-- The report flag is `true` at cut `k` iff a genuine timeout tick occurred at some cut `t ≤ k`. -/
theorem reported_eq_true_iff (E : Execution n P) (k : ℕ) (q p : Fin n) :
    E.reported k q p = true ↔
      ∃ t ≤ k, q ≠ p ∧ E.alive t q ∧ E.event t = Event.tick q ∧ P.m ≤ E.age t q p := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp [reported] at h
    · rintro ⟨t, ht, _, _, htick, _⟩
      have ht0 : t = 0 := by omega
      subst ht0
      rw [E.event_zero] at htick
      cases htick
  | succ k ih =>
    constructor
    · intro h
      simp only [reported] at h
      split_ifs at h with h1 h2
      · rcases ih.mp h1 with ⟨t, htk, hrest⟩
        exact ⟨t, Nat.le_succ_of_le htk, hrest⟩
      · exact ⟨k + 1, le_rfl, h2⟩
    · rintro ⟨t, htk, hrest⟩
      simp only [reported]
      by_cases hle : t ≤ k
      · have h1 : E.reported k q p = true := ih.mpr ⟨t, hle, hrest⟩
        rw [ite_eq_left h1]
      · have hEq : t = k + 1 := by omega
        subst hEq
        by_cases h1 : E.reported k q p = true
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_left hrest]

/-- Once latched, a suspicion report persists forever. -/
theorem reported_mono (E : Execution n P) {s t : ℕ} {q p : Fin n}
    (hst : s ≤ t) (hs : E.reported s q p = true) : E.reported t q p = true := by
  rw [E.reported_eq_true_iff] at hs ⊢
  rcases hs with ⟨u, hus, hrest⟩
  exact ⟨u, le_trans hus hst, hrest⟩

/-- No process ever suspects itself. -/
theorem reported_self (E : Execution n P) (k : ℕ) (q : Fin n) :
    E.reported k q q = false := by
  cases h : E.reported k q q with
  | false => rfl
  | true =>
    rcases (E.reported_eq_true_iff k q q).mp h with ⟨_, _, hne, _⟩
    exact (hne rfl).elim

/-- Once an observer has crashed, subsequent events (including deliveries to it)
    leave its report flag unchanged. -/
theorem reported_succ_of_dead (E : Execution n P) {k : ℕ} {q p : Fin n}
    (hdead : ¬ E.alive (k + 1) q) : E.reported (k + 1) q p = E.reported k q p := by
  simp only [reported]
  cases h : E.reported k q p with
  | true =>
    simp
  | false =>
    have hcond :
        ¬ (q ≠ p ∧ E.alive (k + 1) q ∧ E.event (k + 1) = Event.tick q ∧ P.m ≤ E.age (k + 1) q p) := by
      rintro ⟨_, halive, _⟩
      exact hdead halive
    simp [hcond]

/-! ### Part 1: Tick-Block Lower Elapsed Bound and Provenance Window -/

/-- The finite set of cuts in `(u, t]` at which process `q` performs a tick. -/
def ticksIn (E : Execution n P) (q : Fin n) (u t : ℕ) : Finset ℕ :=
  (Finset.Ioc u t).filter (fun w => E.event w = Event.tick q)

/-- Cut `u` is a reset cut for `(q, p)` if it is the initial cut `0` or a matching receipt. -/
def isReset (E : Execution n P) (u : ℕ) (q p : Fin n) : Prop :=
  u = 0 ∨ ∃ s : ℕ, E.event u = Event.recv q p s

lemma ticksIn_self (E : Execution n P) (q : Fin n) (u : ℕ) :
    E.ticksIn q u u = ∅ := by
  ext x
  simp only [ticksIn, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    omega
  · intro h
    simp at h

lemma ticksIn_succ_of_tick (E : Execution n P) {q : Fin n} {u t : ℕ}
    (hut : u ≤ t) (htick : E.event (t + 1) = Event.tick q) :
    (E.ticksIn q u (t + 1)).card = (E.ticksIn q u t).card + 1 := by
  have hEq : E.ticksIn q u (t + 1) = insert (t + 1) (E.ticksIn q u t) := by
    ext x
    simp only [ticksIn, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      by_cases hxt : x = t + 1
      · exact Or.inl hxt
      · exact Or.inr ⟨⟨h1, by omega⟩, hx⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hx⟩)
      · exact ⟨⟨by omega, le_rfl⟩, htick⟩
      · exact ⟨⟨h1, by omega⟩, hx⟩
  have hnotmem : t + 1 ∉ E.ticksIn q u t := by
    simp only [ticksIn, Finset.mem_filter, Finset.mem_Ioc]
    rintro ⟨⟨_, hle⟩, _⟩
    omega
  rw [hEq, Finset.card_insert_eq_ite, ite_eq_right hnotmem]

lemma ticksIn_succ_of_not_tick (E : Execution n P) {q : Fin n} {u t : ℕ}
    (_hut : u ≤ t) (hntick : E.event (t + 1) ≠ Event.tick q) :
    E.ticksIn q u (t + 1) = E.ticksIn q u t := by
  ext x
  simp only [ticksIn, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hx⟩
    have hne : x ≠ t + 1 := by
      intro h
      subst h
      exact hntick hx
    exact ⟨⟨h1, by omega⟩, hx⟩
  · rintro ⟨⟨h1, h2⟩, hx⟩
    exact ⟨⟨h1, by omega⟩, hx⟩

/-- A block of `k + 1` actual ticks of `q` spans at least `k * a` real time
    from its first tick to its last tick. -/
theorem tick_finset_elapsed (E : Execution n P) {q : Fin n} (k : ℕ) :
    ∀ (S : Finset ℕ) (hne : S.Nonempty),
      S.card = k + 1 →
      (∀ w ∈ S, E.event w = Event.tick q) →
      E.time (S.min' hne) + (k : ℝ) * P.a ≤ E.time (S.max' hne) := by
  induction k with
  | zero =>
    intro S hne hcard _
    rcases Finset.card_eq_one.mp hcard with ⟨x, hS⟩
    have hmin : S.min' hne = x := by
      have hm := Finset.min'_mem S hne
      exact Finset.mem_singleton.mp (hS ▸ hm)
    have hmax : S.max' hne = x := by
      have hm := Finset.max'_mem S hne
      exact Finset.mem_singleton.mp (hS ▸ hm)
    rw [hmin, hmax]
    simp
  | succ k ih =>
    intro S hne hcard hticks
    let hi := S.max' hne
    have hhi_mem : hi ∈ S := Finset.max'_mem S hne
    let S' := S.erase hi
    have hcard' : S'.card = k + 1 := by
      change (S.erase hi).card = k + 1
      rw [Finset.card_erase_of_mem hhi_mem]
      omega
    have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hticks' : ∀ w ∈ S', E.event w = Event.tick q := by
      intro w hw
      exact hticks w (Finset.mem_erase.mp hw).2
    have hih := ih S' hne' hcard' hticks'
    have hmin_le : S.min' hne ≤ S'.min' hne' :=
      Finset.min'_le S _ (Finset.mem_erase.mp (Finset.min'_mem S' hne')).2
    have htime_min : E.time (S.min' hne) ≤ E.time (S'.min' hne') :=
      E.time_mono hmin_le
    have hmax'_mem' : S'.max' hne' ∈ S' := Finset.max'_mem S' hne'
    have hmax'_ne : S'.max' hne' ≠ hi := (Finset.mem_erase.mp hmax'_mem').1
    have hmax'_mem : S'.max' hne' ∈ S := (Finset.mem_erase.mp hmax'_mem').2
    have hmax'_le : S'.max' hne' ≤ hi := Finset.le_max' S _ hmax'_mem
    have hmax'_lt : S'.max' hne' < hi := by omega
    have hstep : E.time (S'.max' hne') + P.a ≤ E.time hi :=
      E.tick_spacing hmax'_lt (hticks _ hmax'_mem) (hticks _ hhi_mem)
    have hmul : ((k + 1 : ℕ) : ℝ) * P.a = (k : ℝ) * P.a + P.a := by
      push_cast
      ring
    linarith

/-- Any finite set containing at least `k ≥ 1` ticks of `q` spans at least `(k - 1) * a` time. -/
theorem tick_finset_elapsed_ge (E : Execution n P) {q : Fin n} {S : Finset ℕ} {k : ℕ}
    (hk : 1 ≤ k) (hcard : k ≤ S.card)
    (hticks : ∀ w ∈ S, E.event w = Event.tick q) :
    ∃ (hne : S.Nonempty),
      E.time (S.min' hne) + ((k - 1 : ℕ) : ℝ) * P.a ≤ E.time (S.max' hne) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hne, ?_⟩
  have hbase := E.tick_finset_elapsed (S.card - 1) S hne (by omega) hticks
  have hle_nat : k - 1 ≤ S.card - 1 := by omega
  have hle_real : ((k - 1 : ℕ) : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
  have hmul : ((k - 1 : ℕ) : ℝ) * P.a ≤ ((S.card - 1 : ℕ) : ℝ) * P.a :=
    mul_le_mul_of_nonneg_right hle_real (le_of_lt P.ha_pos)
  linarith

/-- Provenance window: while `q` is alive at cut `t`, `age t q p` equals the number of
    ticks of `q` in `(u, t]` after a reset cut `u ≤ t` with no matching receipt in `(u, t]`. -/
theorem age_provenance_window (E : Execution n P) {t : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (halive : E.alive t q) :
    ∃ u ≤ t,
      E.isReset u q p ∧
      (∀ w, u < w → w ≤ t → ∀ s, E.event w ≠ Event.recv q p s) ∧
      E.age t q p = (E.ticksIn q u t).card := by
  induction t with
  | zero =>
    refine ⟨0, le_rfl, Or.inl rfl, ?_, ?_⟩
    · intro w hw1 hw2
      omega
    · rw [age_zero, ticksIn_self, Finset.card_empty]
  | succ t ih =>
    have halive_t : E.alive t q := E.alive_mono (Nat.le_succ t) halive
    rcases ih halive_t with ⟨u, hut, hreset, hnorecv, hcard⟩
    by_cases hrecv : ∃ s, E.event (t + 1) = Event.recv q p s
    · rcases hrecv with ⟨s, hs⟩
      refine ⟨t + 1, le_rfl, Or.inr ⟨s, hs⟩, ?_, ?_⟩
      · intro w hw1 hw2
        omega
      · rw [E.age_succ_recv halive hs, E.ticksIn_self, Finset.card_empty]
    · push Not at hrecv
      by_cases htick : E.event (t + 1) = Event.tick q
      · refine ⟨u, Nat.le_succ_of_le hut, hreset, ?_, ?_⟩
        · intro w hwu hwt s hws
          by_cases hweq : w = t + 1
          · subst hweq
            exact hrecv s hws
          · exact hnorecv w hwu (by omega) s hws
        · rw [E.age_succ_tick hqp htick, hcard, E.ticksIn_succ_of_tick hut htick]
      · refine ⟨u, Nat.le_succ_of_le hut, hreset, ?_, ?_⟩
        · intro w hwu hwt s hws
          by_cases hweq : w = t + 1
          · subst hweq
            exact hrecv s hws
          · exact hnorecv w hwu (by omega) s hws
        · rw [E.age_succ_other hqp htick hrecv, hcard, E.ticksIn_succ_of_not_tick hut htick]

/-- At any live cut `t` where `m ≤ age t q p`, there is a receipt-free provenance window
    `(u, t]` from a reset cut `u` whose ticks span at least `(m - 1) * a` time. -/
theorem timeout_window_and_elapsed (E : Execution n P) {t : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (halive : E.alive t q) (hage : P.m ≤ E.age t q p) :
    ∃ u ≤ t,
      E.isReset u q p ∧
      (∀ w, u < w → w ≤ t → ∀ s, E.event w ≠ Event.recv q p s) ∧
      ∃ (hne : (E.ticksIn q u t).Nonempty),
        E.time ((E.ticksIn q u t).min' hne) + ((P.m : ℝ) - 1) * P.a ≤
          E.time ((E.ticksIn q u t).max' hne) ∧
        E.time u + ((P.m : ℝ) - 1) * P.a ≤ E.time t := by
  rcases E.age_provenance_window hqp halive with ⟨u, hut, hreset, hnorecv, hcard⟩
  have hge : P.m ≤ (E.ticksIn q u t).card := by omega
  have hm1 : 1 ≤ P.m := by
    have := P.hm_ge_two
    omega
  have hticks : ∀ w ∈ E.ticksIn q u t, E.event w = Event.tick q := by
    intro w hw
    exact (Finset.mem_filter.mp hw).2
  rcases E.tick_finset_elapsed_ge hm1 hge hticks with ⟨hne, helapsed⟩
  have hcast : ((P.m - 1 : ℕ) : ℝ) = (P.m : ℝ) - 1 := cast_sub_one_eq hm1
  rw [hcast] at helapsed
  have hmin_mem : (E.ticksIn q u t).min' hne ∈ E.ticksIn q u t := Finset.min'_mem _ hne
  have hmax_mem : (E.ticksIn q u t).max' hne ∈ E.ticksIn q u t := Finset.max'_mem _ hne
  have hu_lt_min : u < (E.ticksIn q u t).min' hne :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmin_mem).1).1
  have hmax_le_t : (E.ticksIn q u t).max' hne ≤ t :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmax_mem).1).2
  have htime_u : E.time u ≤ E.time ((E.ticksIn q u t).min' hne) :=
    E.time_mono (le_of_lt hu_lt_min)
  have htime_t : E.time ((E.ticksIn q u t).max' hne) ≤ E.time t :=
    E.time_mono hmax_le_t
  exact ⟨u, hut, hreset, hnorecv, hne, helapsed, by linarith⟩

/-! ### Part 2: Strong Accuracy -/

/-- If sender `p` survives through `t` and `(m - 1) * a` time has elapsed since a reset cut `u`,
    then `p` ticks strictly after `u` by `time u + b` and the matching receipt arrives at `q`
    strictly in `(u, t)` with timestamp strictly less than `time t`. Handles both `u = 0`
    and same-time cut ties at `u`. -/
theorem receipt_in_window_of_alive_sender (E : Execution n P) {u t : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout) (hqp : q ≠ p) (hut : u ≤ t) (halive_p : E.alive t p)
    (helapsed : E.time u + ((P.m : ℝ) - 1) * P.a ≤ E.time t) :
    ∃ s r : ℕ,
      u < s ∧ s ≤ t ∧ E.event s = Event.tick p ∧ E.time s ≤ E.time u + P.b ∧
      u < r ∧ r < t ∧ E.event r = Event.recv q p s ∧
      E.time r ≤ E.time u + P.b + P.d ∧ E.time r < E.time t := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hgap : E.time u + P.b < E.time t := by
    have := hsafe
    unfold TimingParams.SafeTimeout at this
    have := P.hd_nonneg
    linarith
  rcases E.tick_max_gap hut hgap halive_p with ⟨s, hus, hst, hstick, hstime⟩
  rcases E.recv_deliver hstick hqp with ⟨r, hr⟩
  rcases E.recv_valid hr with ⟨_, _, hsr, hrtime⟩
  have hur : u < r := lt_trans hus hsr
  have hrtime_bound : E.time r ≤ E.time u + P.b + P.d := by linarith
  have hrtime_lt : E.time r < E.time t := by
    have := hsafe
    unfold TimingParams.SafeTimeout at this
    linarith
  have hrt : r < t := E.lt_of_time_lt hrtime_lt
  exact ⟨s, r, hus, hst, hstick, hstime, hur, hrt, hr, hrtime_bound, hrtime_lt⟩

/-- A live observer cannot reach age `m` for a peer that is still alive. -/
theorem no_false_timeout (E : Execution n P) {t : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout) (hqp : q ≠ p) (halive_q : E.alive t q) (halive_p : E.alive t p) :
    ¬ (P.m ≤ E.age t q p) := by
  intro hage
  rcases E.timeout_window_and_elapsed hqp halive_q hage with
    ⟨u, hut, _, hnorecv, _, _, helapsed⟩
  rcases E.receipt_in_window_of_alive_sender hsafe hqp hut halive_p helapsed with
    ⟨s, r, _, _, _, _, hur, hrt, hr, _, _⟩
  exact hnorecv r hur (le_of_lt hrt) s hr

/-- Strong accuracy for all observers, including observers that have crashed by cut `k`. -/
theorem strong_accuracy_all_observers (E : Execution n P) {k : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout) (halive_p : E.alive k p) : E.reported k q p = false := by
  cases h : E.reported k q p with
  | false => rfl
  | true =>
    rcases (E.reported_eq_true_iff k q p).mp h with ⟨t, htk, hqp, halive_q, _, hage⟩
    have halive_pt : E.alive t p := E.alive_mono htk halive_p
    exact (E.no_false_timeout hsafe hqp halive_q halive_pt hage).elim

/-! ### Part 3: Crash-Detection Deadline and Strong Completeness -/

/-- Every heartbeat from a process that crashes at cut `c` is delivered by `time c + d`. -/
theorem recv_time_le_crash_add_d (E : Execution n P) {c r s : ℕ} {q p : Fin n}
    (hcrash : E.event c = Event.crash p) (hrecv : E.event r = Event.recv q p s) :
    E.time r ≤ E.time c + P.d := by
  rcases E.recv_valid hrecv with ⟨_, hstick, _, hrtime⟩
  have hsc : s < c := E.tick_lt_crash hstick hcrash
  have hstime : E.time s ≤ E.time c := E.time_mono (le_of_lt hsc)
  linarith

/-- No receipt from `p` occurs at any cut with timestamp strictly after `time c + d`. -/
theorem no_recv_after_crash_deadline (E : Execution n P) {c w : ℕ} {q p : Fin n}
    (hcrash : E.event c = Event.crash p) (hgt : E.time c + P.d < E.time w) :
    ∀ s, E.event w ≠ Event.recv q p s := by
  intro s hrecv
  have hle := E.recv_time_le_crash_add_d hcrash hrecv
  linarith

/-- Whenever some process `q` is alive at `u + 1`, consecutive cut timestamps differ by at most `b`. -/
theorem time_step_le_b (E : Execution n P) {u : ℕ} {q : Fin n}
    (halive : E.alive (u + 1) q) : E.time (u + 1) ≤ E.time u + P.b := by
  by_contra h
  push Not at h
  rcases E.tick_max_gap (Nat.le_succ u) h halive with ⟨w, huw, hwu1, _, hwtime⟩
  have hw : w = u + 1 := by omega
  subst hw
  linarith

/-- Every correct observer `q` performs a tick strictly after any cut `u` within `b` time. -/
theorem next_tick_after (E : Execution n P) {q : Fin n} (hq : ∀ k, E.alive k q) (u : ℕ) :
    ∃ w, u < w ∧ E.event w = Event.tick q ∧ E.time w ≤ E.time u + P.b := by
  rcases E.time_divergent (E.time u + P.b) with ⟨v, hv⟩
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have huv : u ≤ v := by
    have hlt : E.time u < E.time v := by linarith
    exact le_of_lt (E.lt_of_time_lt hlt)
  rcases E.tick_max_gap huv hv (hq v) with ⟨w, huw, _, htick, hwtime⟩
  exact ⟨w, huw, htick, hwtime⟩

/-- Minimal crossing cut strictly past `time c + d` occurs by `time c + d + b`. -/
theorem exists_crossing_after_deadline (E : Execution n P) (c : ℕ) {q : Fin n}
    (hq : ∀ k, E.alive k q) :
    ∃ u₀, E.time c + P.d < E.time u₀ ∧ E.time u₀ ≤ E.time c + P.d + P.b := by
  classical
  have hex : ∃ k : ℕ, E.time c + P.d < E.time k := E.time_divergent (E.time c + P.d)
  let u₀ := Nat.find hex
  have hu₀_gt : E.time c + P.d < E.time u₀ := Nat.find_spec hex
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have htime0 : E.time u₀ = 0 := by rw [h0, E.time_zero]
    have hc_nonneg : 0 ≤ E.time c := E.time_nonneg c
    have hd_nonneg : 0 ≤ P.d := P.hd_nonneg
    linarith
  let u := u₀ - 1
  have hu : u₀ = u + 1 := by omega
  have hu_lt : u < u₀ := by omega
  have hu_le : E.time u ≤ E.time c + P.d := by
    have hnot : ¬ (E.time c + P.d < E.time u) := Nat.find_min hex hu_lt
    linarith
  have hstep : E.time (u + 1) ≤ E.time u + P.b := E.time_step_le_b (hq (u + 1))
  refine ⟨u₀, hu₀_gt, ?_⟩
  rw [hu]
  linarith

/-- A correct observer `q` performs a tick strictly after `time c + d` by `time c + d + 2 * b`. -/
theorem exists_tick_after_deadline (E : Execution n P) (c : ℕ) {q : Fin n}
    (hq : ∀ k, E.alive k q) :
    ∃ t₁, E.time c + P.d < E.time t₁ ∧ E.event t₁ = Event.tick q ∧
      E.time t₁ ≤ E.time c + P.d + 2 * P.b := by
  rcases E.exists_crossing_after_deadline c hq with ⟨u₀, hu₀_gt, hu₀_le⟩
  rcases E.next_tick_after hq u₀ with ⟨t₁, hu₀_lt, htick, ht₁_le⟩
  have ht₁_gt : E.time c + P.d < E.time t₁ :=
    lt_of_lt_of_le hu₀_gt (E.time_mono (le_of_lt hu₀_lt))
  exact ⟨t₁, ht₁_gt, htick, by linarith⟩

private lemma age_mono_after_deadline_aux (E : Execution n P) {c u : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (hcrash : E.event c = Event.crash p)
    (hgt : E.time c + P.d < E.time u) (d : ℕ) :
    E.age u q p ≤ E.age (u + d) q p := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hgt' : E.time c + P.d < E.time (u + d + 1) :=
      lt_of_lt_of_le hgt (E.time_mono (by omega))
    have hnorecv : ∀ s, E.event (u + d + 1) ≠ Event.recv q p s :=
      E.no_recv_after_crash_deadline hcrash hgt'
    by_cases htick : E.event (u + d + 1) = Event.tick q
    · have hstep := E.age_succ_tick hqp htick
      change E.age u q p ≤ E.age (u + d + 1) q p
      omega
    · have hstep := E.age_succ_other hqp htick hnorecv
      change E.age u q p ≤ E.age (u + d + 1) q p
      omega

/-- After the receipt deadline `time c + d`, `age` for `(q, p)` never resets and is nondecreasing. -/
theorem age_mono_after_deadline (E : Execution n P) {c u v : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (hcrash : E.event c = Event.crash p)
    (hgt : E.time c + P.d < E.time u) (huv : u ≤ v) :
    E.age u q p ≤ E.age v q p := by
  have hv : u + (v - u) = v := by omega
  rw [← hv]
  exact E.age_mono_after_deadline_aux hqp hcrash hgt (v - u)

/-- Starting from a first tick `t₁` of `q` strictly after `time c + d`, `k` additional ticks
    occur within `k * b` additional time and raise `age` to at least `k + 1`. -/
theorem iterated_ticks_from_first (E : Execution n P) {c t₁ : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (hcrash : E.event c = Event.crash p) (hq : ∀ k, E.alive k q)
    (ht₁_gt : E.time c + P.d < E.time t₁) (ht₁_tick : E.event t₁ = Event.tick q) :
    ∀ k : ℕ, ∃ w,
      t₁ ≤ w ∧
      E.event w = Event.tick q ∧
      k + 1 ≤ E.age w q p ∧
      E.time w ≤ E.time t₁ + (k : ℝ) * P.b := by
  intro k
  induction k with
  | zero =>
    have hage1 : E.age t₁ q p = E.age (t₁ - 1) q p + 1 := E.age_at_tick hqp ht₁_tick
    refine ⟨t₁, le_rfl, ht₁_tick, by omega, ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨w, ht₁w, _, hwage, hwtime⟩
    rcases E.next_tick_after hq w with ⟨w', hww', hw'tick, hw'time⟩
    have hw_gt : E.time c + P.d < E.time w :=
      lt_of_lt_of_le ht₁_gt (E.time_mono ht₁w)
    have hw_le_pred : w ≤ w' - 1 := by omega
    have hmono : E.age w q p ≤ E.age (w' - 1) q p :=
      E.age_mono_after_deadline hqp hcrash hw_gt hw_le_pred
    have hage' : E.age w' q p = E.age (w' - 1) q p + 1 :=
      E.age_at_tick hqp hw'tick
    have hcast : ((k + 1 : ℕ) : ℝ) * P.b = (k : ℝ) * P.b + P.b := by
      push_cast
      ring
    refine ⟨w', le_trans ht₁w (le_of_lt hww'), hw'tick, by omega, ?_⟩
    linarith

/-- Quantitative crash-detection deadline from the actual crash cut `c`: every correct
    peer `q ≠ p` permanently reports `p` by a cut `w` with `time w ≤ time c + d + (m + 1) * b`. -/
theorem crash_detection_deadline (E : Execution n P) {c : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (hcrash : E.event c = Event.crash p) (hq : ∀ k, E.alive k q) :
    ∃ w,
      E.time w ≤ E.time c + P.d + ((P.m : ℝ) + 1) * P.b ∧
      ∀ t ≥ w, E.reported t q p = true := by
  rcases E.exists_tick_after_deadline c hq with ⟨t₁, ht₁_gt, ht₁_tick, ht₁_le⟩
  rcases E.iterated_ticks_from_first hqp hcrash hq ht₁_gt ht₁_tick (P.m - 1) with
    ⟨w, _, hwtick, hwage, hwtime⟩
  have hm1 : 1 ≤ P.m := by
    have := P.hm_ge_two
    omega
  have hwage_m : P.m ≤ E.age w q p := by omega
  have hrep_w : E.reported w q p = true :=
    (E.reported_eq_true_iff w q p).mpr ⟨w, le_rfl, hqp, hq w, hwtick, hwage_m⟩
  have hcast : ((P.m - 1 : ℕ) : ℝ) = (P.m : ℝ) - 1 := cast_sub_one_eq hm1
  rw [hcast] at hwtime
  have halg : 2 * P.b + ((P.m : ℝ) - 1) * P.b = ((P.m : ℝ) + 1) * P.b := by ring
  refine ⟨w, by linarith, ?_⟩
  intro t htw
  exact E.reported_mono htw hrep_w

/-- Real-time corollary: at any cut strictly after `time c + d + (m + 1) * b`,
    every correct peer `q ≠ p` has already reported `p`. -/
theorem crash_detection_after_real_time (E : Execution n P) {c t : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (hcrash : E.event c = Event.crash p) (hq : ∀ k, E.alive k q)
    (htime : E.time c + P.d + ((P.m : ℝ) + 1) * P.b < E.time t) :
    E.reported t q p = true := by
  rcases E.crash_detection_deadline hqp hcrash hq with ⟨w, hwtime, hwrep⟩
  have hwt : w < t := E.lt_of_time_lt (lt_of_le_of_lt hwtime htime)
  exact hwrep t (le_of_lt hwt)

/-! ### Part 4: Export to `AsyncFailureDetector.History` and Perfection -/

/-- Forget timing details to export an `AsyncFailureDetector.History n`. -/
noncomputable def toHistory (E : Execution n P) : History n where
  alive := E.alive
  alive_mono := fun hst ht => E.alive_mono hst ht
  suspects := fun k q p => E.reported k q p = true

theorem toHistory_strongAccuracy (E : Execution n P) (hsafe : P.SafeTimeout) :
    E.toHistory.StrongAccuracy := by
  intro k p q halive_p _ hsus
  have hfalse : E.reported k q p = false := E.strong_accuracy_all_observers hsafe halive_p
  change E.reported k q p = true at hsus
  rw [hfalse] at hsus
  cases hsus

theorem toHistory_strongCompleteness (E : Execution n P) :
    E.toHistory.StrongCompleteness := by
  intro p hnc q hcq
  have hqp : q ≠ p := by
    intro hEq
    subst hEq
    exact hnc hcq
  rcases E.exists_crash_of_not_correct hnc with ⟨c, hcrash⟩
  rcases E.crash_detection_deadline hqp hcrash hcq with ⟨w, _, hwrep⟩
  exact ⟨w, hwrep⟩

/-- The timed crash-stop heartbeat detector implements a perfect failure detector. -/
theorem toHistory_perfect (E : Execution n P) (hsafe : P.SafeTimeout) :
    E.toHistory.StrongAccuracy ∧ E.toHistory.StrongCompleteness :=
  ⟨E.toHistory_strongAccuracy hsafe, E.toHistory_strongCompleteness⟩

/-- Over any finite population, strong completeness yields a single common detection cutoff. -/
theorem toHistory_common_completeness_cutoff (E : Execution n P) :
    ∃ T, ∀ p, ¬ E.toHistory.Correct p → ∀ q, E.toHistory.Correct q →
      ∀ t ≥ T, E.toHistory.suspects t q p :=
  (History.strongCompleteness_iff_common_cutoff E.toHistory).mp E.toHistory_strongCompleteness

end Execution

end DistributedAlgorithms.IOA.TimedHeartbeatDetector

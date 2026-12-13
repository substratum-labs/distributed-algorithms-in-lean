import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import DistributedAlgorithms.IOA.AsyncFailureDetector

namespace DistributedAlgorithms.IOA.AsyncFailureDetectorConsensus

open DistributedAlgorithms.IOA.AsyncFailureDetector

/-!
# Detector-Assisted Asynchronous Crash Consensus (Chandra–Toueg ◇S, Lynch §21.4)

This file formalizes the rotating-coordinator consensus algorithm of Chandra and Toueg (1996,
Figure 6 / Theorem 3) and Lynch (*Distributed Algorithms*, §21.4) in a timed event-history
specification over an asynchronous crash-stop network with a failure detector history `h`.

## Model & Causal Scope

* **Processes and Rounds**: Processes are indexed by `Fin n` (`0 < n`), executing sequential
  rounds `r = 1, 2, ...` with rotating coordinator `coord hpos r = r mod n`.
* **Crash-stop, no Byzantine creation**: Every event occurs at a timestamp `t : ℕ` while the
  acting process is alive (`h.alive t p`), and every message receipt (`recvP1`, `recvProp`,
  `recvReply`) and reliable-broadcast delivery (`rbDeliver`) has a strictly earlier matching
  send or broadcast event. Late messages are permitted (no upper bound on delivery latency).
* **Explicit per-recipient proposal sends (`sentProp`)**: Phase 2 (`proposed`) initiates
  per-recipient sends (`sentProp`). A correct coordinator eventually sends to every recipient
  (`fair_sendProp`), whereas a faulty coordinator may crash mid-loop and send to only a subset.
* **Per-round estimate/timestamp recurrence (`sentP1_round_succ`)**: Entering round `1` uses
  `(input p, 0)`. Entering round `r + 1` requires finishing round `r` strictly earlier and
  derives `(v, ts)` from `p`'s unique Phase 3 reply in round `r` (adopting `(v_prop, r)` on
  ACK, keeping `(v0, ts0)` unchanged on NACK).
* **Reliable broadcast (`rbCast`, `rbDeliver`)**: Specified abstractly with sender-origin
  integrity (`rb_integrity`), validity (`rb_validity`), and standard agreement (`rb_agreement`,
  for correct senders/deliverers). Decisions (`decided`) act on `rbDeliver` independently of
  the process's current round, guarded so each process decides at most once.
* **Fairness scope**: The separate `Fair` specification requires round progress only for
  correct processes that remain undecided. Fairness and delivery apply to locally
  enabled actions (`fair_start`, `fair_next_round`, `fair_propose`, `fair_sendProp`,
  `fair_reply_prop`, `fair_reply_suspect`, `fair_noncoord_finish`, `fair_coord_phase4`,
  `fair_decide`) and actual point-to-point sends (`deliver_P1`, `deliver_Prop`, `deliver_Reply`).
  No round-level progress, agreement, or quorum output is assumed.
* **Safety vs. Liveness separation**: `History.StrongCompleteness`, `History.EventualWeakAccuracy`,
  and `CorrectMajority` do **not** appear in `Execution` or any safety theorem (`one_shot_integrity`,
  `uniform_validity`, `uniform_agreement`); they enter exclusively in `termination` and its
  liveness helpers.
-/

/-- Rotating coordinator for round `r`, given `0 < n`: `r mod n`. -/
def coord {n : ℕ} (hn : 0 < n) (r : ℕ) : Fin n :=
  ⟨r % n, Nat.mod_lt r hn⟩

/-- A strict majority of processes are correct in failure-detector history `h`. -/
def CorrectMajority {n : ℕ} (h : History n) : Prop :=
  ∃ C : Finset (Fin n), (∀ p ∈ C, h.Correct p) ∧ 2 * C.card > n

/-- Any two strict-majority quorums over `Fin n` have a common member. -/
lemma quorum_inter_nonempty {n : ℕ} {Q1 Q2 : Finset (Fin n)}
    (h1 : 2 * Q1.card > n) (h2 : 2 * Q2.card > n) :
    ∃ q : Fin n, q ∈ Q1 ∧ q ∈ Q2 := by
  by_contra h
  have hdisj : Disjoint Q1 Q2 :=
    Finset.disjoint_left.mpr (fun q hq1 hq2 => h ⟨q, hq1, hq2⟩)
  have hunion : (Q1 ∪ Q2).card = Q1.card + Q2.card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (Q1 ∪ Q2).card ≤ n := by
    have hsub : (Q1 ∪ Q2).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hsub
    exact hsub
  omega

private lemma mul_add_mod_eq (n k m : ℕ) : (n * k + m) % n = m % n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_mod_right, ih]

/-- Periodicity of the rotating coordinator: for any process `c` and threshold `R`,
there is a round `r ≥ max 1 R` whose coordinator is `c`. -/
lemma exists_round_with_coord {n : ℕ} (hn : 0 < n) (c : Fin n) (R : ℕ) :
    ∃ r, 1 ≤ r ∧ R ≤ r ∧ coord hn r = c := by
  refine ⟨n * (R / n + 1) + c.val, ?_, ?_, ?_⟩
  · have hmul : n * (R / n + 1) = n * (R / n) + n := Nat.mul_succ n (R / n)
    omega
  · have hdiv : n * (R / n) + R % n = R := Nat.div_add_mod R n
    have hmod : R % n < n := Nat.mod_lt R hn
    have hmul : n * (R / n + 1) = n * (R / n) + n := Nat.mul_succ n (R / n)
    omega
  · apply Fin.ext
    change (n * (R / n + 1) + c.val) % n = c.val
    rw [mul_add_mod_eq, Nat.mod_eq_of_lt c.isLt]

/-- Every nonempty predicate on `ℕ` has a least witness. -/
private lemma exists_min_nat {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n0, P n0 ∧ ∀ m, P m → n0 ≤ m := by
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ k, P k → ∃ m, P m ∧ m < k := by
    intro k hpk
    apply Classical.byContradiction
    intro hlt_no
    apply hno
    refine ⟨k, hpk, fun m hpm => ?_⟩
    apply Classical.byContradiction
    intro hnotle
    exact hlt_no ⟨m, hpm, by omega⟩
  obtain ⟨n, hn⟩ := h
  have hfalse : ∀ k, ¬ P k := by
    intro k
    refine Nat.strongRecOn (motive := fun k => ¬ P k) k ?_
    intro k ih hpk
    obtain ⟨m, hpm, hlt⟩ := hstep k hpk
    exact ih m hlt hpm
  exact hfalse n hn

/-- Timed event-history execution of the Chandra–Toueg ◇S rotating-coordinator consensus
algorithm for a failure-detector history `h`, process count `n > 0`, and inputs `input`. -/
structure Execution {n : ℕ} {V : Type*}
    (h : History n) (hpos : 0 < n) (input : Fin n → V) where
  /-- Phase 1 send: process `p` starts round `r` at time `t` sending `(v, ts)` to `coord r`. -/
  sentP1 : Fin n → ℕ → V → ℕ → ℕ → Prop
  /-- Phase 1 receive: coordinator `c` receives `(q, r, v, ts)` at time `t`. -/
  recvP1 : Fin n → Fin n → ℕ → V → ℕ → ℕ → Prop
  /-- Phase 2 proposal choice: `coord r` selects proposal `v` for round `r` at time `t`. -/
  proposed : ℕ → V → ℕ → Prop
  /-- Explicit per-recipient Phase 2 send: `coord r` sends proposal `(r, v)` to `dst` at `t`. -/
  sentProp : ℕ → Fin n → V → ℕ → Prop
  /-- Phase 2 proposal receipt: process `p` receives proposal `(r, v)` at time `t`. -/
  recvProp : Fin n → ℕ → V → ℕ → Prop
  /-- Phase 3 reply send: `p` sends ACK (`true`) or NACK (`false`) for round `r` at time `t`. -/
  sentReply : Fin n → ℕ → Bool → ℕ → Prop
  /-- Phase 3 reply receipt: coordinator `c` receives reply `(q, r, b)` at time `t`. -/
  recvReply : Fin n → Fin n → ℕ → Bool → ℕ → Prop
  /-- Round exit: process `p` completes round `r` at time `t` (without deciding in Phase 4). -/
  finished : Fin n → ℕ → ℕ → Prop
  /-- Phase 4 decision broadcast: `coord r` initiates reliable broadcast of `v` at time `t`. -/
  rbCast : ℕ → V → ℕ → Prop
  /-- Reliable broadcast delivery: process `p` R-delivers decision value `v` at time `t`. -/
  rbDeliver : Fin n → ℕ → V → ℕ → Prop
  /-- Decision output: process `p` outputs decision `v` at time `t`. -/
  decided : Fin n → V → ℕ → Prop

  -- Phase 1 safety & per-round recurrence
  sentP1_spec : ∀ {p r v ts t}, sentP1 p r v ts t → 1 ≤ r ∧ h.alive t p
  sentP1_unique : ∀ {p r v1 ts1 t1 v2 ts2 t2},
    sentP1 p r v1 ts1 t1 → sentP1 p r v2 ts2 t2 → v1 = v2 ∧ ts1 = ts2 ∧ t1 = t2
  sentP1_round_one : ∀ {p v ts t}, sentP1 p 1 v ts t → v = input p ∧ ts = 0
  sentP1_round_succ : ∀ {p r v ts t}, 1 ≤ r → sentP1 p (r + 1) v ts t →
    (∃ t_fin, t_fin < t ∧ finished p r t_fin) ∧
    ∃ v0 ts0 t0 b t_rep,
      sentP1 p r v0 ts0 t0 ∧
      sentReply p r b t_rep ∧
      match b with
      | true  => ∃ v_prop t_rp, t_rp < t_rep ∧ recvProp p r v_prop t_rp ∧ v = v_prop ∧ ts = r
      | false => v = v0 ∧ ts = ts0

  -- Phase 1 channel integrity (no Byzantine creation)
  recvP1_origin : ∀ {c q r v ts t}, recvP1 c q r v ts t →
    c = coord hpos r ∧ h.alive t c ∧ ∃ t0, t0 < t ∧ sentP1 q r v ts t0

  -- Phase 2 safety (strict-majority maximal-stamp selection & unique proposal per round)
  proposed_spec : ∀ {r v t}, proposed r v t →
    1 ≤ r ∧ h.alive t (coord hpos r) ∧
    (∃ v0 ts0 t1, t1 < t ∧ sentP1 (coord hpos r) r v0 ts0 t1) ∧
    ∃ (Q1 : Finset (Fin n)) (val : Fin n → V) (st : Fin n → ℕ),
      2 * Q1.card > n ∧
      (∀ q ∈ Q1, ∃ tq, tq < t ∧ recvP1 (coord hpos r) q r (val q) (st q) tq) ∧
      (∃ qstar ∈ Q1, val qstar = v ∧ ∀ q ∈ Q1, st q ≤ st qstar)
  proposed_unique : ∀ {r v1 t1 v2 t2},
    proposed r v1 t1 → proposed r v2 t2 → v1 = v2 ∧ t1 = t2

  -- Phase 2 per-recipient send & channel integrity
  sentProp_origin : ∀ {r dst v t}, sentProp r dst v t →
    h.alive t (coord hpos r) ∧ ∃ t0, t0 ≤ t ∧ proposed r v t0
  recvProp_origin : ∀ {p r v t}, recvProp p r v t →
    h.alive t p ∧ ∃ t0, t0 < t ∧ sentProp r p v t0

  -- Phase 3 safety (exclusive ACK/NACK replies, causal predecessor in Phase 1)
  sentReply_spec : ∀ {p r b t}, sentReply p r b t →
    1 ≤ r ∧ h.alive t p ∧
    (∃ v0 ts0 t1, t1 < t ∧ sentP1 p r v0 ts0 t1) ∧
    match b with
    | true  => ∃ v t_rp, t_rp < t ∧ recvProp p r v t_rp
    | false => h.suspects t p (coord hpos r)
  sentReply_unique : ∀ {p r b1 t1 b2 t2},
    sentReply p r b1 t1 → sentReply p r b2 t2 → b1 = b2 ∧ t1 = t2
  recvReply_origin : ∀ {c q r b t}, recvReply c q r b t →
    c = coord hpos r ∧ h.alive t c ∧ ∃ t0, t0 < t ∧ sentReply q r b t0

  -- Phase 4 safety (round exit after a NACK quorum or after initiating reliable broadcast)
  finished_spec : ∀ {p r t}, finished p r t →
    1 ≤ r ∧ h.alive t p ∧
    (∃ b t_rep, t_rep < t ∧ sentReply p r b t_rep) ∧
    (p = coord hpos r →
      ((∃ v t_prop, t_prop < t ∧ proposed r v t_prop) ∧
        ∃ Q2 : Finset (Fin n),
          2 * Q2.card > n ∧
          (∀ q ∈ Q2, ∃ b tq, tq < t ∧ recvReply (coord hpos r) q r b tq) ∧
          (∃ q ∈ Q2, ∃ tq, tq < t ∧ recvReply (coord hpos r) q r false tq)) ∨
      (∃ v t_cast, t_cast < t ∧ rbCast r v t_cast))
  rbCast_spec : ∀ {r v t}, rbCast r v t →
    1 ≤ r ∧ h.alive t (coord hpos r) ∧
    (∃ t_prop, t_prop < t ∧ proposed r v t_prop) ∧
    (∃ b t_rep, t_rep < t ∧ sentReply (coord hpos r) r b t_rep) ∧
    ∃ Q2 : Finset (Fin n),
      2 * Q2.card > n ∧
      ∀ q ∈ Q2, ∃ tq, tq < t ∧ recvReply (coord hpos r) q r true tq

  finished_unique : ∀ {p r s t}, finished p r s → finished p r t → s = t
  rbCast_unique : ∀ {r v w s t}, rbCast r v s → rbCast r w t → v = w ∧ s = t

  -- Reliable broadcast integrity & decision guards
  rb_integrity : ∀ {p r v t}, rbDeliver p r v t →
    h.alive t p ∧ 1 ≤ r ∧ ∃ t0, t0 < t ∧ rbCast r v t0
  rbDeliver_unique : ∀ {p r v w s t}, rbDeliver p r v s → rbDeliver p r w t →
    v = w ∧ s = t
  decided_spec : ∀ {p v t}, decided p v t →
    h.alive t p ∧ ∃ r t0, t0 ≤ t ∧ rbDeliver p r v t0
  decided_first : ∀ {p v t}, decided p v t → ∀ v' t', t' < t → ¬ decided p v' t'
  decided_same_time : ∀ {p v1 v2 t}, decided p v1 t → decided p v2 t → v1 = v2

/-- The process has no decision output in this history. -/
def Execution.Undecided {n : ℕ} {V : Type*} {h : History n}
    {hpos : 0 < n} {input : Fin n → V} (e : Execution h hpos input)
    (p : Fin n) : Prop :=
  ∀ v t, ¬ e.decided p v t

/-- Local progress, point-to-point reliability, and reliable-broadcast liveness.
The round-action obligations only apply while the acting process remains undecided. -/
structure Fair {n : ℕ} {V : Type*} {h : History n}
    {hpos : 0 < n} {input : Fin n → V} (e : Execution h hpos input) : Prop where
  fair_start : ∀ {p}, h.Correct p → e.Undecided p → ∃ v ts t, e.sentP1 p 1 v ts t
  fair_next_round : ∀ {p r t_fin}, h.Correct p → e.Undecided p → 1 ≤ r → e.finished p r t_fin →
    ∃ v ts t, t_fin < t ∧ e.sentP1 p (r + 1) v ts t
  deliver_P1 : ∀ {q r v ts t0}, e.sentP1 q r v ts t0 → h.Correct (coord hpos r) →
    ∃ t, t0 < t ∧ e.recvP1 (coord hpos r) q r v ts t
  fair_propose : ∀ {r v0 ts0 t1} {Q1 : Finset (Fin n)},
    h.Correct (coord hpos r) → e.Undecided (coord hpos r) →
    e.sentP1 (coord hpos r) r v0 ts0 t1 →
    2 * Q1.card > n →
    (∀ q ∈ Q1, ∃ v ts tq, e.recvP1 (coord hpos r) q r v ts tq) →
    ∃ v t, e.proposed r v t
  fair_sendProp : ∀ {r v t0}, e.proposed r v t0 → h.Correct (coord hpos r) → e.Undecided (coord hpos r) →
    ∀ dst, ∃ t, t0 ≤ t ∧ e.sentProp r dst v t
  deliver_Prop : ∀ {r p v t0}, e.sentProp r p v t0 → h.Correct p →
    ∃ t, t0 < t ∧ e.recvProp p r v t
  fair_reply_prop : ∀ {p r v0 ts0 t1 v t2},
    h.Correct p → e.Undecided p → e.sentP1 p r v0 ts0 t1 → e.recvProp p r v t2 →
    ∃ b t, e.sentReply p r b t
  fair_reply_suspect : ∀ {p r v0 ts0 t1},
    h.Correct p → e.Undecided p → p ≠ coord hpos r → e.sentP1 p r v0 ts0 t1 →
    (∃ T, ∀ t ≥ T, h.suspects t p (coord hpos r)) →
    ∃ b t, e.sentReply p r b t
  deliver_Reply : ∀ {q r b t0}, e.sentReply q r b t0 → h.Correct (coord hpos r) →
    ∃ t, t0 < t ∧ e.recvReply (coord hpos r) q r b t
  fair_noncoord_finish : ∀ {p r b t_rep},
    h.Correct p → e.Undecided p → p ≠ coord hpos r → e.sentReply p r b t_rep →
    ∃ t_fin, t_rep < t_fin ∧ e.finished p r t_fin
  fair_coord_phase4 : ∀ {r v t_prop b0 t_rep} {Q2 : Finset (Fin n)},
    h.Correct (coord hpos r) → e.Undecided (coord hpos r) →
    e.proposed r v t_prop →
    e.sentReply (coord hpos r) r b0 t_rep →
    2 * Q2.card > n →
    (∀ q ∈ Q2, ∃ b tq, e.recvReply (coord hpos r) q r b tq) →
    (∃ t_fin, e.finished (coord hpos r) r t_fin) ∨ (∃ v' t_bc, e.rbCast r v' t_bc)

  -- Reliable broadcast validity & agreement, and local decision fairness
  rb_validity : ∀ {r v t0}, e.rbCast r v t0 → h.Correct (coord hpos r) →
    ∃ t, t0 < t ∧ e.rbDeliver (coord hpos r) r v t
  rb_agreement : ∀ {p q r v t0}, h.Correct p → e.rbDeliver p r v t0 → h.Correct q →
    ∃ t, e.rbDeliver q r v t
  fair_decide : ∀ {p r v t0}, h.Correct p → e.rbDeliver p r v t0 →
    (∃ v' t', t' < t0 ∧ e.decided p v' t') ∨ (∃ t, t0 ≤ t ∧ e.decided p v t)

namespace Execution

variable {n : ℕ} {V : Type*} {h : History n} {hpos : 0 < n} {input : Fin n → V}
variable (e : Execution h hpos input)

/-! ## Section 1: Per-Round Timestamp & Estimate Provenance (Safety Helpers) -/

/-- Every Phase 1 timestamp sent in round `r` is strictly less than `r`. -/
lemma sentP1_ts_lt : ∀ {r p v ts t}, e.sentP1 p r v ts t → ts < r := by
  intro r
  induction r with
  | zero =>
    intro p v ts t hsp
    have h1 := (e.sentP1_spec hsp).1
    omega
  | succ k ih =>
    intro p v ts t hsp
    cases k with
    | zero =>
      have h0 := e.sentP1_round_one hsp
      omega
    | succ m =>
      obtain ⟨_, v0, ts0, t0, b, t_rep, hp0, _, hmatch⟩ :=
        e.sentP1_round_succ (by omega : 1 ≤ m + 1) hsp
      cases b with
      | true =>
        obtain ⟨_, _, _, _, _, hts⟩ := hmatch
        omega
      | false =>
        obtain ⟨_, hts⟩ := hmatch
        have hlt := ih hp0
        omega

/-- Once a process ACKs in round `r0`, its Phase 1 timestamp in every later round `r > r0`
is at least `r0`. -/
lemma sentP1_ts_ge_of_ack :
    ∀ {r p r0 v ts t t_rep},
      e.sentReply p r0 true t_rep → r0 < r → e.sentP1 p r v ts t → r0 ≤ ts := by
  intro r
  induction r with
  | zero =>
    intro p r0 v ts t t_rep _ hlt _
    omega
  | succ k ih =>
    intro p r0 v ts t t_rep hack hlt hp
    have hr0 : 1 ≤ r0 := (e.sentReply_spec hack).1
    have hk : 1 ≤ k := by omega
    obtain ⟨_, v0, ts0, t0, b, t_rep', hp0, hrep', hmatch⟩ :=
      e.sentP1_round_succ hk hp
    by_cases heq : r0 = k
    · subst heq
      have hb : b = true := (e.sentReply_unique hrep' hack).1
      subst hb
      obtain ⟨_, _, _, _, _, hts⟩ := hmatch
      omega
    · have hlt' : r0 < k := by omega
      have hge0 : r0 ≤ ts0 := ih hack hlt' hp0
      cases b with
      | true =>
        obtain ⟨_, _, _, _, _, hts⟩ := hmatch
        omega
      | false =>
        obtain ⟨_, hts⟩ := hmatch
        omega

/-- Estimate provenance: every Phase 1 estimate with stamp `0` is the sender's input, and
every Phase 1 estimate with stamp `ts ≥ 1` was proposed in round `ts`. -/
lemma sentP1_provenance :
    ∀ {r p v ts t}, e.sentP1 p r v ts t →
      (ts = 0 ∧ v = input p) ∨ (1 ≤ ts ∧ ∃ t_prop, e.proposed ts v t_prop) := by
  intro r
  induction r with
  | zero =>
    intro p v ts t hsp
    have h1 := (e.sentP1_spec hsp).1
    omega
  | succ k ih =>
    intro p v ts t hsp
    cases k with
    | zero =>
      obtain ⟨hv, hts⟩ := e.sentP1_round_one hsp
      exact Or.inl ⟨hts, hv⟩
    | succ m =>
      obtain ⟨_, v0, ts0, t0, b, t_rep, hp0, _, hmatch⟩ :=
        e.sentP1_round_succ (by omega : 1 ≤ m + 1) hsp
      cases b with
      | true =>
        obtain ⟨v_prop, t_rp, _, hrp, hv, hts⟩ := hmatch
        obtain ⟨_, t_sp, _, hsp_prop⟩ := e.recvProp_origin hrp
        obtain ⟨_, t_prop, _, hprop⟩ := e.sentProp_origin hsp_prop
        right
        refine ⟨by omega, t_prop, ?_⟩
        rw [hts, hv]
        exact hprop
      | false =>
        obtain ⟨hv, hts⟩ := hmatch
        rw [hv, hts]
        exact ih hp0

/-! ## Section 2: Uniform Safety (One-Shot Integrity, Validity, Locking & Agreement) -/

/-- **One-Shot Integrity**: Every process decides at most once, with a unique value and time. -/
theorem one_shot_integrity {p : Fin n} {v1 v2 : V} {t1 t2 : ℕ}
    (h1 : e.decided p v1 t1) (h2 : e.decided p v2 t2) :
    v1 = v2 ∧ t1 = t2 := by
  rcases Nat.lt_trichotomy t1 t2 with hlt | heq | hgt
  · exact False.elim (e.decided_first h2 v1 t1 hlt h1)
  · subst heq
    exact ⟨e.decided_same_time h1 h2, rfl⟩
  · exact False.elim (e.decided_first h1 v2 t2 hgt h2)

/-- Strict-dependency induction: every proposed value is the initial input of some process. -/
theorem proposed_validity {r : ℕ} {v : V} {t : ℕ} (hprop : e.proposed r v t) :
    ∃ p : Fin n, v = input p := by
  let P : ℕ → Prop := fun r => ∀ v t, e.proposed r v t → ∃ p : Fin n, v = input p
  suffices hP : P r from hP v t hprop
  refine Nat.strongRecOn (motive := P) r ?_
  intro r ih v t hprop
  obtain ⟨_, _, _, Q1, val, st, _, hrecv, qstar, hqstar, hval, _⟩ :=
    e.proposed_spec hprop
  obtain ⟨tq, _, hrq⟩ := hrecv qstar hqstar
  obtain ⟨_, _, t0, _, hsp1⟩ := e.recvP1_origin hrq
  have hlt : st qstar < r := e.sentP1_ts_lt hsp1
  rcases e.sentP1_provenance hsp1 with ⟨_, hvin⟩ | ⟨_, t', hprop'⟩
  · exact ⟨qstar, hval.symm.trans hvin⟩
  · rw [← hval]
    exact ih (st qstar) hlt (val qstar) t' hprop'

/-- Every decision traces back to a coordinator `rbCast` in some round `r ≥ 1`. -/
lemma decided_from_rbCast {p : Fin n} {v : V} {t : ℕ} (hdec : e.decided p v t) :
    ∃ r t_bc, 1 ≤ r ∧ e.rbCast r v t_bc := by
  obtain ⟨_, r, t_del, _, hdel⟩ := e.decided_spec hdec
  obtain ⟨_, hr, t_bc, _, hbc⟩ := e.rb_integrity hdel
  exact ⟨r, t_bc, hr, hbc⟩

/-- **Uniform Validity**: Every value decided by any process (correct or faulty) is some
process's initial input. Requires no failure-detector accuracy, completeness, or correct majority. -/
theorem uniform_validity {p : Fin n} {v : V} {t : ℕ} (hdec : e.decided p v t) :
    ∃ q : Fin n, v = input q := by
  obtain ⟨r, t_bc, _, hbc⟩ := e.decided_from_rbCast hdec
  obtain ⟨_, _, ⟨t_prop, _, hprop⟩, _⟩ := e.rbCast_spec hbc
  exact e.proposed_validity hprop

/-- Round `r0` is **locked** on value `v0` if `coord r0` proposed `v0` and a strict majority
of processes sent `ACK` in round `r0`. -/
def Locked (r0 : ℕ) (v0 : V) : Prop :=
  (∃ t_prop, e.proposed r0 v0 t_prop) ∧
  ∃ Q : Finset (Fin n), 2 * Q.card > n ∧
    ∀ q ∈ Q, ∃ t_rep, e.sentReply q r0 true t_rep

/-- Any round in which a coordinator initiates reliable decision broadcast is locked on
the broadcast value. -/
lemma rbCast_locked {r : ℕ} {v : V} {t : ℕ} (hbc : e.rbCast r v t) :
    e.Locked r v := by
  obtain ⟨_, _, ⟨t_prop, _, hprop⟩, _, Q2, hQ2_card, hQ2⟩ := e.rbCast_spec hbc
  refine ⟨⟨t_prop, hprop⟩, Q2, hQ2_card, ?_⟩
  intro q hq
  obtain ⟨tq, _, hrq⟩ := hQ2 q hq
  obtain ⟨_, _, t_rep, _, hrep⟩ := e.recvReply_origin hrq
  exact ⟨t_rep, hrep⟩

/-- **Locking Theorem**: If round `r0` is locked on `v0`, then every proposal in every
round `r ≥ r0` equals `v0`. -/
theorem locked_forces_proposals {r0 r : ℕ} {v0 v : V} {t : ℕ}
    (hlock : e.Locked r0 v0) (hle : r0 ≤ r) (hprop : e.proposed r v t) :
    v = v0 := by
  let P : ℕ → Prop := fun r => r0 ≤ r → ∀ v t, e.proposed r v t → v = v0
  suffices hP : P r from hP hle v t hprop
  refine Nat.strongRecOn (motive := P) r ?_
  intro r ih hle v t hprop
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · obtain ⟨⟨t0, hprop0⟩, _⟩ := hlock
    exact (e.proposed_unique hprop hprop0).1
  · obtain ⟨⟨t0, hprop0⟩, Q_ack, hQ_ack_card, hQ_ack⟩ := hlock
    have hr0_pos : 1 ≤ r0 := (e.proposed_spec hprop0).1
    obtain ⟨_, _, _, Q1, val, st, hQ1_card, hQ1_recv, qstar, hqstar, hval, hmax⟩ :=
      e.proposed_spec hprop
    obtain ⟨q0, hq0_ack, hq0_Q1⟩ := quorum_inter_nonempty hQ_ack_card hQ1_card
    obtain ⟨t_rep0, hack0⟩ := hQ_ack q0 hq0_ack
    obtain ⟨tq0, _, hrecv0⟩ := hQ1_recv q0 hq0_Q1
    obtain ⟨_, _, ts0, _, hsp0⟩ := e.recvP1_origin hrecv0
    have hst0_ge : r0 ≤ st q0 := e.sentP1_ts_ge_of_ack hack0 hlt hsp0
    have hst_star_ge : r0 ≤ st qstar := Nat.le_trans hst0_ge (hmax q0 hq0_Q1)
    obtain ⟨tqs, _, hrecvs⟩ := hQ1_recv qstar hqstar
    obtain ⟨_, _, tss, _, hsps⟩ := e.recvP1_origin hrecvs
    have hst_star_lt : st qstar < r := e.sentP1_ts_lt hsps
    rcases e.sentP1_provenance hsps with ⟨hst_zero, _⟩ | ⟨_, t', hprop'⟩
    · omega
    · rw [← hval]
      exact ih (st qstar) hst_star_lt hst_star_ge (val qstar) t' hprop'

/-- **First Locked Round Theorem**: Whenever any round is locked, there exists a least
locked round `r0` whose value `v0` is forced on every proposal in every round `r ≥ r0`. -/
theorem exists_first_locked_round (hlock : ∃ r v, e.Locked r v) :
    ∃ r0 v0, e.Locked r0 v0 ∧
      (∀ r v, e.Locked r v → r0 ≤ r) ∧
      (∀ r v t, r0 ≤ r → e.proposed r v t → v = v0) := by
  obtain ⟨r0, ⟨v0, hv0⟩, hmin⟩ :=
    exists_min_nat (P := fun r => ∃ v, e.Locked r v) hlock
  refine ⟨r0, v0, hv0, ?_, ?_⟩
  · intro r v hrv
    exact hmin r ⟨v, hrv⟩
  · intro r v t hle hprop
    exact e.locked_forces_proposals hv0 hle hprop

/-- **Uniform Agreement**: Any two decisions (even by processes that subsequently crash)
agree on the same value. Requires no failure-detector accuracy, completeness, or correct
majority. -/
theorem uniform_agreement {p1 p2 : Fin n} {v1 v2 : V} {t1 t2 : ℕ}
    (h1 : e.decided p1 v1 t1) (h2 : e.decided p2 v2 t2) :
    v1 = v2 := by
  obtain ⟨r1, t_bc1, _, hbc1⟩ := e.decided_from_rbCast h1
  obtain ⟨r2, t_bc2, _, hbc2⟩ := e.decided_from_rbCast h2
  have hlock1 : e.Locked r1 v1 := e.rbCast_locked hbc1
  have hlock2 : e.Locked r2 v2 := e.rbCast_locked hbc2
  obtain ⟨r0, v0, _, hmin, hforce⟩ := e.exists_first_locked_round ⟨r1, v1, hlock1⟩
  have hle1 : r0 ≤ r1 := hmin r1 v1 hlock1
  have hle2 : r0 ≤ r2 := hmin r2 v2 hlock2
  obtain ⟨⟨t_prop1, hprop1⟩, _⟩ := hlock1
  obtain ⟨⟨t_prop2, hprop2⟩, _⟩ := hlock2
  have hv1 : v1 = v0 := hforce r1 v1 t_prop1 hle1 hprop1
  have hv2 : v2 = v0 := hforce r2 v2 t_prop2 hle2 hprop2
  exact hv1.trans hv2.symm

/-! ## Section 3: Causal Time Lower Bounds & Liveness (Termination) -/

private lemma sentP1_time_ge_aux :
    ∀ {k : ℕ} {p : Fin n} {v : V} {ts t : ℕ},
      e.sentP1 p (k + 1) v ts t → k ≤ t := by
  intro k
  induction k with
  | zero =>
    intro p v ts t _
    exact Nat.zero_le t
  | succ m ih =>
    intro p v ts t hsp
    obtain ⟨⟨t_fin, hlt1, hfin⟩, _⟩ :=
      e.sentP1_round_succ (by omega : 1 ≤ m + 1) hsp
    obtain ⟨_, _, ⟨b, t_rep, hlt2, hrep⟩, _⟩ := e.finished_spec hfin
    obtain ⟨_, _, ⟨v0, ts0, t0, hlt3, hsp0⟩, _⟩ := e.sentReply_spec hrep
    have hge : m ≤ t0 := ih hsp0
    omega

/-- Strictly increasing round entry times: entering round `r ≥ 1` occurs at time `t ≥ r - 1`. -/
lemma sentP1_time_ge {p : Fin n} {r : ℕ} {v : V} {ts t : ℕ}
    (hsp : e.sentP1 p r v ts t) : r - 1 ≤ t := by
  cases r with
  | zero =>
    have h1 := (e.sentP1_spec hsp).1
    omega
  | succ k =>
    exact e.sentP1_time_ge_aux hsp

/-- Every Phase 3 reply in round `r` (by any process, correct or eventually faulty)
occurs at a time `t ≥ r`. -/
lemma sentReply_time_ge {p : Fin n} {r : ℕ} {b : Bool} {t : ℕ}
    (hrep : e.sentReply p r b t) : r ≤ t := by
  obtain ⟨hr, _, ⟨v0, ts0, t0, hlt, hsp1⟩, _⟩ := e.sentReply_spec hrep
  have hge : r - 1 ≤ t0 := e.sentP1_time_ge hsp1
  omega

/-- If no correct process ever decides, no correct coordinator can initiate `rbCast`. -/
lemma no_correct_rbCast_of_no_decide (F : Fair e)
    (hno : ∀ p, h.Correct p → ∀ v t, ¬ e.decided p v t)
    {r : ℕ} {v : V} {t : ℕ}
    (hc : h.Correct (coord hpos r)) (hbc : e.rbCast r v t) : False := by
  obtain ⟨t1, _, hdel⟩ := F.rb_validity hbc hc
  rcases F.fair_decide hc hdel with ⟨v', t', _, hdec⟩ | ⟨t', _, hdec⟩
  · exact hno (coord hpos r) hc v' t' hdec
  · exact hno (coord hpos r) hc v t' hdec

/-- Single-round progress: assuming strong completeness, a strict majority of correct
processes, and that no correct process ever decides, if all correct processes reach round
`r ≥ 1`, then all correct processes reach round `r + 1`. -/
lemma correct_advance_round (F : Fair e)
    (hComp : h.StrongCompleteness)
    (hMaj : CorrectMajority h)
    (hno : ∀ p, h.Correct p → ∀ v t, ¬ e.decided p v t)
    {r : ℕ} (hr : 1 ≤ r)
    (hreach : ∀ p, h.Correct p → ∃ v ts t, e.sentP1 p r v ts t) :
    ∀ p, h.Correct p → ∃ v ts t, e.sentP1 p (r + 1) v ts t := by
  obtain ⟨C, hC, hC_card⟩ := hMaj
  have hfin : ∀ p, h.Correct p → ∃ t_fin, e.finished p r t_fin := by
    by_cases hc : h.Correct (coord hpos r)
    · -- Case 1: round `r` coordinator is correct
      obtain ⟨vc, tsc, tc, hsp1_c⟩ := hreach (coord hpos r) hc
      have hrecvP1 : ∀ q ∈ C, ∃ v ts tq, e.recvP1 (coord hpos r) q r v ts tq := by
        intro q hq
        obtain ⟨vq, tsq, tq0, hsp1_q⟩ := hreach q (hC q hq)
        obtain ⟨tq, _, hrq⟩ := F.deliver_P1 hsp1_q hc
        exact ⟨vq, tsq, tq, hrq⟩
      obtain ⟨v_prop, t_prop, hprop⟩ := F.fair_propose hc (hno _ hc) hsp1_c hC_card hrecvP1
      have hrep_corr : ∀ p, h.Correct p → ∃ b t_rep, e.sentReply p r b t_rep := by
        intro p hp
        obtain ⟨vp, tsp, tp, hsp1_p⟩ := hreach p hp
        obtain ⟨t_sp, _, hsent_p⟩ := F.fair_sendProp hprop hc (hno _ hc) p
        obtain ⟨t_rp, _, hrecv_p⟩ := F.deliver_Prop hsent_p hp
        exact F.fair_reply_prop hp (hno _ hp) hsp1_p hrecv_p
      intro p hp
      by_cases hpc : p = coord hpos r
      · rw [hpc]
        obtain ⟨bc, t_repc, hrepc⟩ := hrep_corr (coord hpos r) hc
        have hrecvRep : ∀ q ∈ C, ∃ b tq, e.recvReply (coord hpos r) q r b tq := by
          intro q hq
          obtain ⟨bq, tq0, hrep_q⟩ := hrep_corr q (hC q hq)
          obtain ⟨tq, _, hrq⟩ := F.deliver_Reply hrep_q hc
          exact ⟨bq, tq, hrq⟩
        rcases F.fair_coord_phase4 hc (hno _ hc) hprop hrepc hC_card hrecvRep with
          ⟨t_fin, hfin_c⟩ | ⟨v', t_bc, hbc⟩
        · exact ⟨t_fin, hfin_c⟩
        · exact False.elim (e.no_correct_rbCast_of_no_decide F hno hc hbc)
      · obtain ⟨bp, t_repp, hrepp⟩ := hrep_corr p hp
        obtain ⟨t_fin, _, hfin_p⟩ := F.fair_noncoord_finish hp (hno _ hp) hpc hrepp
        exact ⟨t_fin, hfin_p⟩
    · -- Case 2: round `r` coordinator is faulty; strong completeness unblocks every correct node
      intro p hp
      have hpc : p ≠ coord hpos r := by
        intro heq
        exact hc (heq ▸ hp)
      obtain ⟨vp, tsp, tp, hsp1_p⟩ := hreach p hp
      have hsusp : ∃ T, ∀ t ≥ T, h.suspects t p (coord hpos r) :=
        hComp (coord hpos r) hc p hp
      obtain ⟨bp, t_repp, hrepp⟩ := F.fair_reply_suspect hp (hno _ hp) hpc hsp1_p hsusp
      obtain ⟨t_fin, _, hfin_p⟩ := F.fair_noncoord_finish hp (hno _ hp) hpc hrepp
      exact ⟨t_fin, hfin_p⟩
  intro p hp
  obtain ⟨t_fin, hfin_p⟩ := hfin p hp
  obtain ⟨v, ts, t, _, hsp1_next⟩ := F.fair_next_round hp (hno _ hp) hr hfin_p
  exact ⟨v, ts, t, hsp1_next⟩

/-- **Unblocked-Rounds Progress Theorem**: Conditional on no correct process deciding,
strong completeness and a surviving majority imply every correct process enters every
round `r ≥ 1`. -/
theorem all_correct_reach_round (F : Fair e)
    (hComp : h.StrongCompleteness)
    (hMaj : CorrectMajority h)
    (hno : ∀ p, h.Correct p → ∀ v t, ¬ e.decided p v t) :
    ∀ r, 1 ≤ r → ∀ p, h.Correct p → ∃ v ts t, e.sentP1 p r v ts t := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro p hp
      exact F.fair_start hp (hno _ hp)
    | succ m =>
      exact e.correct_advance_round F hComp hMaj hno (by omega : 1 ≤ m + 1)
        (ih (by omega : 1 ≤ m + 1))

/-- **No-NACK Guard in an Accurate Round**: Once `r ≥ T` and `coord r = cstar` is never
suspected by any alive process at times `t ≥ T`, no process (not even one that crashes
later) can send a `NACK` in round `r`, because every reply in round `r` occurs at `t ≥ r ≥ T`
while the sender is alive. -/
lemma no_nack_in_accurate_round
    {cstar : Fin n} {T r : ℕ}
    (hacc : ∀ t ≥ T, ∀ q, h.alive t q → ¬ h.suspects t q cstar)
    (hrT : T ≤ r) (hrc : coord hpos r = cstar) :
    ∀ q t, ¬ e.sentReply q r false t := by
  intro q t hnack
  have hge : r ≤ t := e.sentReply_time_ge hnack
  obtain ⟨_, halive, _, hsusp⟩ := e.sentReply_spec hnack
  rw [hrc] at hsusp
  exact hacc t (Nat.le_trans hrT hge) q halive hsusp

/-- At least one correct process eventually decides under strong completeness, eventual
weak accuracy, and a strict majority of correct processes. -/
theorem some_correct_decides (F : Fair e)
    (hComp : h.StrongCompleteness)
    (hAcc : h.EventualWeakAccuracy)
    (hMaj : CorrectMajority h) :
    ∃ p, h.Correct p ∧ ∃ v t, e.decided p v t := by
  by_contra hno_ex
  have hno : ∀ p, h.Correct p → ∀ v t, ¬ e.decided p v t := by
    intro p hp v t hdec
    exact hno_ex ⟨p, hp, v, t, hdec⟩
  obtain ⟨cstar, hcstar, T, hacc⟩ := hAcc
  obtain ⟨rstar, hrstar_pos, hrstar_ge, hrstar_coord⟩ :=
    exists_round_with_coord hpos cstar T
  have hno_nack : ∀ q t, ¬ e.sentReply q rstar false t :=
    e.no_nack_in_accurate_round hacc hrstar_ge hrstar_coord
  have hreach : ∀ p, h.Correct p → ∃ v ts t, e.sentP1 p rstar v ts t :=
    e.all_correct_reach_round F hComp hMaj hno rstar hrstar_pos
  obtain ⟨C, hC, hC_card⟩ := hMaj
  have hc_corr : h.Correct (coord hpos rstar) := by
    rw [hrstar_coord]
    exact hcstar
  obtain ⟨vc, tsc, tc, hsp1_c⟩ := hreach (coord hpos rstar) hc_corr
  have hrecvP1 : ∀ q ∈ C, ∃ v ts tq, e.recvP1 (coord hpos rstar) q rstar v ts tq := by
    intro q hq
    obtain ⟨vq, tsq, tq0, hsp1_q⟩ := hreach q (hC q hq)
    obtain ⟨tq, _, hrq⟩ := F.deliver_P1 hsp1_q hc_corr
    exact ⟨vq, tsq, tq, hrq⟩
  obtain ⟨v_prop, t_prop, hprop⟩ := F.fair_propose hc_corr (hno _ hc_corr) hsp1_c hC_card hrecvP1
  have hrep_corr : ∀ p, h.Correct p → ∃ b t_rep, e.sentReply p rstar b t_rep := by
    intro p hp
    obtain ⟨vp, tsp, tp, hsp1_p⟩ := hreach p hp
    obtain ⟨t_sp, _, hsent_p⟩ := F.fair_sendProp hprop hc_corr (hno _ hc_corr) p
    obtain ⟨t_rp, _, hrecv_p⟩ := F.deliver_Prop hsent_p hp
    exact F.fair_reply_prop hp (hno _ hp) hsp1_p hrecv_p
  obtain ⟨bc, t_repc, hrepc⟩ := hrep_corr (coord hpos rstar) hc_corr
  have hrecvRep : ∀ q ∈ C, ∃ b tq, e.recvReply (coord hpos rstar) q rstar b tq := by
    intro q hq
    obtain ⟨bq, tq0, hrep_q⟩ := hrep_corr q (hC q hq)
    obtain ⟨tq, _, hrq⟩ := F.deliver_Reply hrep_q hc_corr
    exact ⟨bq, tq, hrq⟩
  rcases F.fair_coord_phase4 hc_corr (hno _ hc_corr) hprop hrepc hC_card hrecvRep with
    ⟨t_fin, hfin_c⟩ | ⟨v', t_bc, hbc⟩
  · obtain ⟨_, _, _, hcoord_fin⟩ := e.finished_spec hfin_c
    rcases hcoord_fin rfl with ⟨_, Q2, _, _, q, _, tq, _, hrecv_nack⟩ | ⟨v, t_cast, _, hcast⟩
    · obtain ⟨_, _, t_nack, _, hnack⟩ := e.recvReply_origin hrecv_nack
      exact hno_nack q t_nack hnack
    · exact e.no_correct_rbCast_of_no_decide F hno hc_corr hcast
  · exact e.no_correct_rbCast_of_no_decide F hno hc_corr hbc

/-- **Termination**: Every correct process eventually decides, given strong completeness,
eventual weak accuracy, and a strict majority of correct processes. -/
theorem termination (F : Fair e)
    (hComp : h.StrongCompleteness)
    (hAcc : h.EventualWeakAccuracy)
    (hMaj : CorrectMajority h) :
    ∀ p, h.Correct p → ∃ v t, e.decided p v t := by
  obtain ⟨p0, hp0, v0, t0, hdec0⟩ := e.some_correct_decides F hComp hAcc hMaj
  obtain ⟨_, _, t_del0, _, hdel0⟩ := e.decided_spec hdec0
  intro p hp
  obtain ⟨t_del, hdel⟩ := F.rb_agreement hp0 hdel0 hp
  rcases F.fair_decide hp hdel with ⟨v', t', _, hdec⟩ | ⟨t', _, hdec⟩
  · exact ⟨v', t', hdec⟩
  · exact ⟨v0, t', hdec⟩

/-! ## Section 4: Bundled Consensus Correctness Theorems -/

/-- Safety package (independent of failure-detector accuracy, completeness, and correct
majority): uniform validity, uniform agreement, and one-shot integrity. -/
theorem consensus_safety :
    (∀ p v t, e.decided p v t → ∃ q : Fin n, v = input q) ∧
    (∀ p1 p2 v1 v2 t1 t2, e.decided p1 v1 t1 → e.decided p2 v2 t2 → v1 = v2) ∧
    (∀ p v1 v2 t1 t2, e.decided p v1 t1 → e.decided p v2 t2 → v1 = v2 ∧ t1 = t2) :=
  ⟨fun _ _ _ hdec => e.uniform_validity hdec,
   fun _ _ _ _ _ _ h1 h2 => e.uniform_agreement h1 h2,
   fun _ _ _ _ _ h1 h2 => e.one_shot_integrity h1 h2⟩

/-- Full Chandra–Toueg Theorem 3 / Lynch §21.4 correctness: uniform validity, uniform
agreement, one-shot integrity, and termination under ◇S (strong completeness + eventual
weak accuracy) and a strict majority of correct processes. -/
theorem consensus_correctness (F : Fair e)
    (hComp : h.StrongCompleteness)
    (hAcc : h.EventualWeakAccuracy)
    (hMaj : CorrectMajority h) :
    (∀ p v t, e.decided p v t → ∃ q : Fin n, v = input q) ∧
    (∀ p1 p2 v1 v2 t1 t2, e.decided p1 v1 t1 → e.decided p2 v2 t2 → v1 = v2) ∧
    (∀ p v1 v2 t1 t2, e.decided p v1 t1 → e.decided p v2 t2 → v1 = v2 ∧ t1 = t2) ∧
    (∀ p, h.Correct p → ∃ v t, e.decided p v t) :=
  ⟨fun _ _ _ hdec => e.uniform_validity hdec,
   fun _ _ _ _ _ _ h1 h2 => e.uniform_agreement h1 h2,
   fun _ _ _ _ _ h1 h2 => e.one_shot_integrity h1 h2,
   e.termination F hComp hAcc hMaj⟩

end Execution

end DistributedAlgorithms.IOA.AsyncFailureDetectorConsensus

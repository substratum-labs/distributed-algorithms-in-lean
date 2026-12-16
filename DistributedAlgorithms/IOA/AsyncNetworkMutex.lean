import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Chapter 20 — §20.1 Asynchronous Network Mutual Exclusion

This module formalizes two foundational asynchronous network mutual exclusion
algorithms from Lynch (1996) Chapter 20 (§20.1):

1. **Le Lann (1977) Ring-Token Mutual Exclusion (§20.1.3)**:
   - Over an `n`-node directed ring (`Fin n`, `[NeZero n]`) with a single circulating
     token and asynchronous FIFO ring channels `wire : Fin n → Nat` (counting tokens
     in transit on edge `i → (i + 1) % n`).
   - `ring_token_conservation`: `(∑ i, if holdsToken i then 1 else 0) + (∑ i, wire i) = 1`.
   - `ring_mutex_safety`: at most one process is in `.crit` at any time.
   - `ring_mutex_liveness`: under weak fairness of token delivery, token forwarding,
     and critical-section exit, every trying process eventually enters `.crit`.

2. **Ricart–Agrawala (1981) `2(n − 1)` Distributed Mutual Exclusion (§20.1.5)**:
   - Over a complete asynchronous FIFO network of `n` nodes (`Fin n`, `[NeZero n]`)
     using Lamport scalar timestamps `(reqTS, id)` and deferred replies (omitting
     Lamport's `RELEASE` messages).
   - `ra_mutex_safety`: mutual exclusion (`status i = .crit ∧ status j = .crit → i = j`).
   - `ra_message_complexity`: exact `reqSends = (n - 1) * numTries`, `replySends ≤ reqSends`,
     and `reqSends + replySends ≤ 2 * (n - 1) * numTries`.
   - `ra_mutex_liveness`: under weak fairness of request/reply delivery, critical-section
     entry, and critical-section exit, every trying process eventually enters `.crit`.
-/

namespace DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex

open scoped BigOperators

/-- Local mutual-exclusion lifecycle region of a process. -/
inductive MutexStatus where
  | rem
  | trying
  | crit
  deriving DecidableEq

/-! ## §1. Le Lann (1977) Ring-Token Mutual Exclusion -/

section RingToken

/-- Clockwise successor on an `n`-node ring (`(i + 1) % n`). -/
def ringNext {n : Nat} [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Clockwise distance from `src` to `dst` along the `n`-node ring (`0 ≤ dist < n`). -/
def ringDist {n : Nat} [NeZero n] (src dst : Fin n) : Nat :=
  (dst.1 + n - src.1) % n

private lemma ringDist_self {n : Nat} [NeZero n] (i : Fin n) : ringDist i i = 0 := by
  unfold ringDist
  have : i.1 + n - i.1 = n := by omega
  rw [this, Nat.mod_self]

private lemma ringDist_next {n : Nat} [NeZero n] {src dst : Fin n} (hne : src ≠ dst) :
    ringDist (ringNext src) dst + 1 = ringDist src dst := by
  unfold ringDist ringNext
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hneV : src.1 ≠ dst.1 := fun h => hne (Fin.ext h)
  by_cases hWrap : src.1 + 1 < n
  · dsimp only
    rw [Nat.mod_eq_of_lt hWrap]
    by_cases hLt : src.1 < dst.1
    · have h1 : (dst.1 + n - (src.1 + 1)) % n = dst.1 - src.1 - 1 := by
        have hEq : dst.1 + n - (src.1 + 1) = n + (dst.1 - src.1 - 1) := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (dst.1 + n - src.1) % n = dst.1 - src.1 := by
        have hEq : dst.1 + n - src.1 = n + (dst.1 - src.1) := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hGt : dst.1 < src.1 := by omega
      have h1 : (dst.1 + n - (src.1 + 1)) % n = dst.1 + n - (src.1 + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (dst.1 + n - src.1) % n = dst.1 + n - src.1 :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · dsimp only
    have hLast : src.1 + 1 = n := by omega
    rw [hLast, Nat.mod_self]
    have h1 : (dst.1 + n - 0) % n = dst.1 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt dst.2]
    have h2 : (dst.1 + n - src.1) % n = dst.1 + 1 := by
      have hEq : dst.1 + n - src.1 = dst.1 + 1 := by omega
      rw [hEq, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Global configuration of the Le Lann (1977) ring-token mutual exclusion algorithm. -/
structure RingConfig (n : Nat) where
  status : Fin n → MutexStatus
  holdsToken : Fin n → Bool
  wire : Fin n → Nat

/-- Initial configuration: all processes in `.rem`, node `0` holds the unique token,
    all ring channels are empty. -/
def ringInit (n : Nat) [NeZero n] : RingConfig n where
  status _ := .rem
  holdsToken i := decide (i.1 = 0)
  wire _ := 0

/-- Actions of the ring-token mutual exclusion protocol. -/
inductive RingAction (n : Nat) where
  | enterTry (i : Fin n)
  | enterCrit (i : Fin n)
  | exitCrit (i : Fin n)
  | passToken (i : Fin n)
  | recvToken (i : Fin n)

/-- Single-step transition relation of the ring-token protocol. -/
inductive RingStep (n : Nat) [NeZero n] :
    RingConfig n → RingAction n → RingConfig n → Prop where
  | enterTry (s : RingConfig n) (i : Fin n) (hRem : s.status i = .rem) :
      RingStep n s (.enterTry i) { s with status := Function.update s.status i .trying }
  | enterCrit (s : RingConfig n) (i : Fin n)
      (hTry : s.status i = .trying) (hTok : s.holdsToken i = true) :
      RingStep n s (.enterCrit i) { s with status := Function.update s.status i .crit }
  | exitCrit (s : RingConfig n) (i : Fin n) (hCrit : s.status i = .crit) :
      RingStep n s (.exitCrit i)
        { s with
          status := Function.update s.status i .rem
          holdsToken := Function.update s.holdsToken i false
          wire := Function.update s.wire i (s.wire i + 1) }
  | passToken (s : RingConfig n) (i : Fin n)
      (hRem : s.status i = .rem) (hTok : s.holdsToken i = true) :
      RingStep n s (.passToken i)
        { s with
          holdsToken := Function.update s.holdsToken i false
          wire := Function.update s.wire i (s.wire i + 1) }
  | recvToken (s : RingConfig n) (i : Fin n) (hWire : s.wire i > 0) :
      RingStep n s (.recvToken i)
        { s with
          holdsToken := Function.update s.holdsToken (ringNext i) true
          wire := Function.update s.wire i (s.wire i - 1) }

/-- Reachability from `ringInit n`. -/
def RingReach (n : Nat) [NeZero n] (s : RingConfig n) : Prop :=
  Relation.ReflTransGen (fun s1 s2 => ∃ a, RingStep n s1 a s2) (ringInit n) s

/-- Inductive invariant of the ring-token algorithm:
    1. Exactly one token exists across all nodes and ring channels.
    2. Every process in `.crit` holds the token. -/
structure RingInv {n : Nat} (s : RingConfig n) : Prop where
  token_sum : (∑ i : Fin n, if s.holdsToken i then 1 else 0) + (∑ i : Fin n, s.wire i) = 1
  crit_holds : ∀ i : Fin n, s.status i = .crit → s.holdsToken i = true

private lemma ringInv_init (n : Nat) [NeZero n] : RingInv (ringInit n) where
  token_sum := by
    let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have h1 : (∑ i : Fin n, if (ringInit n).holdsToken i then (1 : Nat) else 0) = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hRest : ∑ x ∈ Finset.univ.erase z0, (if (ringInit n).holdsToken x then (1 : Nat) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hne : x ≠ z0 := (Finset.mem_erase.mp hx).1
        have hne0 : x.1 ≠ 0 := fun h => hne (Fin.ext h)
        show (if decide (x.1 = 0) then (1 : Nat) else 0) = 0
        simp [hne0]
      rw [hRest]; simp [ringInit, z0]
    have h2 : ∑ i : Fin n, (ringInit n).wire i = 0 := by simp [ringInit]
    omega
  crit_holds _ h := by simp [ringInit] at h

private lemma ring_bool_sum_false {n : Nat} (f : Fin n → Bool) (i : Fin n) (hT : f i = true) :
    (∑ j : Fin n, if Function.update f i false j then (1 : Nat) else 0) + 1 =
      ∑ j : Fin n, if f j then (1 : Nat) else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : ∑ x ∈ Finset.univ.erase i, (if Function.update f i false x then (1 : Nat) else 0) =
      ∑ x ∈ Finset.univ.erase i, (if f x then (1 : Nat) else 0) := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [hRest, Function.update_self, hT]; simp; omega

private lemma ring_bool_sum_true {n : Nat} (f : Fin n → Bool) (i : Fin n) (hF : f i = false) :
    (∑ j : Fin n, if Function.update f i true j then (1 : Nat) else 0) =
      (∑ j : Fin n, if f j then (1 : Nat) else 0) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : ∑ x ∈ Finset.univ.erase i, (if Function.update f i true x then (1 : Nat) else 0) =
      ∑ x ∈ Finset.univ.erase i, (if f x then (1 : Nat) else 0) := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [hRest, Function.update_self, hF]; simp; omega

private lemma ring_nat_sum_inc {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    ∑ j : Fin n, Function.update f i (f i + 1) j = (∑ j : Fin n, f j) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : ∑ x ∈ Finset.univ.erase i, Function.update f i (f i + 1) x =
      ∑ x ∈ Finset.univ.erase i, f x := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [hRest, Function.update_self]; omega

private lemma ring_nat_sum_dec {n : Nat} (f : Fin n → Nat) (i : Fin n) (hPos : f i > 0) :
    (∑ j : Fin n, Function.update f i (f i - 1) j) + 1 = ∑ j : Fin n, f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : ∑ x ∈ Finset.univ.erase i, Function.update f i (f i - 1) x =
      ∑ x ∈ Finset.univ.erase i, f x := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [hRest, Function.update_self]; omega

private lemma ringInv_step {n : Nat} [NeZero n] {s s' : RingConfig n} {a : RingAction n}
    (hInv : RingInv s) (hStep : RingStep n s a s') : RingInv s' := by
  cases hStep with
  | enterTry i _ =>
    refine ⟨hInv.token_sum, fun j hj => ?_⟩
    dsimp only at hj
    by_cases hji : j = i
    · subst hji; simp [Function.update] at hj
    · rw [Function.update_of_ne hji] at hj; exact hInv.crit_holds j hj
  | enterCrit i _ hTok =>
    refine ⟨hInv.token_sum, fun j hj => ?_⟩
    dsimp only at hj
    by_cases hji : j = i
    · subst hji; exact hTok
    · rw [Function.update_of_ne hji] at hj; exact hInv.crit_holds j hj
  | exitCrit i hCrit =>
    have hTok := hInv.crit_holds i hCrit
    have h1 := ring_bool_sum_false s.holdsToken i hTok
    have h2 := ring_nat_sum_inc s.wire i
    refine ⟨by dsimp only; have := hInv.token_sum; omega, fun j hj => ?_⟩
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; simp [Function.update] at hj
    · rw [Function.update_of_ne hji] at hj ⊢; exact hInv.crit_holds j hj
  | passToken i hRem hTok =>
    have h1 := ring_bool_sum_false s.holdsToken i hTok
    have h2 := ring_nat_sum_inc s.wire i
    refine ⟨by dsimp only; have := hInv.token_sum; omega, fun j hj => ?_⟩
    dsimp only at hj ⊢
    by_cases hji : j = i
    · subst hji; rw [hRem] at hj; cases hj
    · rw [Function.update_of_ne hji]; exact hInv.crit_holds j hj
  | recvToken i hWire =>
    have hNoneHolds : ∀ u : Fin n, s.holdsToken u = false := by
      intro u
      cases hU : s.holdsToken u with
      | false => rfl
      | true =>
        have hGe1 : (1 : Nat) ≤ ∑ j : Fin n, if s.holdsToken j then 1 else 0 := by
          have hS := Finset.single_le_sum (f := fun j : Fin n => if s.holdsToken j then (1 : Nat) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          simpa [hU] using hS
        have hGeW : (1 : Nat) ≤ ∑ j : Fin n, s.wire j := by
          have hS := Finset.single_le_sum (f := s.wire) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have := hInv.token_sum; omega
    have h1 := ring_bool_sum_true s.holdsToken (ringNext i) (hNoneHolds (ringNext i))
    have h2 := ring_nat_sum_dec s.wire i hWire
    refine ⟨by dsimp only; have := hInv.token_sum; omega, fun j hj => ?_⟩
    have hContra := hInv.crit_holds j hj
    rw [hNoneHolds j] at hContra; cases hContra

private lemma ringInv_reach {n : Nat} [NeZero n] {s : RingConfig n}
    (hReach : RingReach n s) : RingInv s := by
  induction hReach with
  | refl => exact ringInv_init n
  | tail _ hStep ih => obtain ⟨_, hS⟩ := hStep; exact ringInv_step ih hS

/-- **Ring-Token Conservation**:
    In every reachable configuration, the total number of tokens held by nodes
    plus tokens in transit on ring channels equals `1`. -/
theorem ring_token_conservation {n : Nat} [NeZero n] {s : RingConfig n}
    (hReach : RingReach n s) :
    (∑ i : Fin n, if s.holdsToken i then 1 else 0) + (∑ i : Fin n, s.wire i) = 1 :=
  (ringInv_reach hReach).token_sum

/-- **Le Lann (1977) Ring-Token Mutual Exclusion Safety (Lynch §20.1.3)**:
    In every reachable configuration, at most one process is in `.crit`. -/
theorem ring_mutex_safety {n : Nat} [NeZero n] {s : RingConfig n}
    (hReach : RingReach n s) {i j : Fin n}
    (hi : s.status i = .crit) (hj : s.status j = .crit) : i = j := by
  have hInv := ringInv_reach hReach
  have hTi := hInv.crit_holds i hi
  have hTj := hInv.crit_holds j hj
  by_contra hne
  have hSub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hLe := Finset.sum_le_sum_of_subset (f := fun u : Fin n => if s.holdsToken u then (1 : Nat) else 0) hSub
  rw [Finset.sum_pair hne, hTi, hTj] at hLe
  simp only [ite_true] at hLe
  have := hInv.token_sum
  omega

/-- Infinite weakly fair execution of the ring-token mutual exclusion protocol. -/
structure RingFairRun (n : Nat) [NeZero n] where
  state : Nat → RingConfig n
  act : Nat → RingAction n
  init : state 0 = ringInit n
  step : ∀ k, RingStep n (state k) (act k) (state (k + 1))
  fair_enterCrit : ∀ (i : Fin n) (k : Nat),
    (∀ j ≥ k, (state j).status i = .trying ∧ (state j).holdsToken i = true) →
    ∃ j ≥ k, act j = .enterCrit i
  fair_exitCrit : ∀ (i : Fin n) (k : Nat),
    (∀ j ≥ k, (state j).status i = .crit) → ∃ j ≥ k, act j = .exitCrit i
  fair_passToken : ∀ (i : Fin n) (k : Nat),
    (∀ j ≥ k, (state j).status i = .rem ∧ (state j).holdsToken i = true) →
    ∃ j ≥ k, act j = .passToken i
  fair_recvToken : ∀ (i : Fin n) (k : Nat),
    (∀ j ≥ k, (state j).wire i > 0) → ∃ j ≥ k, act j = .recvToken i

private lemma ringFairRun_reach {n : Nat} [NeZero n] (r : RingFairRun n) (k : Nat) :
    RingReach n (r.state k) := by
  induction k with
  | zero => rw [r.init]; exact Relation.ReflTransGen.refl
  | succ m ih => exact Relation.ReflTransGen.tail ih ⟨r.act m, r.step m⟩

/-- **Le Lann (1977) Ring-Token Mutual Exclusion Liveness (Lynch §20.1.3)**:
    In any weakly fair run `r`, every process `i0` in `.trying` at step `k0`
    eventually enters `.crit` (lockout-freedom). -/
theorem ring_mutex_liveness {n : Nat} [NeZero n] (r : RingFairRun n)
    (i0 : Fin n) (k0 : Nat) (hTry0 : (r.state k0).status i0 = .trying) :
    ∃ K ≥ k0, (r.state K).status i0 = .crit := by
  classical
  by_contra hNever
  push Not at hNever
  -- `i0` stays in `.trying` forever after `k0`!
  have hTryAll : ∀ k ≥ k0, (r.state k).status i0 = .trying := by
    intro k hk
    induction k with
    | zero => have : k0 = 0 := Nat.le_zero.mp hk; subst this; exact hTry0
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hk with rfl | hLt
      · exact hTry0
      · have hPm := ih (Nat.lt_succ_iff.mp hLt)
        have hSm := r.step m
        generalize hActM : r.act m = aM at hSm
        generalize hS1 : r.state (m + 1) = s1 at hSm
        cases hSm with
        | enterTry i hRem =>
          by_cases hi : i0 = i
          · subst hi; rw [hPm] at hRem; cases hRem
          · dsimp only; rw [Function.update_of_ne hi]; exact hPm
        | enterCrit i _ _ =>
          by_cases hi : i0 = i
          · subst hi
            have hC : (r.state (m + 1)).status i0 = .crit := by rw [hS1]; simp [Function.update]
            exact absurd hC (hNever (m + 1) (by omega))
          · dsimp only; rw [Function.update_of_ne hi]; exact hPm
        | exitCrit i hCrit =>
          by_cases hi : i0 = i
          · subst hi; rw [hPm] at hCrit; cases hCrit
          · dsimp only; rw [Function.update_of_ne hi]; exact hPm
        | passToken _ _ _ => exact hPm
        | recvToken _ _ => exact hPm
  -- Helper: from any step `k ≥ k0`, if node `u` holds the token, then `i0` eventually enters `.crit`
  -- (by induction on `d = ringDist u i0`)!
  have hHoldContra : ∀ d : Nat, ∀ k ≥ k0, ∀ u : Fin n,
      (r.state k).holdsToken u = true → ringDist u i0 = d → False := by
    intro d
    induction d with
    | zero =>
      intro k hk u hTok hDist0
      have huEq : u = i0 := by
        by_contra hne
        have := ringDist_next (n := n) hne
        omega
      rw [huEq] at hTok
      -- `i0` holds the token AND is in `.trying` forever, so `enterCrit i0` stays enabled forever!
      have hStayTok : ∀ j ≥ k, (r.state j).status i0 = .trying ∧ (r.state j).holdsToken i0 = true := by
        intro j hj
        refine ⟨hTryAll j (le_trans hk hj), ?_⟩
        induction j with
        | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact hTok
        | succ m ihm =>
          rcases Nat.eq_or_lt_of_le hj with rfl | hLt
          · exact hTok
          · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
            have hTryM := hTryAll m (le_trans hk (Nat.lt_succ_iff.mp hLt))
            have hSm := r.step m
            generalize hActM : r.act m = aM at hSm
            generalize hS1 : r.state (m + 1) = s1 at hSm
            cases hSm with
            | enterTry _ _ => exact hTm
            | enterCrit _ _ _ => exact hTm
            | exitCrit i hCrit =>
              by_cases hi : i0 = i
              · subst hi; rw [hTryM] at hCrit; cases hCrit
              · dsimp only; rw [Function.update_of_ne hi]; exact hTm
            | passToken i hRem _ =>
              by_cases hi : i0 = i
              · subst hi; rw [hTryM] at hRem; cases hRem
              · dsimp only; rw [Function.update_of_ne hi]; exact hTm
            | recvToken i _ =>
              dsimp only
              by_cases hi : i0 = ringNext i
              · subst hi; simp [Function.update]
              · rw [Function.update_of_ne hi]; exact hTm
      obtain ⟨j, hjGe, hActJ⟩ := r.fair_enterCrit i0 k hStayTok
      have hSj := r.step j
      generalize hS1 : r.state (j + 1) = s1 at hSj
      rw [hActJ] at hSj
      cases hSj with
      | enterCrit _ _ =>
        have hC : (r.state (j + 1)).status i0 = .crit := by rw [hS1]; simp [Function.update]
        exact hNever (j + 1) (by omega) hC
    | succ d' ih =>
      intro k hk u hTok hDistS
      have huNe : u ≠ i0 := by
        intro hEq; subst hEq; rw [ringDist_self] at hDistS; omega
      -- First, node `u` eventually puts the token on `wire u` (via `passToken u` or `exitCrit u`)!
      have hExWire : ∃ k1 ≥ k, (r.state k1).wire u > 0 := by
        by_contra hNoW
        push Not at hNoW
        -- So `u` holds the token forever from `k` onwards!
        have hHoldAll : ∀ j ≥ k, (r.state j).holdsToken u = true := by
          intro j hj
          induction j with
          | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact hTok
          | succ m ihm =>
            rcases Nat.eq_or_lt_of_le hj with rfl | hLt
            · exact hTok
            · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m
              generalize hActM : r.act m = aM at hSm
              generalize hS1 : r.state (m + 1) = s1 at hSm
              cases hSm with
              | enterTry _ _ => exact hTm
              | enterCrit _ _ _ => exact hTm
              | exitCrit i _ =>
                by_cases hi : u = i
                · subst hi
                  have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
                  have := hNoW (m + 1) (by omega); omega
                · dsimp only; rw [Function.update_of_ne hi]; exact hTm
              | passToken i _ _ =>
                by_cases hi : u = i
                · subst hi
                  have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
                  have := hNoW (m + 1) (by omega); omega
                · dsimp only; rw [Function.update_of_ne hi]; exact hTm
              | recvToken i _ =>
                dsimp only
                by_cases hi : u = ringNext i
                · subst hi; simp [Function.update]
                · rw [Function.update_of_ne hi]; exact hTm
        -- Once `u` enters `.crit`, `fair_exitCrit` fires `exitCrit u` putting token on `wire u`!
        have hNoCrit : ∀ j ≥ k, (r.state j).status u ≠ .crit := by
          intro j hj hCritJ
          have hCritAll : ∀ m ≥ j, (r.state m).status u = .crit := by
            intro m hm
            induction m with
            | zero => have : j = 0 := Nat.le_zero.mp hm; subst this; exact hCritJ
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hCritJ
              · have hCm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i hRem =>
                  by_cases hi : u = i
                  · subst hi; rw [hCm] at hRem; cases hRem
                  · dsimp only; rw [Function.update_of_ne hi]; exact hCm
                | enterCrit i _ _ =>
                  by_cases hi : u = i
                  · subst hi; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hi]; exact hCm
                | exitCrit i _ =>
                  by_cases hi : u = i
                  · subst hi
                    have hWPos : (r.state (m' + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
                    have := hNoW (m' + 1) (by omega); omega
                  · dsimp only; rw [Function.update_of_ne hi]; exact hCm
                | passToken _ _ _ => exact hCm
                | recvToken _ _ => exact hCm
          obtain ⟨m, hmGe, hActM⟩ := r.fair_exitCrit u j hCritAll
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | exitCrit _ =>
            have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
            have := hNoW (m + 1) (by omega); omega
        -- Once `u` is in `.trying`, `fair_enterCrit` fires `enterCrit u`, contradicting `hNoCrit`!
        have hNoTry : ∀ j ≥ k, (r.state j).status u ≠ .trying := by
          intro j hj hTryJ
          have hTryAllU : ∀ m ≥ j, (r.state m).status u = .trying ∧ (r.state m).holdsToken u = true := by
            intro m hm
            refine ⟨?_, hHoldAll m (le_trans hj hm)⟩
            induction m with
            | zero => have : j = 0 := Nat.le_zero.mp hm; subst this; exact hTryJ
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hTryJ
              · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i hRem =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hRem; cases hRem
                  · dsimp only; rw [Function.update_of_ne hi]; exact hTm
                | enterCrit i _ _ =>
                  by_cases hi : u = i
                  · subst hi
                    have hC : (r.state (m' + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
                    exact absurd hC (hNoCrit (m' + 1) (by omega))
                  · dsimp only; rw [Function.update_of_ne hi]; exact hTm
                | exitCrit i hCrit =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hCrit; cases hCrit
                  · dsimp only; rw [Function.update_of_ne hi]; exact hTm
                | passToken _ _ _ => exact hTm
                | recvToken _ _ => exact hTm
          obtain ⟨m, hmGe, hActM⟩ := r.fair_enterCrit u j hTryAllU
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | enterCrit _ _ =>
            have hC : (r.state (m + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
            exact hNoCrit (m + 1) (by omega) hC
        -- Therefore `u` stays in `.rem` with `holdsToken u = true` forever!
        have hRemAllU : ∀ j ≥ k, (r.state j).status u = .rem ∧ (r.state j).holdsToken u = true := by
          intro j hj
          refine ⟨?_, hHoldAll j hj⟩
          cases hSt : (r.state j).status u with
          | rem => rfl
          | trying => exact absurd hSt (hNoTry j hj)
          | crit => exact absurd hSt (hNoCrit j hj)
        obtain ⟨m, hmGe, hActM⟩ := r.fair_passToken u k hRemAllU
        have hSm := r.step m
        generalize hS1 : r.state (m + 1) = s1 at hSm
        rw [hActM] at hSm
        cases hSm with
        | passToken _ _ =>
          have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
          have := hNoW (m + 1) (by omega); omega
      -- Now from `k1` where `wire u > 0`, `fair_recvToken u` delivers the token to `ringNext u`!
      obtain ⟨k1, hk1Ge, hW1⟩ := hExWire
      have hExRecv : ∃ j ≥ k1, r.act j = .recvToken u := by
        by_contra hNoR
        have hStayW : ∀ j ≥ k1, (r.state j).wire u > 0 := by
          intro j hj
          induction j with
          | zero => have : k1 = 0 := Nat.le_zero.mp hj; subst this; exact hW1
          | succ m ihm =>
            rcases Nat.eq_or_lt_of_le hj with rfl | hLt
            · exact hW1
            · have hWm := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m
              generalize hActM : r.act m = aM at hSm
              generalize hS1 : r.state (m + 1) = s1 at hSm
              cases hSm with
              | enterTry _ _ => exact hWm
              | enterCrit _ _ _ => exact hWm
              | exitCrit i _ =>
                dsimp only
                by_cases hi : u = i
                · subst hi; simp [Function.update]
                · rw [Function.update_of_ne hi]; exact hWm
              | passToken i _ _ =>
                dsimp only
                by_cases hi : u = i
                · subst hi; simp [Function.update]
                · rw [Function.update_of_ne hi]; exact hWm
              | recvToken i _ =>
                by_cases hi : u = i
                · subst hi; exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, hActM⟩ hNoR
                · dsimp only; rw [Function.update_of_ne hi]; exact hWm
        exact hNoR (r.fair_recvToken u k1 hStayW)
      obtain ⟨j, hjGe, hActJ⟩ := hExRecv
      have hSj := r.step j
      generalize hS1 : r.state (j + 1) = s1 at hSj
      rw [hActJ] at hSj
      cases hSj with
      | recvToken _ =>
        have hTokNext : (r.state (j + 1)).holdsToken (ringNext u) = true := by
          rw [hS1]; simp [Function.update]
        have hDistNext : ringDist (ringNext u) i0 = d' := by
          have := ringDist_next (n := n) huNe; omega
        exact ih (j + 1) (by omega) (ringNext u) hTokNext hDistNext
  -- Finally, at `k0`, by token conservation, either some `u` holds the token OR some `wire u > 0`!
  have hInv0 := ringInv_reach (ringFairRun_reach r k0)
  by_cases hExHold : ∃ u : Fin n, (r.state k0).holdsToken u = true
  · obtain ⟨u, hu⟩ := hExHold
    exact hHoldContra (ringDist u i0) k0 le_rfl u hu rfl
  · push Not at hExHold
    have hHoldSum0 : ∑ u : Fin n, (if (r.state k0).holdsToken u then (1 : Nat) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      have hF : (r.state k0).holdsToken u = false := Bool.eq_false_iff.mpr (hExHold u)
      simp [hF]
    have hExW : ∃ u : Fin n, (r.state k0).wire u > 0 := by
      by_contra hAll0
      push Not at hAll0
      have hWSum0 : ∑ u : Fin n, (r.state k0).wire u = 0 := by
        apply Finset.sum_eq_zero; intro u _; exact Nat.le_zero.mp (hAll0 u)
      have := hInv0.token_sum; omega
    obtain ⟨u, hWu⟩ := hExW
    have hExRecv : ∃ j ≥ k0, r.act j = .recvToken u := by
      by_contra hNoR
      have hStayW : ∀ j ≥ k0, (r.state j).wire u > 0 := by
        intro j hj
        induction j with
        | zero => have : k0 = 0 := Nat.le_zero.mp hj; subst this; exact hWu
        | succ m ihm =>
          rcases Nat.eq_or_lt_of_le hj with rfl | hLt
          · exact hWu
          · have hWm := ihm (Nat.lt_succ_iff.mp hLt)
            have hSm := r.step m
            generalize hActM : r.act m = aM at hSm
            generalize hS1 : r.state (m + 1) = s1 at hSm
            cases hSm with
            | enterTry _ _ => exact hWm
            | enterCrit _ _ _ => exact hWm
            | exitCrit i _ =>
              dsimp only
              by_cases hi : u = i
              · subst hi; simp [Function.update]
              · rw [Function.update_of_ne hi]; exact hWm
            | passToken i _ _ =>
              dsimp only
              by_cases hi : u = i
              · subst hi; simp [Function.update]
              · rw [Function.update_of_ne hi]; exact hWm
            | recvToken i _ =>
              by_cases hi : u = i
              · subst hi; exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, hActM⟩ hNoR
              · dsimp only; rw [Function.update_of_ne hi]; exact hWm
      exact hNoR (r.fair_recvToken u k0 hStayW)
    obtain ⟨j, hjGe, hActJ⟩ := hExRecv
    have hSj := r.step j
    generalize hS1 : r.state (j + 1) = s1 at hSj
    rw [hActJ] at hSj
    cases hSj with
    | recvToken _ =>
      have hTokNext : (r.state (j + 1)).holdsToken (ringNext u) = true := by
        rw [hS1]; simp [Function.update]
      exact hHoldContra (ringDist (ringNext u) i0) (j + 1) (by omega) (ringNext u) hTokNext rfl

end RingToken

/-! ## §2. Ricart–Agrawala (1981) `2(n − 1)` Distributed Mutual Exclusion -/

section RicartAgrawala

/-- Strict total order on Ricart–Agrawala timestamp pairs `(ts, id)`. -/
def raLt {n : Nat} (t1 : Nat) (i1 : Fin n) (t2 : Nat) (i2 : Fin n) : Prop :=
  t1 < t2 ∨ (t1 = t2 ∧ i1.1 < i2.1)

instance {n : Nat} (t1 : Nat) (i1 : Fin n) (t2 : Nat) (i2 : Fin n) :
    Decidable (raLt t1 i1 t2 i2) :=
  inferInstanceAs (Decidable (t1 < t2 ∨ (t1 = t2 ∧ i1.1 < i2.1)))

private lemma raLt_irrefl {n : Nat} (t : Nat) (i : Fin n) : ¬ raLt t i t i := by
  unfold raLt; omega

private lemma raLt_asymm {n : Nat} {t1 t2 : Nat} {i1 i2 : Fin n}
    (h1 : raLt t1 i1 t2 i2) (h2 : raLt t2 i2 t1 i1) : False := by
  unfold raLt at h1 h2; omega

private lemma raLt_trans {n : Nat} {t1 t2 t3 : Nat} {i1 i2 i3 : Fin n}
    (h1 : raLt t1 i1 t2 i2) (h2 : raLt t2 i2 t3 i3) : raLt t1 i1 t3 i3 := by
  unfold raLt at h1 h2 ⊢; omega

private lemma raLt_trichotomy {n : Nat} (t1 : Nat) (i1 : Fin n) (t2 : Nat) (i2 : Fin n)
    (hne : i1 ≠ i2) : raLt t1 i1 t2 i2 ∨ raLt t2 i2 t1 i1 := by
  have hneV : i1.1 ≠ i2.1 := fun h => hne (Fin.ext h)
  unfold raLt; omega

/-- Global configuration of Ricart–Agrawala (1981) distributed mutual exclusion
    over a complete `n`-node asynchronous FIFO network. -/
structure RAConfig (n : Nat) where
  status : Fin n → MutexStatus
  clock : Fin n → Nat
  reqTS : Fin n → Nat
  repliesRecvd : Fin n → Fin n → Bool
  deferred : Fin n → Fin n → Bool
  reqWire : Fin n → Fin n → List Nat
  replyWire : Fin n → Fin n → Nat
  numTries : Nat
  reqSends : Nat
  replySends : Nat

/-- Initial configuration: all processes in `.rem`, clocks and counters at `0`,
    all channels and deferred sets empty. -/
def raInit (n : Nat) : RAConfig n where
  status _ := .rem
  clock _ := 0
  reqTS _ := 0
  repliesRecvd _ _ := false
  deferred _ _ := false
  reqWire _ _ := []
  replyWire _ _ := 0
  numTries := 0
  reqSends := 0
  replySends := 0

/-- Actions of the Ricart–Agrawala protocol. -/
inductive RAAction (n : Nat) where
  | enterTry (i : Fin n)
  | recvReq (i j : Fin n) (ts : Nat)
  | recvReply (j i : Fin n)
  | enterCrit (i : Fin n)
  | exitCrit (i : Fin n)

/-- Single-step transition relation of Ricart–Agrawala (1981). -/
inductive RAStep (n : Nat) : RAConfig n → RAAction n → RAConfig n → Prop where
  | enterTry (s : RAConfig n) (i : Fin n) (hRem : s.status i = .rem) :
      RAStep n s (.enterTry i)
        { s with
          status := Function.update s.status i .trying
          clock := Function.update s.clock i (s.clock i + 1)
          reqTS := Function.update s.reqTS i (s.clock i + 1)
          repliesRecvd := fun u v => if u = i then false else s.repliesRecvd u v
          reqWire := fun u v => if u = i ∧ v ≠ i then s.reqWire u v ++ [s.clock i + 1] else s.reqWire u v
          numTries := s.numTries + 1
          reqSends := s.reqSends + (n - 1) }
  | recvReq (s : RAConfig n) (i j : Fin n) (ts : Nat) (rest : List Nat)
      (hne : i ≠ j) (hWire : s.reqWire i j = ts :: rest) :
      RAStep n s (.recvReq i j ts)
        { s with
          clock := Function.update s.clock j (max (s.clock j) ts + 1)
          reqWire := fun u v => if u = i ∧ v = j then rest else s.reqWire u v
          deferred := fun u v =>
            if u = j ∧ v = i then
              (if decide (s.status j = .crit ∨ (s.status j = .trying ∧ raLt (s.reqTS j) j ts i)) then true else s.deferred u v)
            else s.deferred u v
          replyWire := fun u v =>
            if u = j ∧ v = i then
              (if decide (s.status j = .crit ∨ (s.status j = .trying ∧ raLt (s.reqTS j) j ts i)) then s.replyWire u v else s.replyWire u v + 1)
            else s.replyWire u v
          replySends :=
            if decide (s.status j = .crit ∨ (s.status j = .trying ∧ raLt (s.reqTS j) j ts i)) then s.replySends else s.replySends + 1 }
  | recvReply (s : RAConfig n) (j i : Fin n)
      (hne : i ≠ j) (hWire : s.replyWire j i > 0) :
      RAStep n s (.recvReply j i)
        { s with
          replyWire := fun u v => if u = j ∧ v = i then s.replyWire u v - 1 else s.replyWire u v
          repliesRecvd := fun u v => if u = i ∧ v = j then true else s.repliesRecvd u v }
  | enterCrit (s : RAConfig n) (i : Fin n)
      (hTry : s.status i = .trying)
      (hAll : ∀ j : Fin n, j ≠ i → s.repliesRecvd i j = true) :
      RAStep n s (.enterCrit i)
        { s with status := Function.update s.status i .crit }
  | exitCrit (s : RAConfig n) (i : Fin n) (hCrit : s.status i = .crit) :
      RAStep n s (.exitCrit i)
        { s with
          status := Function.update s.status i .rem
          repliesRecvd := fun u v => if u = i then false else s.repliesRecvd u v
          deferred := fun u v => if u = i then false else s.deferred u v
          replyWire := fun u v => if u = i ∧ s.deferred i v = true then s.replyWire u v + 1 else s.replyWire u v
          replySends := s.replySends + (Finset.univ.filter (fun v : Fin n => s.deferred i v = true)).card }

/-- Reachability from `raInit n`. -/
def RAReach (n : Nat) (s : RAConfig n) : Prop :=
  Relation.ReflTransGen (fun s1 s2 => ∃ a, RAStep n s1 a s2) (raInit n) s

/-- Combined inductive invariant of Ricart–Agrawala (1981). -/
structure RAInv {n : Nat} (s : RAConfig n) : Prop where
  pair_balance : ∀ i j : Fin n, i ≠ j →
    (if s.status i = .rem then 0 else 1) =
      (s.reqWire i j).length + (if s.deferred j i then 1 else 0) + s.replyWire j i +
      (if s.repliesRecvd i j then 1 else 0)
  diag_zero : ∀ i : Fin n, s.reqWire i i = [] ∧ s.deferred i i = false ∧ s.replyWire i i = 0
  req_ts_eq : ∀ i j : Fin n, ∀ ts ∈ s.reqWire i j, ts = s.reqTS i
  crit_all_replies : ∀ i : Fin n, s.status i = .crit → ∀ j : Fin n, j ≠ i → s.repliesRecvd i j = true
  seen_clock_gt : ∀ i j : Fin n, i ≠ j →
    (s.deferred i j = true ∨ s.replyWire i j > 0 ∨ s.repliesRecvd j i = true) →
    s.reqTS j < s.clock i
  priority_excl : ∀ i j : Fin n, i ≠ j →
    s.status i ≠ .rem → s.status j ≠ .rem → raLt (s.reqTS i) i (s.reqTS j) j →
    s.replyWire i j = 0 ∧ s.repliesRecvd j i = false
  deferred_sound : ∀ j u : Fin n, j ≠ u → s.deferred j u = true →
    s.status j = .crit ∨ (s.status j = .trying ∧ raLt (s.reqTS j) j (s.reqTS u) u)
  req_count : s.reqSends = (n - 1) * s.numTries
  reply_balance :
    s.replySends + ∑ i : Fin n, ∑ j : Fin n, ((s.reqWire i j).length + (if s.deferred j i then 1 else 0)) =
      s.reqSends

private lemma raInv_init (n : Nat) : RAInv (raInit n) where
  pair_balance _ _ _ := by simp [raInit]
  diag_zero _ := by simp [raInit]
  req_ts_eq _ _ _ h := by simp [raInit] at h
  crit_all_replies _ h := by simp [raInit] at h
  seen_clock_gt _ _ _ h := by rcases h with h1 | h1 | h1 <;> simp [raInit] at h1
  priority_excl _ _ _ h := by simp [raInit] at h
  deferred_sound _ _ _ h := by simp [raInit] at h
  req_count := by simp [raInit]
  reply_balance := by simp [raInit]

private lemma sum_pair_update_single {n : Nat} (f : Fin n → Fin n → Nat) (a b : Fin n) (δ : Nat) :
    (∑ u : Fin n, ∑ v : Fin n, if u = a ∧ v = b then f u v + δ else f u v) =
      (∑ u : Fin n, ∑ v : Fin n, f u v) + δ := by
  have hOuter : ∑ u ∈ Finset.univ.erase a, ∑ v : Fin n, (if u = a ∧ v = b then f u v + δ else f u v) =
      ∑ u ∈ Finset.univ.erase a, ∑ v : Fin n, f u v := by
    apply Finset.sum_congr rfl; intro u hu
    have hne : u ≠ a := (Finset.mem_erase.mp hu).1
    apply Finset.sum_congr rfl; intro v _; simp [hne]
  have hInner : (∑ v : Fin n, if a = a ∧ v = b then f a v + δ else f a v) = (∑ v : Fin n, f a v) + δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    have hRest : ∑ v ∈ Finset.univ.erase b, (if a = a ∧ v = b then f a v + δ else f a v) =
        ∑ v ∈ Finset.univ.erase b, f a v := by
      apply Finset.sum_congr rfl; intro v hv
      have hne : v ≠ b := (Finset.mem_erase.mp hv).1
      simp [hne]
    rw [hRest]; simp; omega
  have hL : (∑ u : Fin n, ∑ v : Fin n, if u = a ∧ v = b then f u v + δ else f u v) =
      (∑ v : Fin n, if a = a ∧ v = b then f a v + δ else f a v) +
      ∑ u ∈ Finset.univ.erase a, ∑ v : Fin n, if u = a ∧ v = b then f u v + δ else f u v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  have hR : (∑ u : Fin n, ∑ v : Fin n, f u v) =
      (∑ v : Fin n, f a v) + ∑ u ∈ Finset.univ.erase a, ∑ v : Fin n, f u v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  omega

private lemma raInv_step {n : Nat} {s s' : RAConfig n} {a : RAAction n}
    (hInv : RAInv s) (hStep : RAStep n s a s') : RAInv s' := by
  cases hStep with
  | enterTry i hRem =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      dsimp only
      by_cases hui : u = i
      · subst hui
        have hB := hInv.pair_balance u v huv
        rw [hRem] at hB; simp at hB
        have hW0 : (s.reqWire u v).length = 0 := by omega
        have hD0 : s.deferred v u = false := by cases hd : s.deferred v u <;> simp [hd] at hB ⊢; omega
        have hR0 : s.replyWire v u = 0 := by omega
        simp [Function.update, huv.symm, hW0, hD0, hR0]
      · have hB := hInv.pair_balance u v huv
        have hNot : ¬ (u = i ∧ v ≠ i) := fun h => hui h.1
        simp [Function.update, hui, hB]
    · intro u; dsimp only
      obtain ⟨h1, h2, h3⟩ := hInv.diag_zero u
      exact ⟨by simp [h1], h2, h3⟩
    · intro u v ts hMem
      dsimp only at hMem ⊢
      by_cases h1 : u = i ∧ v ≠ i
      · rcases h1 with ⟨rfl, hv⟩
        simp only [hv, and_self, ne_eq, not_false_eq_true, ite_true, List.mem_append, List.mem_singleton] at hMem
        have hB := hInv.pair_balance u v hv.symm
        rw [hRem] at hB; simp at hB
        have hNil : s.reqWire u v = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hNil] at hMem; simp at hMem
        rw [Function.update_self]; exact hMem
      · simp only [h1, ite_false] at hMem
        have huNe : u ≠ i := by
          intro hEq; subst hEq
          have hvEq : v = u := by by_contra hne; exact h1 ⟨rfl, hne⟩
          rw [hvEq, (hInv.diag_zero u).1] at hMem; cases hMem
        rw [Function.update_of_ne huNe]
        exact hInv.req_ts_eq u v ts hMem
    · intro u hCrit v hvu
      dsimp only at hCrit ⊢
      by_cases hui : u = i
      · subst hui; simp [Function.update] at hCrit
      · rw [Function.update_of_ne hui] at hCrit
        simp [hui, hInv.crit_all_replies u hCrit v hvu]
    · intro u v huv hSeen
      dsimp only at hSeen ⊢
      -- Could `v = i`? No! Because `s.status i = .rem`, so `deferred u i = false`, `replyWire u i = 0`, `repliesRecvd i u = false`!
      by_cases hvi : v = i
      · subst hvi
        have hB := hInv.pair_balance v u huv.symm
        rw [hRem] at hB; simp at hB
        rcases hSeen with hD | hW | hR
        · simp [hD] at hB; omega
        · omega
        · simp at hR
      · have hOldSeen : s.deferred u v = true ∨ s.replyWire u v > 0 ∨ s.repliesRecvd v u = true := by
          rcases hSeen with hD | hW | hR
          · exact Or.inl hD
          · exact Or.inr (Or.inl hW)
          · simp [hvi] at hR; exact Or.inr (Or.inr hR)
        have hOld := hInv.seen_clock_gt u v huv hOldSeen
        rw [Function.update_of_ne hvi]
        by_cases hui : u = i
        · subst hui; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hui]; exact hOld
    · intro u v huv hSu hSv hLt
      dsimp only at hSu hSv hLt ⊢
      by_cases hvi : v = i
      · subst hvi
        have hB := hInv.pair_balance v u huv.symm
        rw [hRem] at hB; simp at hB
        exact ⟨by omega, by simp⟩
      · by_cases hui : u = i
        · subst hui
          -- `u = i` just entered `.trying` with `reqTS' i = s.clock i + 1`!
          -- Could `s.replyWire i v > 0 ∨ s.repliesRecvd v i = true`?
          -- If so, `hInv.seen_clock_gt i v huv` gives `s.reqTS v < s.clock i`, contradicting `raLt (s.clock i + 1) i (s.reqTS v) v`!
          rw [Function.update_self, Function.update_of_ne hvi] at hLt
          refine ⟨?_, ?_⟩
          · by_contra hPos
            have hGt := hInv.seen_clock_gt u v huv (Or.inr (Or.inl (Nat.pos_of_ne_zero hPos)))
            unfold raLt at hLt; omega
          · simp only [hvi, ite_false]
            cases hR : s.repliesRecvd v u with
            | false => rfl
            | true =>
              have hGt := hInv.seen_clock_gt u v huv (Or.inr (Or.inr hR))
              unfold raLt at hLt; omega
        · rw [Function.update_of_ne hui] at hSu hLt
          rw [Function.update_of_ne hvi] at hSv hLt
          obtain ⟨h1, h2⟩ := hInv.priority_excl u v huv hSu hSv hLt
          exact ⟨h1, by simp [hvi, h2]⟩
    · intro j u hju hDef
      dsimp only at hDef ⊢
      have huNe : u ≠ i := by
        intro hEq; subst hEq
        have hB := hInv.pair_balance u j hju.symm
        rw [hRem, hDef] at hB; simp at hB; omega
      have hjNe : j ≠ i := by
        intro hEq; subst hEq
        rcases hInv.deferred_sound j u hju hDef with hC | ⟨hT, _⟩
        · rw [hRem] at hC; cases hC
        · rw [hRem] at hT; cases hT
      rw [Function.update_of_ne hjNe, Function.update_of_ne hjNe, Function.update_of_ne huNe]
      exact hInv.deferred_sound j u hju hDef
    · dsimp only; rw [hInv.req_count]; ring
    · -- `reply_balance`: `reqWire i v` gains `+1` for all `v ≠ i` (total `n - 1`), and `reqSends` gains `n - 1`!
      dsimp only
      have hSum : (∑ u : Fin n, ∑ v : Fin n, ((if u = i ∧ v ≠ i then s.reqWire u v ++ [s.clock i + 1] else s.reqWire u v).length +
          (if s.deferred v u then 1 else 0))) =
          (∑ u : Fin n, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0))) + (n - 1) := by
        have hL : (∑ u : Fin n, ∑ v : Fin n, ((if u = i ∧ v ≠ i then s.reqWire u v ++ [s.clock i + 1] else s.reqWire u v).length +
            (if s.deferred v u then 1 else 0))) =
            (∑ v : Fin n, ((if i = i ∧ v ≠ i then s.reqWire i v ++ [s.clock i + 1] else s.reqWire i v).length +
              (if s.deferred v i then 1 else 0))) +
            ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n,
              ((if u = i ∧ v ≠ i then s.reqWire u v ++ [s.clock i + 1] else s.reqWire u v).length +
                (if s.deferred v u then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hR : (∑ u : Fin n, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0))) =
            (∑ v : Fin n, ((s.reqWire i v).length + (if s.deferred v i then 1 else 0))) +
            ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hOuter : ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n,
            ((if u = i ∧ v ≠ i then s.reqWire u v ++ [s.clock i + 1] else s.reqWire u v).length +
              (if s.deferred v u then 1 else 0)) =
            ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro u hu
          have hne : u ≠ i := (Finset.mem_erase.mp hu).1
          apply Finset.sum_congr rfl; intro v _; simp [hne]
        have hInner : (∑ v : Fin n, ((if i = i ∧ v ≠ i then s.reqWire i v ++ [s.clock i + 1] else s.reqWire i v).length +
            (if s.deferred v i then 1 else 0))) =
            (∑ v : Fin n, ((s.reqWire i v).length + (if s.deferred v i then 1 else 0))) + (n - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hRest : (∑ v ∈ Finset.univ.erase i, ((if i = i ∧ v ≠ i then s.reqWire i v ++ [s.clock i + 1] else s.reqWire i v).length +
              (if s.deferred v i then 1 else 0))) =
              (∑ v ∈ Finset.univ.erase i, ((s.reqWire i v).length + (if s.deferred v i then 1 else 0))) + (Finset.univ.erase i).card := by
            have hStep1 : ∑ v ∈ Finset.univ.erase i, ((if i = i ∧ v ≠ i then s.reqWire i v ++ [s.clock i + 1] else s.reqWire i v).length +
                (if s.deferred v i then 1 else 0)) =
                ∑ v ∈ Finset.univ.erase i, (((s.reqWire i v).length + (if s.deferred v i then 1 else 0)) + 1) := by
              apply Finset.sum_congr rfl; intro v hv
              have hne : v ≠ i := (Finset.mem_erase.mp hv).1
              simp [hne]; omega
            rw [hStep1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          have hCard : (Finset.univ.erase i).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
          rw [hRest, hCard]; simp; omega
        omega
      rw [hSum, ← hInv.reply_balance]; omega
  | recvReq i j ts rest hne hWire =>
    let defer := decide (s.status j = .crit ∨ (s.status j = .trying ∧ raLt (s.reqTS j) j ts i))
    have hBalIJ := hInv.pair_balance i j hne
    rw [hWire, List.length_cons] at hBalIJ
    have hDefF : s.deferred j i = false := by
      cases hd : s.deferred j i with
      | false => rfl
      | true => rw [hd] at hBalIJ; simp only [ite_true] at hBalIJ; split_ifs at hBalIJ <;> omega
    have hTsEq : ts = s.reqTS i := hInv.req_ts_eq i j ts (by rw [hWire]; simp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      dsimp only
      by_cases h1 : u = i ∧ v = j
      · rcases h1 with ⟨rfl, rfl⟩
        have hB := hInv.pair_balance u v huv
        rw [hWire, List.length_cons, hDefF] at hB
        simp only [and_self, ite_true]
        change (if s.status u = .rem then 0 else 1) =
          (rest.length + (if (if defer then true else s.deferred v u) then 1 else 0)) +
          (if defer then s.replyWire v u else s.replyWire v u + 1) +
          (if s.repliesRecvd u v then 1 else 0)
        cases hDef : defer <;> simp at hB ⊢ <;> omega
      · have h2 : ¬ (v = j ∧ u = i) := fun h => h1 ⟨h.2, h.1⟩
        have hB := hInv.pair_balance u v huv
        simp [h1, h2, hB]
    · intro u; dsimp only
      obtain ⟨h1, h2, h3⟩ := hInv.diag_zero u
      have hNot1 : ¬ (u = i ∧ u = j) := fun h => hne (h.1.symm.trans h.2)
      have hNot2 : ¬ (u = j ∧ u = i) := fun h => hne (h.2.symm.trans h.1)
      exact ⟨by simp [hNot1, h1], by simp [hNot2, h2], by simp [hNot2, h3]⟩
    · intro u v t hMem
      dsimp only at hMem ⊢
      by_cases h1 : u = i ∧ v = j
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true] at hMem
        exact hInv.req_ts_eq u v t (by rw [hWire]; exact List.mem_cons_of_mem _ hMem)
      · simp only [h1, ite_false] at hMem
        exact hInv.req_ts_eq u v t hMem
    · exact hInv.crit_all_replies
    · intro u v huv hSeen
      dsimp only at hSeen ⊢
      by_cases h1 : u = j ∧ v = i
      · rcases h1 with ⟨rfl, rfl⟩
        rw [Function.update_self, ← hTsEq]; omega
      · have hOldSeen : s.deferred u v = true ∨ s.replyWire u v > 0 ∨ s.repliesRecvd v u = true := by
          rcases hSeen with hD | hW | hR
          · simp [h1] at hD; exact Or.inl hD
          · simp [h1] at hW; exact Or.inr (Or.inl hW)
          · exact Or.inr (Or.inr hR)
        have hOld := hInv.seen_clock_gt u v huv hOldSeen
        by_cases huj : u = j
        · subst huj; rw [Function.update_self]; omega
        · rw [Function.update_of_ne huj]; exact hOld
    · intro u v huv hSu hSv hLt
      dsimp only
      obtain ⟨hW0, hR0⟩ := hInv.priority_excl u v huv hSu hSv hLt
      refine ⟨?_, hR0⟩
      by_cases h1 : u = j ∧ v = i
      · rcases h1 with ⟨rfl, rfl⟩
        have hDefTrue : defer = true := by
          dsimp only [defer]; rw [decide_eq_true_eq]
          cases hSt : s.status u with
          | rem => exact absurd hSt hSu
          | crit => exact Or.inl rfl
          | trying => exact Or.inr ⟨rfl, hTsEq ▸ hLt⟩
        simp only [and_self, ite_true]
        change (if defer then s.replyWire u v else s.replyWire u v + 1) = 0
        rw [hDefTrue]; simp [hW0]
      · simp [h1, hW0]
    · intro j' u' hju hDef
      dsimp only at hDef ⊢
      by_cases h1 : j' = j ∧ u' = i
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true] at hDef
        cases hD : defer with
        | true =>
          simp only [defer, decide_eq_true_eq] at hD
          rwa [hTsEq] at hD
        | false =>
          change (if defer then true else s.deferred j' u') = true at hDef
          rw [hD] at hDef; simp at hDef
          exact hInv.deferred_sound j' u' hju hDef
      · simp only [h1, ite_false] at hDef
        exact hInv.deferred_sound j' u' hju hDef
    · exact hInv.req_count
    · -- `reply_balance`: `reqWire i j` drops by 1; if `defer`, `deferred j i` rises by 1; else `replySends` rises by 1!
      dsimp only
      have hRestEq : ∀ u v : Fin n, ¬ (u = i ∧ v = j) →
          ((if u = i ∧ v = j then rest else s.reqWire u v).length +
            (if (if v = j ∧ u = i then (if defer then true else s.deferred v u) else s.deferred v u) then 1 else 0)) =
          ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) := by
        intro u v hNot
        have hNot2 : ¬ (v = j ∧ u = i) := fun h => hNot ⟨h.2, h.1⟩
        simp [hNot, hNot2]
      have hSumDiff :
          (∑ u : Fin n, ∑ v : Fin n, ((if u = i ∧ v = j then rest else s.reqWire u v).length +
            (if (if v = j ∧ u = i then (if defer then true else s.deferred v u) else s.deferred v u) then 1 else 0))) +
          (if defer then 0 else 1) =
          ∑ u : Fin n, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) := by
        have hL1 : (∑ u : Fin n, ∑ v : Fin n, ((if u = i ∧ v = j then rest else s.reqWire u v).length +
            (if (if v = j ∧ u = i then (if defer then true else s.deferred v u) else s.deferred v u) then 1 else 0))) =
            (∑ v : Fin n, ((if i = i ∧ v = j then rest else s.reqWire i v).length +
              (if (if v = j ∧ i = i then (if defer then true else s.deferred v i) else s.deferred v i) then 1 else 0))) +
            ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n, ((if u = i ∧ v = j then rest else s.reqWire u v).length +
              (if (if v = j ∧ u = i then (if defer then true else s.deferred v u) else s.deferred v u) then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hR1 : (∑ u : Fin n, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0))) =
            (∑ v : Fin n, ((s.reqWire i v).length + (if s.deferred v i then 1 else 0))) +
            ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hOut : ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n,
            ((if u = i ∧ v = j then rest else s.reqWire u v).length +
              (if (if v = j ∧ u = i then (if defer then true else s.deferred v u) else s.deferred v u) then 1 else 0)) =
            ∑ u ∈ Finset.univ.erase i, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro u hu
          have hneU : u ≠ i := (Finset.mem_erase.mp hu).1
          apply Finset.sum_congr rfl; intro v _; exact hRestEq u v (fun h => hneU h.1)
        have hL2 : (∑ v : Fin n, ((if i = i ∧ v = j then rest else s.reqWire i v).length +
            (if (if v = j ∧ i = i then (if defer then true else s.deferred v i) else s.deferred v i) then 1 else 0))) =
            ((if i = i ∧ j = j then rest else s.reqWire i j).length +
              (if (if j = j ∧ i = i then (if defer then true else s.deferred j i) else s.deferred j i) then 1 else 0)) +
            ∑ v ∈ Finset.univ.erase j, ((if i = i ∧ v = j then rest else s.reqWire i v).length +
              (if (if v = j ∧ i = i then (if defer then true else s.deferred v i) else s.deferred v i) then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have hR2 : (∑ v : Fin n, ((s.reqWire i v).length + (if s.deferred v i then 1 else 0))) =
            ((s.reqWire i j).length + (if s.deferred j i then 1 else 0)) +
            ∑ v ∈ Finset.univ.erase j, ((s.reqWire i v).length + (if s.deferred v i then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have hIn : ∑ v ∈ Finset.univ.erase j,
            ((if i = i ∧ v = j then rest else s.reqWire i v).length +
              (if (if v = j ∧ i = i then (if defer then true else s.deferred v i) else s.deferred v i) then 1 else 0)) =
            ∑ v ∈ Finset.univ.erase j, ((s.reqWire i v).length + (if s.deferred v i then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro v hv
          have hneV : v ≠ j := (Finset.mem_erase.mp hv).1
          exact hRestEq i v (fun h => hneV h.2)
        have hPt : ((if i = i ∧ j = j then rest else s.reqWire i j).length +
            (if (if j = j ∧ i = i then (if defer then true else s.deferred j i) else s.deferred j i) then 1 else 0)) +
            (if defer then 0 else 1) =
            (s.reqWire i j).length + (if s.deferred j i then 1 else 0) := by
          rw [hWire, List.length_cons, hDefF]
          cases hD : defer <;> simp
        omega
      have hMB := hInv.reply_balance
      change (if defer then s.replySends else s.replySends + 1) +
        (∑ u : Fin n, ∑ v : Fin n, ((if u = i ∧ v = j then rest else s.reqWire u v).length +
          (if (if v = j ∧ u = i then (if defer then true else s.deferred v u) else s.deferred v u) then 1 else 0))) = s.reqSends
      cases hD : defer <;> simp [hD] at hSumDiff ⊢ <;> omega
  | recvReply j i hne hWire =>
    have hBalIJ := hInv.pair_balance i j hne
    have hRecF : s.repliesRecvd i j = false := by
      cases hr : s.repliesRecvd i j with
      | false => rfl
      | true => rw [hr] at hBalIJ; simp only [ite_true] at hBalIJ; split_ifs at hBalIJ <;> omega
    refine ⟨?_, ?_, hInv.req_ts_eq, ?_, ?_, ?_, hInv.deferred_sound, hInv.req_count, hInv.reply_balance⟩
    · intro u v huv
      dsimp only
      by_cases h1 : u = i ∧ v = j
      · rcases h1 with ⟨rfl, rfl⟩
        have hB := hInv.pair_balance u v huv
        rw [hRecF] at hB; simp at hB ⊢; omega
      · have h2 : ¬ (v = j ∧ u = i) := fun h => h1 ⟨h.2, h.1⟩
        have hB := hInv.pair_balance u v huv
        simp [h1, h2, hB]
    · intro u; dsimp only
      obtain ⟨h1, h2, h3⟩ := hInv.diag_zero u
      have hNot : ¬ (u = j ∧ u = i) := fun h => hne (h.2.symm.trans h.1)
      exact ⟨h1, h2, by simp [hNot, h3]⟩
    · intro u hCrit v hvu
      dsimp only
      by_cases h1 : u = i ∧ v = j
      · simp [h1]
      · simp [h1, hInv.crit_all_replies u hCrit v hvu]
    · intro u v huv hSeen
      dsimp only at hSeen
      by_cases h1 : u = j ∧ v = i
      · rcases h1 with ⟨rfl, rfl⟩
        exact hInv.seen_clock_gt u v huv (Or.inr (Or.inl hWire))
      · have h2 : ¬ (v = i ∧ u = j) := fun h => h1 ⟨h.2, h.1⟩
        have hOld : s.deferred u v = true ∨ s.replyWire u v > 0 ∨ s.repliesRecvd v u = true := by
          rcases hSeen with hD | hW | hR
          · exact Or.inl hD
          · simp [h1] at hW; exact Or.inr (Or.inl hW)
          · simp [h2] at hR; exact Or.inr (Or.inr hR)
        exact hInv.seen_clock_gt u v huv hOld
    · intro u v huv hSu hSv hLt
      dsimp only
      obtain ⟨hW0, hR0⟩ := hInv.priority_excl u v huv hSu hSv hLt
      by_cases h1 : u = j ∧ v = i
      · rcases h1 with ⟨rfl, rfl⟩; omega
      · have h2 : ¬ (v = i ∧ u = j) := fun h => h1 ⟨h.2, h.1⟩
        exact ⟨by simp [h1, hW0], by simp [h2, hR0]⟩
  | enterCrit i hTry hAll =>
    refine ⟨?_, hInv.diag_zero, hInv.req_ts_eq, ?_, hInv.seen_clock_gt, ?_, ?_, hInv.req_count, hInv.reply_balance⟩
    · intro u v huv
      dsimp only
      have hB := hInv.pair_balance u v huv
      by_cases hui : u = i
      · subst hui; simp [Function.update, hTry] at hB ⊢; exact hB
      · simp only [Function.update_of_ne hui]; exact hB
    · intro u hCrit v hvu
      dsimp only at hCrit
      by_cases hui : u = i
      · subst hui; exact hAll v hvu
      · rw [Function.update_of_ne hui] at hCrit; exact hInv.crit_all_replies u hCrit v hvu
    · intro u v huv hSu hSv hLt
      dsimp only at hSu hSv
      have hSu' : s.status u ≠ .rem := by
        by_cases hui : u = i
        · subst hui; simp [hTry]
        · rwa [Function.update_of_ne hui] at hSu
      have hSv' : s.status v ≠ .rem := by
        by_cases hvi : v = i
        · subst hvi; simp [hTry]
        · rwa [Function.update_of_ne hvi] at hSv
      exact hInv.priority_excl u v huv hSu' hSv' hLt
    · intro j u hju hDef
      dsimp only
      by_cases hji : j = i
      · subst hji; left; simp [Function.update]
      · rw [Function.update_of_ne hji]; exact hInv.deferred_sound j u hju hDef
  | exitCrit i hCrit =>
    refine ⟨?_, ?_, hInv.req_ts_eq, ?_, ?_, ?_, ?_, hInv.req_count, ?_⟩
    · intro u v huv
      dsimp only
      by_cases hui : u = i
      · subst hui
        have hB := hInv.pair_balance u v huv
        have hRec := hInv.crit_all_replies u hCrit v huv.symm
        rw [hCrit, hRec] at hB; simp at hB
        have hW0 : (s.reqWire u v).length = 0 := by simp [hB.1]
        have hD0 : s.deferred v u = false := by cases hd : s.deferred v u <;> simp [hd] at hB ⊢
        have hR0 : s.replyWire v u = 0 := hB.2
        simp [Function.update, huv.symm, hW0, hD0, hR0]
      · have hB := hInv.pair_balance u v huv
        by_cases hvi : v = i
        · subst hvi
          simp only [Function.update_of_ne hui]
          cases hD : s.deferred v u <;> simp [hui, hD] at hB ⊢ <;> omega
        · simp only [Function.update_of_ne hui]
          simp [hui, hvi, hB]
    · intro u; dsimp only
      obtain ⟨h1, h2, h3⟩ := hInv.diag_zero u
      refine ⟨h1, ?_, ?_⟩
      · by_cases hui : u = i <;> simp [hui, h2]
      · by_cases hui : u = i
        · subst hui; simp [h2, h3]
        · simp [hui, h3]
    · intro u hC v hvu
      dsimp only at hC ⊢
      by_cases hui : u = i
      · subst hui; simp [Function.update] at hC
      · rw [Function.update_of_ne hui] at hC
        simp [hui, hInv.crit_all_replies u hC v hvu]
    · intro u v huv hSeen
      dsimp only at hSeen
      by_cases hvi : v = i
      · subst hvi
        have hB := hInv.pair_balance v u huv.symm
        have hRec := hInv.crit_all_replies v hCrit u huv
        rw [hCrit, hRec] at hB; simp at hB
        have hD0 : s.deferred u v = false := by cases hd : s.deferred u v <;> simp [hd] at hB ⊢
        have hR0 : s.replyWire u v = 0 := hB.2
        rcases hSeen with hD | hW | hR
        · by_cases hui : u = v
          · exact absurd hui huv
          · simp [hui, hD0] at hD
        · by_cases hCond : u = v ∧ s.deferred v v = true
          · exact absurd hCond.1 huv
          · simp [hCond, hR0] at hW
        · simp at hR
      · have hOld : s.deferred u v = true ∨ s.replyWire u v > 0 ∨ s.repliesRecvd v u = true := by
          rcases hSeen with hD | hW | hR
          · by_cases hui : u = i
            · subst hui; simp at hD
            · simp [hui] at hD; exact Or.inl hD
          · by_cases hCond : u = i ∧ s.deferred i v = true
            · exact Or.inl (hCond.1 ▸ hCond.2)
            · simp [hCond] at hW; exact Or.inr (Or.inl hW)
          · simp [hvi] at hR; exact Or.inr (Or.inr hR)
        exact hInv.seen_clock_gt u v huv hOld
    · intro u v huv hSu hSv hLt
      dsimp only at hSu hSv ⊢
      have hui : u ≠ i := by intro h; subst h; simp [Function.update] at hSu
      have hvi : v ≠ i := by intro h; subst h; simp [Function.update] at hSv
      rw [Function.update_of_ne hui] at hSu
      rw [Function.update_of_ne hvi] at hSv
      obtain ⟨hW0, hR0⟩ := hInv.priority_excl u v huv hSu hSv hLt
      exact ⟨by simp [hui, hW0], by simp [hvi, hR0]⟩
    · intro j u hju hDef
      dsimp only at hDef ⊢
      by_cases hji : j = i
      · subst hji; simp at hDef
      · simp only [hji, ite_false] at hDef
        rw [Function.update_of_ne hji]; exact hInv.deferred_sound j u hju hDef
    · -- `reply_balance`: `deferred i v` flips `true → false` for all `v` in `filter (deferred i · = true)`,
      -- and `replySends` increases by that exact cardinality!
      dsimp only
      have hSum : (∑ u : Fin n, ∑ v : Fin n, ((s.reqWire u v).length + (if (if v = i then false else s.deferred v u) then 1 else 0))) +
          (Finset.univ.filter (fun v : Fin n => s.deferred i v = true)).card =
          ∑ u : Fin n, ∑ v : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) := by
        have hSwap : ∀ f : Fin n → Fin n → Nat,
            (∑ u : Fin n, ∑ v : Fin n, f u v) = ∑ v : Fin n, ∑ u : Fin n, f u v := fun f => Finset.sum_comm
        rw [hSwap (fun u v => (s.reqWire u v).length + (if (if v = i then false else s.deferred v u) then 1 else 0)),
            hSwap (fun u v => (s.reqWire u v).length + (if s.deferred v u then 1 else 0))]
        have hOut : ∑ v ∈ Finset.univ.erase i, ∑ u : Fin n,
            ((s.reqWire u v).length + (if (if v = i then false else s.deferred v u) then 1 else 0)) =
            ∑ v ∈ Finset.univ.erase i, ∑ u : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro v hv
          have hne : v ≠ i := (Finset.mem_erase.mp hv).1
          apply Finset.sum_congr rfl; intro u _; simp [hne]
        have hIn : (∑ u : Fin n, ((s.reqWire u i).length + (if (if i = i then false else s.deferred i u) then 1 else 0))) +
            (Finset.univ.filter (fun v : Fin n => s.deferred i v = true)).card =
            ∑ u : Fin n, ((s.reqWire u i).length + (if s.deferred i u then 1 else 0)) := by
          simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.card_filter]
        have hL : (∑ v : Fin n, ∑ u : Fin n, ((s.reqWire u v).length + (if (if v = i then false else s.deferred v u) then 1 else 0))) =
            (∑ u : Fin n, ((s.reqWire u i).length + (if (if i = i then false else s.deferred i u) then 1 else 0))) +
            ∑ v ∈ Finset.univ.erase i, ∑ u : Fin n, ((s.reqWire u v).length + (if (if v = i then false else s.deferred v u) then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hR : (∑ v : Fin n, ∑ u : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0))) =
            (∑ u : Fin n, ((s.reqWire u i).length + (if s.deferred i u then 1 else 0))) +
            ∑ v ∈ Finset.univ.erase i, ∑ u : Fin n, ((s.reqWire u v).length + (if s.deferred v u then 1 else 0)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        omega
      have hMB := hInv.reply_balance
      omega

private lemma raInv_reach {n : Nat} {s : RAConfig n} (hReach : RAReach n s) : RAInv s := by
  induction hReach with
  | refl => exact raInv_init n
  | tail _ hStep ih => obtain ⟨_, hS⟩ := hStep; exact raInv_step ih hS

/-- **Ricart–Agrawala (1981) Mutual Exclusion Safety (Lynch §20.1.5)**:
    In every reachable configuration, at most one process is in `.crit`. -/
theorem ra_mutex_safety {n : Nat} {s : RAConfig n} (hReach : RAReach n s)
    {i j : Fin n} (hi : s.status i = .crit) (hj : s.status j = .crit) : i = j := by
  have hInv := raInv_reach hReach
  by_contra hne
  have hRecIJ := hInv.crit_all_replies i hi j (Ne.symm hne)
  have hRecJI := hInv.crit_all_replies j hj i hne
  rcases raLt_trichotomy (s.reqTS i) i (s.reqTS j) j hne with hLt | hGt
  · have := (hInv.priority_excl i j hne (by simp [hi]) (by simp [hj]) hLt).2
    rw [hRecJI] at this; cases this
  · have := (hInv.priority_excl j i (Ne.symm hne) (by simp [hj]) (by simp [hi]) hGt).2
    rw [hRecIJ] at this; cases this

/-- **Ricart–Agrawala (1981) `2(n − 1)` Message Complexity (Lynch §20.1.5)**:
    In every reachable configuration, `reqSends = (n - 1) * numTries`,
    `replySends ≤ reqSends`, and `reqSends + replySends ≤ 2 * (n - 1) * numTries`.
    The denominator counts attempts, including those still waiting to enter. -/
theorem ra_message_complexity {n : Nat} {s : RAConfig n} (hReach : RAReach n s) :
    s.reqSends = (n - 1) * s.numTries ∧
    s.replySends ≤ s.reqSends ∧
    s.reqSends + s.replySends ≤ 2 * (n - 1) * s.numTries := by
  have hInv := raInv_reach hReach
  have h1 := hInv.req_count
  have h2 := hInv.reply_balance
  have h3 : 2 * (n - 1) * s.numTries = 2 * ((n - 1) * s.numTries) := by ring
  refine ⟨h1, by omega, by omega⟩

/-- Total messages sent (`REQUEST` + `REPLY`) in a Ricart–Agrawala configuration. -/
def raTotalSends {n : Nat} (s : RAConfig n) : Nat :=
  s.reqSends + s.replySends

/-- Outstanding request/reply obligations: unreceived wire requests plus deferred replies. -/
def raPendingReplies {n : Nat} (s : RAConfig n) : Nat :=
  ∑ i : Fin n, ∑ j : Fin n, ((s.reqWire i j).length + (if s.deferred j i then 1 else 0))

/-- Exact message conservation for Ricart–Agrawala (1981):
    `reqSends + replySends + raPendingReplies = 2 * (n - 1) * numTries`. -/
theorem ra_message_accounting {n : Nat} {s : RAConfig n} (hReach : RAReach n s) :
    raTotalSends s + raPendingReplies s = 2 * (n - 1) * s.numTries := by
  have hInv := raInv_reach hReach
  have hReq := hInv.req_count
  have hRep : s.replySends + raPendingReplies s = s.reqSends := hInv.reply_balance
  have hTwo : 2 * (n - 1) * s.numTries = (n - 1) * s.numTries + (n - 1) * s.numTries := by ring
  unfold raTotalSends
  omega

/-- Multi-step execution of Ricart–Agrawala recording the observed list of actions. -/
inductive RASteps (n : Nat) : RAConfig n → List (RAAction n) → RAConfig n → Prop where
  | nil (s : RAConfig n) : RASteps n s [] s
  | cons {s0 s1 s2 : RAConfig n} (a : RAAction n) {as : List (RAAction n)}
      (hStep : RAStep n s0 a s1) (hRest : RASteps n s1 as s2) :
      RASteps n s0 (a :: as) s2

lemma RASteps.trans {n : Nat} {s0 s1 s2 : RAConfig n} {as1 as2 : List (RAAction n)}
    (h1 : RASteps n s0 as1 s1) (h2 : RASteps n s1 as2 s2) :
    RASteps n s0 (as1 ++ as2) s2 := by
  induction h1 with
  | nil _ => exact h2
  | cons a hStep _ ih => exact RASteps.cons a hStep (ih h2)

lemma RASteps.snoc {n : Nat} {s0 s1 s2 : RAConfig n} {as : List (RAAction n)} {a : RAAction n}
    (hPre : RASteps n s0 as s1) (hStep : RAStep n s1 a s2) :
    RASteps n s0 (as ++ [a]) s2 :=
  hPre.trans (RASteps.cons a hStep (RASteps.nil s2))

lemma RASteps.to_reflTransGen {n : Nat} {s0 s : RAConfig n} {as : List (RAAction n)}
    (hSteps : RASteps n s0 as s) :
    Relation.ReflTransGen (fun s1 s2 => ∃ a, RAStep n s1 a s2) s0 s := by
  induction hSteps with
  | nil _ => exact Relation.ReflTransGen.refl
  | cons a hStep _ ih => exact Relation.ReflTransGen.head ⟨a, hStep⟩ ih

lemma RASteps.to_raReach {n : Nat} {s : RAConfig n} {as : List (RAAction n)}
    (hSteps : RASteps n (raInit n) as s) : RAReach n s :=
  hSteps.to_reflTransGen

/-- Number of processes currently in `.trying`. -/
def raTryingCount {n : Nat} (s : RAConfig n) : Nat :=
  ∑ i : Fin n, if s.status i = .trying then 1 else 0

/-- Predicate identifying critical-section entry actions (`.enterCrit _`). -/
private def raIsEnterCrit {n : Nat} : RAAction n → Bool
  | .enterCrit _ => true
  | _ => false

/-- Number of observed `.enterCrit` steps in an action list. -/
def raEnterCritCount {n : Nat} (as : List (RAAction n)) : Nat :=
  as.countP raIsEnterCrit

private lemma raTryingCount_update {n : Nat} (st : Fin n → MutexStatus) (i : Fin n) (v : MutexStatus) :
    (∑ u : Fin n, if Function.update st i v u = .trying then 1 else 0) +
      (if st i = .trying then 1 else 0) =
    (∑ u : Fin n, if st u = .trying then 1 else 0) +
      (if v = .trying then 1 else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest :
      ∑ u ∈ Finset.univ.erase i, (if Function.update st i v u = .trying then 1 else 0) =
      ∑ u ∈ Finset.univ.erase i, (if st u = .trying then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hne : u ≠ i := (Finset.mem_erase.mp hu).1
    simp [Function.update, hne]
  rw [hRest, Function.update_self]
  omega

private lemma ra_trying_step_conservation {n : Nat} {s s' : RAConfig n} {a : RAAction n}
    (hStep : RAStep n s a s') :
    s.numTries + raTryingCount s' + (if raIsEnterCrit a then 1 else 0) =
      s'.numTries + raTryingCount s := by
  cases hStep with
  | enterTry i hRem =>
    have hUpdate := raTryingCount_update s.status i .trying
    simp only [hRem, reduceCtorEq, ↓reduceIte] at hUpdate
    simp only [raTryingCount, raIsEnterCrit, Bool.false_eq_true, ↓reduceIte]
    omega
  | recvReq _ _ _ _ _ _ => rfl
  | recvReply _ _ _ _ => rfl
  | enterCrit i hTry _ =>
    have hUpdate := raTryingCount_update s.status i .crit
    simp only [hTry, reduceCtorEq, ↓reduceIte] at hUpdate
    simp only [raTryingCount, raIsEnterCrit, ↓reduceIte]
    omega
  | exitCrit i hCrit =>
    have hUpdate := raTryingCount_update s.status i .rem
    simp only [hCrit, reduceCtorEq, ↓reduceIte] at hUpdate
    simp only [raTryingCount, raIsEnterCrit, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Relative conservation between observed `.enterCrit` steps, `.trying` processes, and `numTries`. -/
theorem ra_enterCrit_trying_conservation_from {n : Nat} {s0 s : RAConfig n} {as : List (RAAction n)}
    (hSteps : RASteps n s0 as s) :
    s0.numTries + raEnterCritCount as + raTryingCount s = s.numTries + raTryingCount s0 := by
  induction hSteps with
  | nil _ => simp [raEnterCritCount]
  | cons a hStep _ ih =>
    have h1 := ra_trying_step_conservation hStep
    simp only [raEnterCritCount] at ih ⊢
    rw [List.countP_cons]
    cases hb : raIsEnterCrit a <;> simp [hb] at h1 ⊢ <;> omega

/-- Conservation between observed `.enterCrit` steps and `.trying` processes from `raInit n`:
    `raEnterCritCount as + raTryingCount s = s.numTries`. -/
theorem ra_enterCrit_trying_conservation {n : Nat} {s : RAConfig n} {as : List (RAAction n)}
    (hSteps : RASteps n (raInit n) as s) :
    raEnterCritCount as + raTryingCount s = s.numTries := by
  have h := ra_enterCrit_trying_conservation_from hSteps
  have hInitTrying : raTryingCount (raInit n) = 0 := by
    unfold raTryingCount
    apply Finset.sum_eq_zero
    intro i _
    simp [raInit]
  rw [hInitTrying, Nat.add_zero] at h
  simpa [raInit] using h

/-- When no process remains in `.trying`, `RAInv.pair_balance` (with `diag_zero` and
    `crit_all_replies`) implies there are no outstanding reply obligations. -/
theorem ra_pendingReplies_eq_zero_of_no_trying {n : Nat} {s : RAConfig n}
    (hReach : RAReach n s) (hNoTrying : ∀ i : Fin n, s.status i ≠ .trying) :
    raPendingReplies s = 0 := by
  have hInv := raInv_reach hReach
  unfold raPendingReplies
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i = j
  · subst hij
    obtain ⟨hW, hD, _⟩ := hInv.diag_zero i
    simp [hW, hD]
  · have hBal := hInv.pair_balance i j hij
    cases hStatus : s.status i with
    | rem =>
      simp [hStatus] at hBal
      omega
    | trying => exact (hNoTrying i hStatus).elim
    | crit =>
      have hRec := hInv.crit_all_replies i hStatus j (Ne.symm hij)
      have hBalance : 1 = (s.reqWire i j).length + (if s.deferred j i then 1 else 0) +
          s.replyWire j i + 1 := by
        simpa only [hStatus, hRec, reduceCtorEq, ↓reduceIte] using hBal
      omega

/-- When no attempts remain in `.trying`, every try has completed `.enterCrit`. -/
theorem ra_entries_eq_tries_of_no_trying {n : Nat} {s : RAConfig n} {as : List (RAAction n)}
    (hSteps : RASteps n (raInit n) as s)
    (hNoTrying : ∀ i : Fin n, s.status i ≠ .trying) :
    raEnterCritCount as = s.numTries := by
  have hTryCons := ra_enterCrit_trying_conservation hSteps
  have hTryZero : raTryingCount s = 0 := by
    unfold raTryingCount
    apply Finset.sum_eq_zero
    intro i _
    simp [hNoTrying i]
  omega

/-- **Ricart–Agrawala (1981) Exact `2 * (n - 1)` Messages per Completed Entry**:
    When no attempts remain in `.trying`, total messages sent equal exactly
    `2 * (n - 1) * raEnterCritCount as`. -/
theorem ra_messages_at_completed_entries {n : Nat} {s : RAConfig n} {as : List (RAAction n)}
    (hSteps : RASteps n (raInit n) as s)
    (hNoTrying : ∀ i : Fin n, s.status i ≠ .trying) :
    raTotalSends s = 2 * (n - 1) * raEnterCritCount as := by
  have hReach : RAReach n s := hSteps.to_raReach
  have hCons := ra_message_accounting hReach
  have hPend := ra_pendingReplies_eq_zero_of_no_trying hReach hNoTrying
  have hEntries := ra_entries_eq_tries_of_no_trying hSteps hNoTrying
  rw [hEntries]
  omega

/-- Infinite weakly fair execution of Ricart–Agrawala (1981). -/
structure RAFairRun (n : Nat) where
  state : Nat → RAConfig n
  act : Nat → RAAction n
  init : state 0 = raInit n
  step : ∀ k, RAStep n (state k) (act k) (state (k + 1))
  fair_recvReq : ∀ (i j : Fin n) (k : Nat), i ≠ j →
    (∀ m ≥ k, (state m).reqWire i j ≠ []) → ∃ m ≥ k, ∃ ts, act m = .recvReq i j ts
  fair_recvReply : ∀ (j i : Fin n) (k : Nat), i ≠ j →
    (∀ m ≥ k, (state m).replyWire j i > 0) → ∃ m ≥ k, act m = .recvReply j i
  fair_enterCrit : ∀ (i : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).status i = .trying ∧ ∀ j, j ≠ i → (state m).repliesRecvd i j = true) →
    ∃ m ≥ k, act m = .enterCrit i
  fair_exitCrit : ∀ (i : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).status i = .crit) → ∃ m ≥ k, act m = .exitCrit i

/-- The actual action list before a boundary of a fair run. -/
def RAFairRun.prefixActions {n : Nat} (r : RAFairRun n) : Nat → List (RAAction n)
  | 0 => []
  | k + 1 => r.prefixActions k ++ [r.act k]

/-- Each finite prefix of the fair run is a legal labeled history from initialization. -/
theorem RAFairRun.prefix_steps {n : Nat} (r : RAFairRun n) (k : Nat) :
    RASteps n (raInit n) (r.prefixActions k) (r.state k) := by
  induction k with
  | zero => rw [r.init]; exact .nil _
  | succ k ih => exact ih.snoc (r.step k)

private lemma raFairRun_reach {n : Nat} (r : RAFairRun n) (k : Nat) :
    RAReach n (r.state k) :=
  (r.prefix_steps k).to_raReach

private lemma ra_clock_mono {n : Nat} (r : RAFairRun n) (u : Fin n) {k1 k2 : Nat} (hle : k1 ≤ k2) :
    (r.state k1).clock u ≤ (r.state k2).clock u := by
  induction k2, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hStepLe : (r.state m).clock u ≤ (r.state (m + 1)).clock u := by
      have hSm := r.step m
      generalize hActM : r.act m = aM at hSm
      generalize hS1 : r.state (m + 1) = s1 at hSm
      cases hSm with
      | enterTry i _ =>
        dsimp only
        by_cases hui : u = i
        · subst hui; simp [Function.update]
        · rw [Function.update_of_ne hui]
      | recvReq i j ts _ _ _ =>
        dsimp only
        by_cases huj : u = j
        · subst huj; simp [Function.update]; omega
        · rw [Function.update_of_ne huj]
      | recvReply _ _ _ _ => exact le_rfl
      | enterCrit _ _ _ => exact le_rfl
      | exitCrit _ _ => exact le_rfl
    exact le_trans ih hStepLe

/-- **Ricart–Agrawala (1981) Mutual Exclusion Liveness (Lynch §20.1.5)**:
    In any weakly fair run `r`, every process `i0` in `.trying` at step `k0`
    eventually enters `.crit` (lockout-freedom). -/
theorem ra_mutex_liveness {n : Nat} (r : RAFairRun n)
    (i0 : Fin n) (k0 : Nat) (hTry0 : (r.state k0).status i0 = .trying) :
    ∃ K ≥ k0, (r.state K).status i0 = .crit := by
  classical
  -- Step 1: Any process `c` in `.crit` at step `k` eventually exits `.crit`!
  have hCritExits : ∀ (c : Fin n) (k : Nat), (r.state k).status c = .crit →
      ∃ k1 > k, (r.state k1).status c = .rem := by
    intro c k hCk
    by_contra hNo
    push Not at hNo
    have hStayC : ∀ m ≥ k, (r.state m).status c = .crit := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hCk
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hCk
        · have hCm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterTry i hRem =>
            by_cases hi : c = i
            · subst hi; rw [hCm] at hRem; cases hRem
            · dsimp only; rw [Function.update_of_ne hi]; exact hCm
          | recvReq _ _ _ _ _ _ => exact hCm
          | recvReply _ _ _ _ => exact hCm
          | enterCrit i _ _ =>
            by_cases hi : c = i
            · subst hi; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hi]; exact hCm
          | exitCrit i _ =>
            by_cases hi : c = i
            · subst hi
              have hR : (r.state (m' + 1)).status c = .rem := by rw [hS1]; simp [Function.update]
              exact absurd hR (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hi]; exact hCm
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitCrit c k hStayC
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitCrit _ =>
      have hR : (r.state (m + 1)).status c = .rem := by rw [hS1]; simp [Function.update]
      exact hNo (m + 1) (by omega) hR
  -- Step 2: Any process `u` in `.trying` at step `k` with `reqTS = t` that stays in `.trying` forever
  -- eventually gets its request processed by EVERY `j ≠ u`, which guarantees `clock j > t`!
  have hReqDelivered : ∀ (u j : Fin n) (k : Nat), u ≠ j →
      (∀ m ≥ k, (r.state m).status u = .trying) →
      ∃ k1 ≥ k, (r.state k1).reqWire u j = [] ∧ (r.state k1).reqTS u < (r.state k1).clock j := by
    intro u j k huj hTryU
    have hInvK := raInv_reach (raFairRun_reach r k)
    have hTSConst : ∀ m ≥ k, (r.state m).reqTS u = (r.state k).reqTS u := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; rfl
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · rfl
        · have hPrev := ihm (Nat.lt_succ_iff.mp hLt)
          have hTryM := hTryU m' (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterTry i hRem =>
            by_cases hi : u = i
            · subst hi; rw [hTryM] at hRem; cases hRem
            · dsimp only; rw [Function.update_of_ne hi]; exact hPrev
          | recvReq _ _ _ _ _ _ => exact hPrev
          | recvReply _ _ _ _ => exact hPrev
          | enterCrit _ _ _ => exact hPrev
          | exitCrit _ _ => exact hPrev
    by_cases hEmptyK : (r.state k).reqWire u j = []
    · have hBal := hInvK.pair_balance u j huj
      rw [hTryU k le_rfl, hEmptyK] at hBal; simp at hBal
      have hSeen : (r.state k).deferred j u = true ∨ (r.state k).replyWire j u > 0 ∨ (r.state k).repliesRecvd u j = true := by
        cases hD : (r.state k).deferred j u <;> cases hR : (r.state k).repliesRecvd u j <;> simp [hD, hR] at hBal ⊢
        omega
      exact ⟨k, le_rfl, hEmptyK, hInvK.seen_clock_gt j u huj.symm hSeen⟩
    · have hExRecv : ∃ m ≥ k, ∃ ts, r.act m = .recvReq u j ts := by
        by_contra hNo
        have hStayNE : ∀ m ≥ k, (r.state m).reqWire u j ≠ [] := by
          intro m hm
          induction m with
          | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hEmptyK
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact hEmptyK
            · have hNE := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | enterTry i _ =>
                dsimp only
                by_cases h1 : u = i ∧ j ≠ i
                · simp [h1]
                · simp [h1, hNE]
              | recvReq i' j' ts _ _ _ =>
                by_cases h1 : u = i' ∧ j = j'
                · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, ts, hActM⟩ hNo
                · dsimp only; simp [h1, hNE]
              | recvReply _ _ _ _ => exact hNE
              | enterCrit _ _ _ => exact hNE
              | exitCrit _ _ => exact hNE
        exact hNo (r.fair_recvReq u j k huj hStayNE)
      obtain ⟨m, hmGe, ts, hActM⟩ := hExRecv
      have hInvM := raInv_reach (raFairRun_reach r m)
      have hSm := r.step m
      generalize hS1 : r.state (m + 1) = s1 at hSm
      rw [hActM] at hSm
      cases hSm with
      | recvReq =>
        rename_i rest _ hWire
        have hBalM := hInvM.pair_balance u j huj
        rw [hTryU m hmGe, hWire, List.length_cons] at hBalM; simp at hBalM
        have hRestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hTsEq : ts = (r.state m).reqTS u := hInvM.req_ts_eq u j ts (by rw [hWire]; simp)
        refine ⟨m + 1, by omega, ?_, ?_⟩
        · rw [hS1]; simp [hRestNil]
        · rw [hS1]; dsimp only; rw [Function.update_self, ← hTsEq]; omega
  -- Step 3: Now prove `ra_mutex_liveness` by strong induction on the number of processes `j`
  -- that can EVER have higher priority than `(t, u)`!
  -- Specifically, prove a general helper: if `u` is in `.trying` at `k` with `reqTS u = t`,
  -- AND EVERY `j ≠ u` satisfies `t < (r.state k).clock j`, then `u` eventually enters `.crit`!
  -- (By induction on `D = (Finset.univ.filter (fun j => j ≠ u ∧ (r.state k).status j ≠ .rem ∧ raLt (r.state k).reqTS j j t u)).card`!)
  have hEnterOnceSeen : ∀ D : Nat, ∀ (u : Fin n) (k : Nat),
      (r.state k).status u = .trying →
      (∀ j : Fin n, j ≠ u → (r.state k).reqTS u < (r.state k).clock j) →
      (Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state k).status j ≠ .rem ∧
        raLt ((r.state k).reqTS j) j ((r.state k).reqTS u) u)).card ≤ D →
      ∃ K ≥ k, (r.state K).status u = .crit := by
    intro D
    induction D with
    | zero =>
      intro u k hTryU hClkGt hCard0
      by_contra hNeverU
      push Not at hNeverU
      have hTryAll : ∀ m ≥ k, (r.state m).status u = .trying ∧ (r.state m).reqTS u = (r.state k).reqTS u := by
        intro m hm
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTryU, rfl⟩
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact ⟨hTryU, rfl⟩
          · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterTry i hRem =>
              by_cases hi : u = i
              · subst hi; rw [hTm] at hRem; cases hRem
              · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
            | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
            | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
            | enterCrit i _ _ =>
              by_cases hi : u = i
              · subst hi
                have hC : (r.state (m' + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
                exact absurd hC (hNeverU (m' + 1) (by omega))
              · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
            | exitCrit i hCrit =>
              by_cases hi : u = i
              · subst hi; rw [hTm] at hCrit; cases hCrit
              · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
      -- No `j ≠ u` EVER has higher priority than `u` for any `m ≥ k`!
      have hNoHigher : ∀ m ≥ k, ∀ j : Fin n, j ≠ u →
          (r.state m).status j ≠ .rem → ¬ raLt ((r.state m).reqTS j) j ((r.state k).reqTS u) u := by
        intro m hm
        induction m with
        | zero =>
          have : k = 0 := Nat.le_zero.mp hm; subst this
          intro j hju hSj hLt
          have hMem : j ∈ Finset.univ.filter (fun x : Fin n => x ≠ u ∧ (r.state 0).status x ≠ .rem ∧
              raLt ((r.state 0).reqTS x) x ((r.state 0).reqTS u) u) := by
            simp [hju, hSj, hLt]
          have hPos : 0 < (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ (r.state 0).status x ≠ .rem ∧
              raLt ((r.state 0).reqTS x) x ((r.state 0).reqTS u) u)).card := Finset.card_pos.mpr ⟨j, hMem⟩
          omega
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with hEqK | hLtM
          · subst hEqK
            intro j hju hSj hLt
            have hMem : j ∈ Finset.univ.filter (fun x : Fin n => x ≠ u ∧ (r.state (m' + 1)).status x ≠ .rem ∧
                raLt ((r.state (m' + 1)).reqTS x) x ((r.state (m' + 1)).reqTS u) u) := by
              simp [hju, hSj, hLt]
            have hPos := Finset.card_pos.mpr ⟨j, hMem⟩; omega
          · have hPrev := ihm (Nat.lt_succ_iff.mp hLtM)
            intro j hju hSj hLt
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterTry i _ =>
              by_cases hji : j = i
              · subst hji
                have hClkM : (r.state k).reqTS u < (r.state m').clock j :=
                  lt_of_lt_of_le (hClkGt j hju) (ra_clock_mono r j (Nat.lt_succ_iff.mp hLtM))
                have hTSNew : (r.state (m' + 1)).reqTS j = (r.state m').clock j + 1 := by
                  rw [hS1]; simp [Function.update]
                rw [hTSNew] at hLt; unfold raLt at hLt; omega
              · rw [hS1] at hSj hLt; dsimp only at hSj hLt
                rw [Function.update_of_ne hji] at hSj hLt
                exact hPrev j hju hSj hLt
            | recvReq _ _ _ _ _ _ => rw [hS1] at hSj hLt; exact hPrev j hju hSj hLt
            | recvReply _ _ _ _ => rw [hS1] at hSj hLt; exact hPrev j hju hSj hLt
            | enterCrit i hTryI _ =>
              by_cases hji : j = i
              · subst hji; rw [hS1] at hLt; exact hPrev j hju (by simp [hTryI]) hLt
              · rw [hS1] at hSj hLt; dsimp only at hSj hLt
                rw [Function.update_of_ne hji] at hSj
                exact hPrev j hju hSj hLt
            | exitCrit i _ =>
              by_cases hji : j = i
              · subst hji; rw [hS1] at hSj; simp [Function.update] at hSj
              · rw [hS1] at hSj hLt; dsimp only at hSj hLt
                rw [Function.update_of_ne hji] at hSj
                exact hPrev j hju hSj hLt
      -- Therefore EVERY `j ≠ u` eventually sends its reply and `u` receives it (`repliesRecvd u j = true`)!
      have hRecvdEventually : ∀ j : Fin n, j ≠ u → ∃ kj ≥ k, (r.state kj).repliesRecvd u j = true := by
        intro j hju
        -- Wait until `reqWire u j = []`!
        obtain ⟨k1, hk1Ge, hWEmpty, _⟩ := hReqDelivered u j k hju.symm (fun m hm => (hTryAll m hm).1)
        -- Helper: `repliesRecvd u j = true` is permanent while `u` stays in `.trying`!
        -- Check `pair_balance` at `k1`: either `repliesRecvd u j = true`, `replyWire j u > 0`, or `deferred j u = true`!
        have hInv1 := raInv_reach (raFairRun_reach r k1)
        have hBal1 := hInv1.pair_balance u j hju.symm
        rw [(hTryAll k1 hk1Ge).1, hWEmpty] at hBal1; simp at hBal1
        -- Helper: if `replyWire j u > 0` at `k2 ≥ k`, then `u` eventually receives it!
        have hFromReplyWire : ∀ k2 ≥ k, (r.state k2).replyWire j u > 0 →
            ∃ k3 ≥ k, (r.state k3).repliesRecvd u j = true := by
          intro k2 hk2 hRW2
          have hExRR : ∃ m ≥ k2, r.act m = .recvReply j u := by
            by_contra hNoRR
            have hStayRW : ∀ m ≥ k2, (r.state m).replyWire j u > 0 := by
              intro m hm
              induction m with
              | zero => have : k2 = 0 := Nat.le_zero.mp hm; subst this; exact hRW2
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                · exact hRW2
                · have hWm := ihm (Nat.lt_succ_iff.mp hLt)
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | enterTry _ _ => exact hWm
                  | recvReq i' j' _ _ _ _ =>
                    dsimp only
                    by_cases h1 : j = j' ∧ u = i'
                    · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ite_true]; split_ifs <;> omega
                    · simp [h1, hWm]
                  | recvReply j' i' _ _ =>
                    by_cases h1 : j = j' ∧ u = i'
                    · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoRR
                    · dsimp only; simp [h1, hWm]
                  | enterCrit _ _ _ => exact hWm
                  | exitCrit i' _ =>
                    dsimp only
                    by_cases h1 : j = i' ∧ (r.state m').deferred i' u = true
                    · simp [h1]
                    · simp [h1, hWm]
            exact hNoRR (r.fair_recvReply j u k2 hju.symm hStayRW)
          obtain ⟨m, hmGe, hActM⟩ := hExRR
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | recvReply _ _ => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
        by_cases hR1 : (r.state k1).repliesRecvd u j = true
        · exact ⟨k1, hk1Ge, hR1⟩
        · by_cases hRW1 : (r.state k1).replyWire j u > 0
          · exact hFromReplyWire k1 hk1Ge hRW1
          · -- Must have `deferred j u = true` at `k1`!
            have hDef1 : (r.state k1).deferred j u = true := by
              cases hd : (r.state k1).deferred j u <;> simp [hd, hR1] at hBal1 ⊢; omega
            have hCritJ : (r.state k1).status j = .crit := by
              rcases hInv1.deferred_sound j u hju hDef1 with hC | ⟨hT, hLt⟩
              · exact hC
              · rw [(hTryAll k1 hk1Ge).2] at hLt
                exact absurd hLt (hNoHigher k1 hk1Ge j hju (by simp [hT]))
            obtain ⟨k2, hk2Gt, hRemJ⟩ := hCritExits j k1 hCritJ
            have hReqStillEmpty : ∀ m ≥ k1, (r.state m).reqWire u j = [] := by
              intro m hm
              induction m with
              | zero => have : k1 = 0 := Nat.le_zero.mp hm; subst this; exact hWEmpty
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLtM
                · exact hWEmpty
                · have hEm := ihm (Nat.lt_succ_iff.mp hLtM)
                  have hTryM := (hTryAll m' (le_trans hk1Ge (Nat.lt_succ_iff.mp hLtM))).1
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | enterTry i hRem =>
                    by_cases hi : u = i
                    · subst hi; rw [hTryM] at hRem; cases hRem
                    · dsimp only; have hNot : ¬ (u = i ∧ j ≠ i) := fun h => hi h.1; simp [hNot, hEm]
                  | recvReq i' j' _ _ _ hW =>
                    by_cases h1 : u = i' ∧ j = j'
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hEm] at hW; cases hW
                    · dsimp only; simp [h1, hEm]
                  | recvReply _ _ _ _ => exact hEm
                  | enterCrit _ _ _ => exact hEm
                  | exitCrit _ _ => exact hEm
            have hInv2 := raInv_reach (raFairRun_reach r k2)
            have hDef2F : (r.state k2).deferred j u = false := by
              cases hd : (r.state k2).deferred j u with
              | false => rfl
              | true =>
                rcases hInv2.deferred_sound j u hju hd with hC | ⟨hT, _⟩
                · rw [hRemJ] at hC; cases hC
                · rw [hRemJ] at hT; cases hT
            have hBal2 := hInv2.pair_balance u j hju.symm
            rw [(hTryAll k2 (by omega)).1, hReqStillEmpty k2 (by omega), hDef2F] at hBal2; simp at hBal2
            by_cases hR2 : (r.state k2).repliesRecvd u j = true
            · exact ⟨k2, by omega, hR2⟩
            · have hRW2 : (r.state k2).replyWire j u > 0 := by simp [hR2] at hBal2; omega
              exact hFromReplyWire k2 (by omega) hRW2
      have hRecvdPersist : ∀ j : Fin n, ∀ k1 k2, k ≤ k1 → k1 ≤ k2 →
          (r.state k1).repliesRecvd u j = true → (r.state k2).repliesRecvd u j = true := by
        intro j k1 k2 hk1 hk12 hR1
        induction k2 with
        | zero => have : k1 = 0 := Nat.le_zero.mp hk12; subst this; exact hR1
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hk12 with rfl | hLtM
          · exact hR1
          · have hRm := ihm (Nat.lt_succ_iff.mp hLtM)
            have hTryM := (hTryAll m' (le_trans hk1 (Nat.lt_succ_iff.mp hLtM))).1
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterTry i hRem =>
              by_cases hi : u = i
              · subst hi; rw [hTryM] at hRem; cases hRem
              · dsimp only; simp [hi, hRm]
            | recvReq _ _ _ _ _ _ => exact hRm
            | recvReply j' i' _ _ =>
              dsimp only
              by_cases h1 : u = i' ∧ j = j'
              · simp [h1]
              · simp [h1, hRm]
            | enterCrit _ _ _ => exact hRm
            | exitCrit i hCrit =>
              by_cases hi : u = i
              · subst hi; rw [hTryM] at hCrit; cases hCrit
              · dsimp only; simp [hi, hRm]
      have hUniform : ∃ Kmax ≥ k, ∀ j : Fin n, j ≠ u → (r.state Kmax).repliesRecvd u j = true := by
        let fK : Fin n → Nat := fun j =>
          if h : j ≠ u then Classical.choose (hRecvdEventually j h) else k
        let Kmax := Finset.univ.sup (fun j : Fin n => max k (fK j))
        refine ⟨max k Kmax, le_max_left _ _, fun j hju => ?_⟩
        have hSpec := Classical.choose_spec (hRecvdEventually j hju)
        have hLe : fK j ≤ max k Kmax := by
          have h1 : max k (fK j) ≤ Kmax := Finset.le_sup (f := fun x : Fin n => max k (fK x)) (Finset.mem_univ j)
          exact le_trans (le_max_right _ _) (le_trans h1 (le_max_right _ _))
        have hEqFK : fK j = Classical.choose (hRecvdEventually j hju) := by simp [fK, hju]
        rw [hEqFK] at hLe
        exact hRecvdPersist j _ (max k Kmax) hSpec.1 hLe hSpec.2
      obtain ⟨Kmax, hKmaxGe, hAllR⟩ := hUniform
      have hStayAll : ∀ m ≥ Kmax, (r.state m).status u = .trying ∧ ∀ j, j ≠ u → (r.state m).repliesRecvd u j = true :=
        fun m hm => ⟨(hTryAll m (le_trans hKmaxGe hm)).1, fun j hju =>
          hRecvdPersist j Kmax m hKmaxGe hm (hAllR j hju)⟩
      obtain ⟨m, hmGe, hActM⟩ := r.fair_enterCrit u Kmax hStayAll
      have hSm := r.step m
      generalize hS1 : r.state (m + 1) = s1 at hSm
      rw [hActM] at hSm
      cases hSm with
      | enterCrit _ _ =>
        have hC : (r.state (m + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
        exact hNeverU (m + 1) (by omega) hC
    | succ D' ih =>
      intro u k hTryU hClkGt hCardLe
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state k).status j ≠ .rem ∧
        raLt ((r.state k).reqTS j) j ((r.state k).reqTS u) u)
      by_cases hEmpty : S = ∅
      · exact ih u k hTryU hClkGt (by change S.card ≤ D'; rw [hEmpty]; simp)
      · have hSNE : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
        let key : Fin n → Nat := fun j => (r.state k).reqTS j * n + j.1
        obtain ⟨v, hvS, hvMin⟩ := Finset.exists_min_image S key hSNE
        have hvSpec := (Finset.mem_filter.mp hvS).2
        have hvNeU : v ≠ u := hvSpec.1
        have hvNeRem : (r.state k).status v ≠ .rem := hvSpec.2.1
        have hvLtU : raLt ((r.state k).reqTS v) v ((r.state k).reqTS u) u := hvSpec.2.2
        by_cases hEarly : ∃ K ≥ k, (r.state K).status u = .crit
        · exact hEarly
        · push Not at hEarly
          have hTryUAll : ∀ m ≥ k, (r.state m).status u = .trying ∧ (r.state m).reqTS u = (r.state k).reqTS u := by
            intro m hm
            induction m with
            | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTryU, rfl⟩
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact ⟨hTryU, rfl⟩
              · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i hRem =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hRem; cases hRem
                  · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
                | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
                | enterCrit i _ _ =>
                  by_cases hi : u = i
                  · subst hi; exact absurd (by rw [hS1]; simp [Function.update]) (hEarly (m' + 1) (by omega))
                  · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                | exitCrit i hCrit =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hCrit; cases hCrit
                  · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
          have hAheadSub : ∀ m ≥ k, ∀ x : Fin n,
              x ≠ u → (r.state m).status x ≠ .rem →
              raLt ((r.state m).reqTS x) x ((r.state k).reqTS u) u →
              x ∈ S ∧ (r.state m).reqTS x = (r.state k).reqTS x := by
            intro m hm
            induction m with
            | zero =>
              have : k = 0 := Nat.le_zero.mp hm; subst this
              intro x hxu hSx hLt; exact ⟨by simp [S, hxu, hSx, hLt], rfl⟩
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLtM
              · intro x hxu hSx hLt; exact ⟨by simp [S, hxu, hSx, hLt], rfl⟩
              · have hPrev := ihm (Nat.lt_succ_iff.mp hLtM)
                intro x hxu hSx hLt
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i _ =>
                  by_cases hxi : x = i
                  · subst hxi
                    have hClkM : (r.state k).reqTS u < (r.state m').clock x :=
                      lt_of_lt_of_le (hClkGt x hxu) (ra_clock_mono r x (Nat.lt_succ_iff.mp hLtM))
                    have hTSNew : (r.state (m' + 1)).reqTS x = (r.state m').clock x + 1 := by
                      rw [hS1]; simp [Function.update]
                    rw [hTSNew] at hLt; unfold raLt at hLt; omega
                  · rw [hS1] at hSx hLt; dsimp only at hSx hLt
                    rw [Function.update_of_ne hxi] at hSx hLt
                    have ⟨h1, h2⟩ := hPrev x hxu hSx hLt
                    refine ⟨h1, ?_⟩
                    dsimp only; rw [Function.update_of_ne hxi]; exact h2
                | recvReq _ _ _ _ _ _ => rw [hS1] at hSx hLt; exact hPrev x hxu hSx hLt
                | recvReply _ _ _ _ => rw [hS1] at hSx hLt; exact hPrev x hxu hSx hLt
                | enterCrit i hTryI _ =>
                  by_cases hxi : x = i
                  · subst hxi; rw [hS1] at hLt; exact hPrev x hxu (by simp [hTryI]) hLt
                  · rw [hS1] at hSx hLt; dsimp only at hSx hLt; rw [Function.update_of_ne hxi] at hSx
                    exact hPrev x hxu hSx hLt
                | exitCrit i _ =>
                  by_cases hxi : x = i
                  · subst hxi; rw [hS1] at hSx; simp [Function.update] at hSx
                  · rw [hS1] at hSx hLt; dsimp only at hSx hLt; rw [Function.update_of_ne hxi] at hSx
                    exact hPrev x hxu hSx hLt
          have hVExits : ∃ kEnd ≥ k, (r.state kEnd).status v = .rem := by
            cases hStV : (r.state k).status v with
            | rem => exact absurd hStV hvNeRem
            | crit =>
              obtain ⟨k1, hk1Gt, hRemV⟩ := hCritExits v k hStV
              exact ⟨k1, by omega, hRemV⟩
            | trying =>
              by_cases hVCrit : ∃ kC ≥ k, (r.state kC).status v = .crit
              · obtain ⟨kC, hkCGe, hCV⟩ := hVCrit
                obtain ⟨k1, hk1Gt, hRemV⟩ := hCritExits v kC hCV
                exact ⟨k1, by omega, hRemV⟩
              · push Not at hVCrit
                have hTryVAll : ∀ m ≥ k, (r.state m).status v = .trying ∧ (r.state m).reqTS v = (r.state k).reqTS v := by
                  intro m hm
                  induction m with
                  | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hStV, rfl⟩
                  | succ m' ihm =>
                    rcases Nat.eq_or_lt_of_le hm with rfl | hLtM
                    · exact ⟨hStV, rfl⟩
                    · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLtM)
                      have hSm := r.step m'
                      generalize hActM : r.act m' = aM at hSm
                      generalize hS1 : r.state (m' + 1) = s1 at hSm
                      cases hSm with
                      | enterTry i hRem =>
                        by_cases hi : v = i
                        · subst hi; rw [hTm] at hRem; cases hRem
                        · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                      | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
                      | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
                      | enterCrit i _ _ =>
                        by_cases hi : v = i
                        · subst hi; exact absurd (by rw [hS1]; simp [Function.update]) (hVCrit (m' + 1) (by omega))
                        · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                      | exitCrit i hCrit =>
                        by_cases hi : v = i
                        · subst hi; rw [hTm] at hCrit; cases hCrit
                        · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                have hAllSeenV : ∃ kV ≥ k, ∀ j : Fin n, j ≠ v → (r.state kV).reqTS v < (r.state kV).clock j := by
                  let fK : Fin n → Nat := fun j =>
                    if h : j ≠ v then Classical.choose (hReqDelivered v j k h.symm (fun m hm => (hTryVAll m hm).1)) else k
                  let kV := max k (Finset.univ.sup (fun j : Fin n => max k (fK j)))
                  refine ⟨kV, le_max_left _ _, fun j hjv => ?_⟩
                  have hSpec := Classical.choose_spec (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1))
                  have hLe : Classical.choose (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1)) ≤ kV := by
                    have h1 : max k (fK j) ≤ Finset.univ.sup (fun x : Fin n => max k (fK x)) :=
                      Finset.le_sup (f := fun x : Fin n => max k (fK x)) (Finset.mem_univ j)
                    have hEq : fK j = Classical.choose (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1)) := by simp [fK, hjv]
                    rw [← hEq]; exact le_trans (le_max_right _ _) (le_trans h1 (le_max_right _ _))
                  have hTS1 : (r.state kV).reqTS v = (r.state (Classical.choose (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1)))).reqTS v := by
                    rw [(hTryVAll kV (le_max_left _ _)).2, (hTryVAll _ hSpec.1).2]
                  rw [hTS1]
                  exact lt_of_lt_of_le hSpec.2.2 (ra_clock_mono r j hLe)
                obtain ⟨kV, hkVGe, hClkV⟩ := hAllSeenV
                have hCardV0 : (Finset.univ.filter (fun j : Fin n => j ≠ v ∧ (r.state kV).status j ≠ .rem ∧
                    raLt ((r.state kV).reqTS j) j ((r.state kV).reqTS v) v)).card ≤ 0 := by
                  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro j _ ⟨hjv, hSj, hLtV⟩
                  rw [(hTryVAll kV hkVGe).2] at hLtV
                  have hLtU' : raLt ((r.state kV).reqTS j) j ((r.state k).reqTS u) u := raLt_trans hLtV hvLtU
                  by_cases hju : j = u
                  · subst hju; rw [(hTryUAll kV hkVGe).2] at hLtU'; exact raLt_irrefl _ _ hLtU'
                  · obtain ⟨hjInS, hjTSEq⟩ := hAheadSub kV hkVGe j hju hSj hLtU'
                    rw [hjTSEq] at hLtV
                    have hKeyLe : key v ≤ key j := hvMin j hjInS
                    dsimp only [key] at hKeyLe
                    unfold raLt at hLtV
                    rcases hLtV with hT | ⟨hEq, hId⟩
                    · have h1 : (r.state k).reqTS j * n + j.1 < ((r.state k).reqTS j + 1) * n := by
                        rw [Nat.add_mul, Nat.one_mul]; omega
                      have h2 : ((r.state k).reqTS j + 1) * n ≤ (r.state k).reqTS v * n :=
                        Nat.mul_le_mul_right n (Nat.succ_le_of_lt hT)
                      omega
                    · rw [hEq] at hKeyLe; omega
                obtain ⟨kC, hkCGe, hCV⟩ := ih v kV (hTryVAll kV hkVGe).1 hClkV (Nat.le_trans hCardV0 (Nat.zero_le D'))
                exact absurd hCV (hVCrit kC (le_trans hkVGe hkCGe))
          obtain ⟨kEnd, hkEndGe, hRemV⟩ := hVExits
          have hSubErase : Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state kEnd).status j ≠ .rem ∧
              raLt ((r.state kEnd).reqTS j) j ((r.state kEnd).reqTS u) u) ⊆ S.erase v := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_erase]
            refine ⟨?_, ?_⟩
            · intro hEq; subst hEq; exact hj.2.1 hRemV
            · rw [(hTryUAll kEnd hkEndGe).2] at hj
              exact (hAheadSub kEnd hkEndGe j hj.1 hj.2.1 hj.2.2).1
          have hCardDrop : (Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state kEnd).status j ≠ .rem ∧
              raLt ((r.state kEnd).reqTS j) j ((r.state kEnd).reqTS u) u)).card ≤ D' := by
            have h1 := Finset.card_le_card hSubErase
            rw [Finset.card_erase_of_mem hvS] at h1
            have hSCard : S.card ≤ D' + 1 := hCardLe
            have hSPos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
            omega
          have hClkEnd : ∀ j : Fin n, j ≠ u → (r.state kEnd).reqTS u < (r.state kEnd).clock j := fun j hju => by
            rw [(hTryUAll kEnd hkEndGe).2]
            exact lt_of_lt_of_le (hClkGt j hju) (ra_clock_mono r j hkEndGe)
          obtain ⟨K, hKGe, hCritU⟩ := ih u kEnd (hTryUAll kEnd hkEndGe).1 hClkEnd hCardDrop
          exact ⟨K, le_trans hkEndGe hKGe, hCritU⟩
  by_cases hEarly : ∃ K ≥ k0, (r.state K).status i0 = .crit
  · exact hEarly
  · push Not at hEarly
    have hTry0All : ∀ m ≥ k0, (r.state m).status i0 = .trying ∧ (r.state m).reqTS i0 = (r.state k0).reqTS i0 := by
      intro m hm
      induction m with
      | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTry0, rfl⟩
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact ⟨hTry0, rfl⟩
        · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterTry i hRem =>
            by_cases hi : i0 = i
            · subst hi; rw [hTm] at hRem; cases hRem
            · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
          | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
          | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
          | enterCrit i _ _ =>
            by_cases hi : i0 = i
            · subst hi; exact absurd (by rw [hS1]; simp [Function.update]) (hEarly (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
          | exitCrit i hCrit =>
            by_cases hi : i0 = i
            · subst hi; rw [hTm] at hCrit; cases hCrit
            · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
    have hAllSeen0 : ∃ k1 ≥ k0, ∀ j : Fin n, j ≠ i0 → (r.state k1).reqTS i0 < (r.state k1).clock j := by
      let fK : Fin n → Nat := fun j =>
        if h : j ≠ i0 then Classical.choose (hReqDelivered i0 j k0 h.symm (fun m hm => (hTry0All m hm).1)) else k0
      let k1 := max k0 (Finset.univ.sup (fun j : Fin n => max k0 (fK j)))
      refine ⟨k1, le_max_left _ _, fun j hji => ?_⟩
      have hSpec := Classical.choose_spec (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1))
      have hLe : Classical.choose (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1)) ≤ k1 := by
        have h1 : max k0 (fK j) ≤ Finset.univ.sup (fun x : Fin n => max k0 (fK x)) :=
          Finset.le_sup (f := fun x : Fin n => max k0 (fK x)) (Finset.mem_univ j)
        have hEq : fK j = Classical.choose (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1)) := by simp [fK, hji]
        rw [← hEq]; exact le_trans (le_max_right _ _) (le_trans h1 (le_max_right _ _))
      have hTS1 : (r.state k1).reqTS i0 = (r.state (Classical.choose (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1)))).reqTS i0 := by
        rw [(hTry0All k1 (le_max_left _ _)).2, (hTry0All _ hSpec.1).2]
      rw [hTS1]
      exact lt_of_lt_of_le hSpec.2.2 (ra_clock_mono r j hLe)
    obtain ⟨k1, hk1Ge, hClk1⟩ := hAllSeen0
    have hCardLeN : (Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ (r.state k1).status j ≠ .rem ∧
        raLt ((r.state k1).reqTS j) j ((r.state k1).reqTS i0) i0)).card ≤ n := by
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := Finset.card_fin n
    obtain ⟨K, hKGe, hCrit⟩ := hEnterOnceSeen n i0 k1 (hTry0All k1 hk1Ge).1 hClk1 hCardLeN
    exact ⟨K, le_trans hk1Ge hKGe, hCrit⟩

end RicartAgrawala


end DistributedAlgorithms.NetworkResourceAllocation.NetworkMutex

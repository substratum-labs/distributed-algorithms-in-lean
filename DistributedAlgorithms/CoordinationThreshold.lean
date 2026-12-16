import DistributedAlgorithms.CoordinationInformation

/-!
# Signal-and-private-root threshold coordination under omissions

This module formalizes the signal-and-private-root threshold protocol on `n ≥ 2`
processes over a fixed arbitrary directed topology `edge` and receive-omission
schedule `mask` with Boolean initial inputs:

1. **Modified information height and level**: height `0` is automatic; height `1`
   requires both some initial `true` input and `(0, root)` in the causal cone;
   height `h + 2` requires every distinct peer to attain modified height `h + 1`
   at some point causally reaching the node.
2. **Comparison and spread**: for `n ≥ 2`,
   `modLevel ≤ informationLevel ≤ modLevel + 1`, and the spread of `modLevel`
   across all processes at any fixed horizon is at most `1`.
3. **Actual local message-passing implementation**: implemented via
   `Synchronous.Protocol` and `Omission.run`. Only `root` is initialized with the
   positive key `k`; nonroots start with `key = none` and never learn `k` before
   causal delivery from `(0, root)`. Each node propagates the key, a `true`-signal
   bit, and per-peer maximum height evidence, updating its local height to equal
   `modLevel` at every round.
4. **Discrete uniform threshold voting on `Fin W` (`0 < W`)**: sampling key
   `c.val + 1 ∈ {1, ..., W}`, a process votes `true` iff `c.val + 1 ≤ modLevel`.
   We prove exact finite counts (including saturation at `W`): joint success occurs
   on exactly `min W minModLevel` keys, disagreement occurs only in the single
   integer bucket `c.val = minModLevel` (when `minModLevel < maxModLevel` and
   `minModLevel < W`), weak validity holds (all-`false` input yields no `true`
   votes), a single `false` input does not veto `true` votes, and partitioning
   `(0, W]` into `W` unit intervals yields the same threshold comparison.
-/

universe u

namespace DistributedAlgorithms.CoordinationThreshold
open DistributedAlgorithms.Synchronous (Protocol)
open DistributedAlgorithms.Omission (Mask)
open DistributedAlgorithms.CausalClipping
open DistributedAlgorithms.CoordinationInformation
open scoped ENNReal

/-! ## One-Step Causal-Cone Decomposition -/

/-- One-step characterization of backwards causal-cone membership at horizon `t + 1`. -/
theorem inCone_succ_horizon_iff {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (t s : Nat) (v j : Fin n) :
    inCone edge mask (t + 1) v s j = true ↔
      (s = t + 1 ∧ j = v) ∨
      inCone edge mask t v s j = true ∨
      ∃ u : Fin n, edge u v = true ∧ mask t u v = true ∧ inCone edge mask t u s j = true := by
  constructor
  · intro h
    cases hf : Flow.of_inCone h with
    | refl => exact Or.inl ⟨rfl, rfl⟩
    | wait h' => exact Or.inr (Or.inl h'.to_inCone)
    | send h' he hm => exact Or.inr (Or.inr ⟨_, he, hm, h'.to_inCone⟩)
  · intro h
    rcases h with ⟨rfl, rfl⟩ | hwait | ⟨u, he, hm, hu⟩
    · exact inCone_target edge mask (t + 1) _
    · exact (Flow.wait (Flow.of_inCone hwait)).to_inCone
    · exact (Flow.send (Flow.of_inCone hu) he hm).to_inCone

/-- One-step characterization of time-`0` causal reachability at horizon `t + 1`. -/
theorem inCone_succ_horizon_zero_iff {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (t : Nat) (v j : Fin n) :
    inCone edge mask (t + 1) v 0 j = true ↔
      inCone edge mask t v 0 j = true ∨
      ∃ u : Fin n, edge u v = true ∧ mask t u v = true ∧ inCone edge mask t u 0 j = true := by
  rw [inCone_succ_horizon_iff]
  constructor
  · intro h
    rcases h with ⟨h0, _⟩ | hrest
    · omega
    · exact hrest
  · exact Or.inr

/-- One-step characterization of causal reachability from a distinct peer `j ≠ v`. -/
theorem inCone_succ_horizon_ne_iff {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (t s : Nat) {v j : Fin n} (hne : j ≠ v) :
    inCone edge mask (t + 1) v s j = true ↔
      inCone edge mask t v s j = true ∨
      ∃ u : Fin n, edge u v = true ∧ mask t u v = true ∧ inCone edge mask t u s j = true := by
  rw [inCone_succ_horizon_iff]
  constructor
  · intro h
    rcases h with ⟨_, hjv⟩ | hrest
    · exact False.elim (hne hjv)
    · exact hrest
  · exact Or.inr

/-! ## Modified Information Height and Modified Level -/

/-- Recursive modified information height with designated `root`:
* Height `0` is automatic.
* Height `1` requires both some initial `true` input and `(0, root)` in the causal cone.
* Height `h + 2` requires every distinct peer `peer ≠ node` to attain modified height
  `h + 1` at some time causally reaching `(time, node)`. -/
def HasModHeight {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) : Nat → Nat → Fin n → Prop
  | 0, _, _ => True
  | 1, time, node =>
      (∃ source : Fin n, inCone edge mask time node 0 source = true ∧ input source = true) ∧
      inCone edge mask time node 0 root = true
  | h + 2, time, node =>
      ∀ peer : Fin n, peer ≠ node →
        ∃ t : Nat, inCone edge mask time node t peer = true ∧
          HasModHeight edge input mask root (h + 1) t peer

/-- Computable Boolean evaluator for `HasModHeight`. -/
def hasModHeightBool {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) : Nat → Nat → Fin n → Bool
  | 0, _, _ => true
  | 1, time, node =>
      (List.finRange n).any (fun source =>
        inCone edge mask time node 0 source && input source) &&
      inCone edge mask time node 0 root
  | h + 2, time, node =>
      (List.finRange n).all (fun peer =>
        decide (peer = node) ||
        (List.range time).any (fun t =>
          inCone edge mask time node t peer &&
          hasModHeightBool edge input mask root (h + 1) t peer))

/-- `hasModHeightBool` agrees with `HasModHeight`. -/
theorem hasModHeightBool_eq_true {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (root : Fin n) :
    ∀ h time node,
      hasModHeightBool edge input mask root h time node = true ↔
        HasModHeight edge input mask root h time node := by
  intro h
  induction h with
  | zero =>
    intro time node
    simp [hasModHeightBool, HasModHeight]
  | succ k ih =>
    cases k with
    | zero =>
      intro time node
      simp only [hasModHeightBool, HasModHeight, Bool.and_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨⟨source, _, hcone, hin⟩, hroot⟩
        exact ⟨⟨source, hcone, hin⟩, hroot⟩
      · rintro ⟨⟨source, hcone, hin⟩, hroot⟩
        exact ⟨⟨source, List.mem_finRange source, hcone, hin⟩, hroot⟩
    | succ m =>
      intro time node
      simp only [hasModHeightBool, HasModHeight, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true]
      constructor
      · intro hall peer hne
        have hp := hall peer (List.mem_finRange peer)
        rcases hp with heq | ⟨t, _, hcone, hb⟩
        · simp at heq
          exact False.elim (hne heq)
        · exact ⟨t, hcone, (ih t peer).mp hb⟩
      · intro hall peer _
        by_cases hpeq : peer = node
        · exact Or.inl (decide_eq_true hpeq)
        · right
          rcases hall peer hpeq with ⟨t, hcone, hh⟩
          have hlt : t < time := inCone_lt_horizon_of_ne edge mask hpeq hcone
          exact ⟨t, List.mem_range.mpr hlt, hcone, (ih t peer).mpr hh⟩

/-- Every modified height implies the same unmodified information height. -/
theorem hasModHeight_to_hasHeight {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (root : Fin n) :
    ∀ h time node,
      HasModHeight edge input mask root h time node →
        HasHeight edge input mask h time node := by
  intro h
  induction h with
  | zero =>
    intro _ _ _
    trivial
  | succ k ih =>
    cases k with
    | zero =>
      intro _ _ hh
      exact hh.1
    | succ m =>
      intro time node hh peer hne
      rcases hh peer hne with ⟨t, hcone, hpeer⟩
      exact ⟨t, hcone, ih t peer hpeer⟩

/-- Attaining ordinary height `h + 1` implies attaining modified height `h`.
For `h = 1` at a nonroot, `root` itself serves as the height-`1` peer witness,
composed causally with `(0, root)`. -/
theorem hasModHeight_of_hasHeight_succ {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) :
    ∀ h time node,
      HasHeight edge input mask (h + 1) time node →
        HasModHeight edge input mask root h time node := by
  intro h
  induction h with
  | zero =>
    intro _ _ _
    trivial
  | succ k ih =>
    cases k with
    | zero =>
      intro time node hh
      refine ⟨hasHeight_pred hn edge input mask 1 time node hh, ?_⟩
      by_cases hroot : root = node
      · subst hroot
        exact inCone_self edge mask (Nat.zero_le time) root
      · rcases hh root hroot with ⟨t, hcone, _⟩
        exact inCone_trans edge mask (inCone_self edge mask (Nat.zero_le t) root) hcone
    | succ m =>
      intro time node hh peer hne
      rcases hh peer hne with ⟨t, hcone, hpeer⟩
      exact ⟨t, hcone, ih t peer hpeer⟩

/-- With at least two processes, every attained modified height at `time` is at most `time + 1`. -/
theorem hasModHeight_le_time_succ {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) {h time : Nat} {node : Fin n}
    (hh : HasModHeight edge input mask root h time node) :
    h ≤ time + 1 :=
  hasHeight_le_time_succ hn edge input mask h time node
    (hasModHeight_to_hasHeight edge input mask root h time node hh)

/-- Modified height `1` propagates forward along any causal-cone step. -/
theorem hasModHeight_one_of_inCone {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (root : Fin n)
    {t1 t2 : Nat} {u v : Fin n}
    (hcone : inCone edge mask t2 v t1 u = true)
    (h1 : HasModHeight edge input mask root 1 t1 u) :
    HasModHeight edge input mask root 1 t2 v := by
  rcases h1 with ⟨⟨source, hsrc, hin⟩, hroot⟩
  exact ⟨⟨source, inCone_trans edge mask hsrc hcone, hin⟩,
    inCone_trans edge mask hroot hcone⟩

/-- Attained modified height is monotone in time at a fixed process. -/
theorem hasModHeight_mono_time {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (root : Fin n)
    {h t1 t2 : Nat} {node : Fin n} (hle : t1 ≤ t2)
    (hh : HasModHeight edge input mask root h t1 node) :
    HasModHeight edge input mask root h t2 node := by
  cases h with
  | zero => trivial
  | succ k =>
    cases k with
    | zero =>
      exact hasModHeight_one_of_inCone edge input mask root
        (inCone_self edge mask hle node) hh
    | succ m =>
      intro peer hne
      rcases hh peer hne with ⟨s, hs, hpeer⟩
      exact ⟨s, inCone_trans edge mask hs (inCone_self edge mask hle node), hpeer⟩

/-- With at least two processes, attaining modified height `h + 1` implies attaining `h`. -/
theorem hasModHeight_pred {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) :
    ∀ h time node,
      HasModHeight edge input mask root (h + 1) time node →
        HasModHeight edge input mask root h time node := by
  intro h
  induction h with
  | zero =>
    intro _ _ _
    trivial
  | succ k ih =>
    cases k with
    | zero =>
      intro time node hh
      rcases exists_distinct_peer hn node with ⟨peer, hne⟩
      rcases hh peer hne with ⟨t, hcone, hpeer⟩
      exact hasModHeight_one_of_inCone edge input mask root hcone hpeer
    | succ m =>
      intro time node hh peer hne
      rcases hh peer hne with ⟨t, hcone, hpeer⟩
      exact ⟨t, hcone, ih t peer hpeer⟩

/-- With at least two processes, attained modified heights are downward closed. -/
theorem hasModHeight_mono_le {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) {h1 h2 time : Nat} {node : Fin n}
    (hle : h1 ≤ h2) (hh : HasModHeight edge input mask root h2 time node) :
    HasModHeight edge input mask root h1 time node := by
  induction h2 with
  | zero =>
    have hEq : h1 = 0 := by omega
    subst hEq
    exact hh
  | succ k ih =>
    by_cases hEq : h1 = k + 1
    · subst hEq
      exact hh
    · exact ih (by omega) (hasModHeight_pred hn edge input mask root k time node hh)

/-- Largest `k ≤ b` satisfying `p k = true`, defaulting to `0`. -/
private def maxTrueUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => if p (b + 1) then b + 1 else maxTrueUpTo p b

private theorem maxTrueUpTo_le (p : Nat → Bool) (b : Nat) : maxTrueUpTo p b ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    simp only [maxTrueUpTo]
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

private theorem maxTrueUpTo_spec (p : Nat → Bool) (h0 : p 0 = true) (b : Nat) :
    p (maxTrueUpTo p b) = true := by
  induction b with
  | zero => exact h0
  | succ b ih =>
    simp only [maxTrueUpTo]
    split
    · assumption
    · exact ih

private theorem le_maxTrueUpTo (p : Nat → Bool) {b k : Nat} (hk : k ≤ b) (hp : p k = true) :
    k ≤ maxTrueUpTo p b := by
  induction b with
  | zero =>
    have hEq : k = 0 := by omega
    rw [hEq]
    exact le_rfl
  | succ b ih =>
    simp only [maxTrueUpTo]
    split
    · exact hk
    · rename_i hnot
      have hne : k ≠ b + 1 := by
        intro hEq
        rw [hEq] at hp
        exact hnot hp
      exact ih (by omega)

/-- The modified information level of `(time, node)` with designated `root`,
defined by finite search over the tight range `0, ..., time + 1`. -/
def modLevel {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n) : Nat :=
  maxTrueUpTo (fun h => hasModHeightBool edge input mask root h time node) (time + 1)

/-- The modified level at `time` is at most `time + 1`. -/
theorem modLevel_le_time_succ {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n) :
    modLevel edge input mask root time node ≤ time + 1 :=
  maxTrueUpTo_le _ (time + 1)

/-- Every process attains its own modified level. -/
theorem hasModHeight_modLevel {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n) :
    HasModHeight edge input mask root (modLevel edge input mask root time node) time node :=
  (hasModHeightBool_eq_true edge input mask root _ time node).mp
    (maxTrueUpTo_spec (fun h => hasModHeightBool edge input mask root h time node) rfl (time + 1))

/-- With at least two processes, every attained modified height is at most `modLevel`. -/
theorem le_modLevel {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) {h time : Nat} {node : Fin n}
    (hh : HasModHeight edge input mask root h time node) :
    h ≤ modLevel edge input mask root time node :=
  le_maxTrueUpTo (fun k => hasModHeightBool edge input mask root k time node)
    (hasModHeight_le_time_succ hn edge input mask root hh)
    ((hasModHeightBool_eq_true edge input mask root h time node).mpr hh)

/-- With at least two processes, attaining modified height `h` is equivalent to
`h ≤ modLevel`. -/
theorem hasModHeight_iff_le_modLevel {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (h time : Nat) (node : Fin n) :
    HasModHeight edge input mask root h time node ↔
      h ≤ modLevel edge input mask root time node :=
  ⟨le_modLevel hn edge input mask root,
   fun hle => hasModHeight_mono_le hn edge input mask root hle
     (hasModHeight_modLevel edge input mask root time node)⟩

/-- Failing to attain modified height `h` implies strictly smaller `modLevel`. -/
theorem modLevel_lt_of_not_hasModHeight {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) {h time : Nat} {node : Fin n}
    (hnot : ¬ HasModHeight edge input mask root h time node) :
    modLevel edge input mask root time node < h := by
  by_contra hge
  have hle : h ≤ modLevel edge input mask root time node := by omega
  exact hnot ((hasModHeight_iff_le_modLevel hn edge input mask root h time node).mpr hle)

/-- `modLevel` is monotone in time at a fixed process. -/
theorem modLevel_mono_time {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) {t1 t2 : Nat} (hle : t1 ≤ t2) (node : Fin n) :
    modLevel edge input mask root t1 node ≤ modLevel edge input mask root t2 node :=
  le_modLevel hn edge input mask root
    (hasModHeight_mono_time edge input mask root hle
      (hasModHeight_modLevel edge input mask root t1 node))

/-- Without a `true` initial input in the causal cone, `modLevel` is `0`. -/
theorem modLevel_eq_zero_of_no_signal {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n)
    (hno : ∀ source : Fin n, inCone edge mask time node 0 source = true → input source = false) :
    modLevel edge input mask root time node = 0 := by
  have hnot : ¬ HasModHeight edge input mask root 1 time node := by
    rintro ⟨⟨source, hsrc, hin⟩, _⟩
    have hf := hno source hsrc
    rw [hf] at hin
    exact Bool.false_ne_true hin
  have hlt := modLevel_lt_of_not_hasModHeight hn edge input mask root hnot
  omega

/-- Before causal delivery from `(0, root)`, `modLevel` is `0`. -/
theorem modLevel_eq_zero_of_no_root {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n)
    (hno : inCone edge mask time node 0 root = false) :
    modLevel edge input mask root time node = 0 := by
  have hnot : ¬ HasModHeight edge input mask root 1 time node := by
    rintro ⟨_, hroot⟩
    rw [hno] at hroot
    exact Bool.false_ne_true hroot
  have hlt := modLevel_lt_of_not_hasModHeight hn edge input mask root hnot
  omega

/-! ## Comparison with Information Level and Unit Spread -/

/-- Modified level never exceeds the unmodified information level. -/
theorem modLevel_le_informationLevel {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n) :
    modLevel edge input mask root time node ≤
      informationLevel edge input mask time node :=
  le_informationLevel hn edge input mask
    (hasModHeight_to_hasHeight edge input mask root _ time node
      (hasModHeight_modLevel edge input mask root time node))

/-- Unmodified information level exceeds modified level by at most `1`. -/
theorem informationLevel_le_modLevel_succ {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n) :
    informationLevel edge input mask time node ≤
      modLevel edge input mask root time node + 1 := by
  cases hL : informationLevel edge input mask time node with
  | zero => omega
  | succ k =>
    have hh : HasHeight edge input mask (k + 1) time node := by
      rw [← hL]
      exact hasHeight_informationLevel edge input mask time node
    have hm : HasModHeight edge input mask root k time node :=
      hasModHeight_of_hasHeight_succ hn edge input mask root k time node hh
    have hle : k ≤ modLevel edge input mask root time node :=
      le_modLevel hn edge input mask root hm
    omega

/-- Combined comparison: `modLevel ≤ informationLevel ≤ modLevel + 1`. -/
theorem modLevel_sandwich {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n) :
    modLevel edge input mask root time node ≤
        informationLevel edge input mask time node ∧
      informationLevel edge input mask time node ≤
        modLevel edge input mask root time node + 1 :=
  ⟨modLevel_le_informationLevel hn edge input mask root time node,
   informationLevel_le_modLevel_succ hn edge input mask root time node⟩

/-- Spread of modified levels across all processes at any fixed time is at most `1`. -/
theorem modLevel_spread_le_one {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (v w : Fin n) :
    modLevel edge input mask root time v ≤
      modLevel edge input mask root time w + 1 := by
  by_cases hvw : v = w
  · subst hvw
    omega
  · cases hL : modLevel edge input mask root time v with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m =>
        have hv : HasModHeight edge input mask root (m + 2) time v := by
          rw [← hL]
          exact hasModHeight_modLevel edge input mask root time v
        rcases hv w (Ne.symm hvw) with ⟨t, hcone, hw⟩
        have htle : t ≤ time := inCone_le_horizon edge mask time v t w hcone
        have hw_time : HasModHeight edge input mask root (m + 1) time w :=
          hasModHeight_mono_time edge input mask root htle hw
        have hle : m + 1 ≤ modLevel edge input mask root time w :=
          le_modLevel hn edge input mask root hw_time
        omega

/-! ## Extremizers of Modified Level Across Processes -/

private def argminAux {n : Nat} (f : Fin n → Nat) : (k : Nat) → k < n → Fin n
  | 0, h => ⟨0, h⟩
  | k + 1, h =>
      if f ⟨k + 1, h⟩ < f (argminAux f k (by omega)) then
        ⟨k + 1, h⟩
      else
        argminAux f k (by omega)

private theorem argminAux_le {n : Nat} (f : Fin n → Nat) :
    ∀ (k : Nat) (hk : k < n) (w : Fin n), w.val ≤ k →
      f (argminAux f k hk) ≤ f w := by
  intro k
  induction k with
  | zero =>
    intro hk w hw
    have hEq : w = ⟨0, hk⟩ := Fin.ext (by show w.val = 0; omega)
    rw [hEq]
    exact le_rfl
  | succ k ih =>
    intro hk w hw
    simp only [argminAux]
    split
    · rename_i hlt
      by_cases hwk : w.val ≤ k
      · exact Nat.le_trans (Nat.le_of_lt hlt) (ih (by omega) w hwk)
      · have hEq : w = ⟨k + 1, hk⟩ := Fin.ext (by show w.val = k + 1; omega)
        rw [hEq]
    · rename_i hnot
      by_cases hwk : w.val ≤ k
      · exact ih (by omega) w hwk
      · have hEq : w = ⟨k + 1, hk⟩ := Fin.ext (by show w.val = k + 1; omega)
        rw [hEq]
        omega

private def argmaxAux {n : Nat} (f : Fin n → Nat) : (k : Nat) → k < n → Fin n
  | 0, h => ⟨0, h⟩
  | k + 1, h =>
      if f (argmaxAux f k (by omega)) < f ⟨k + 1, h⟩ then
        ⟨k + 1, h⟩
      else
        argmaxAux f k (by omega)

private theorem le_argmaxAux {n : Nat} (f : Fin n → Nat) :
    ∀ (k : Nat) (hk : k < n) (w : Fin n), w.val ≤ k →
      f w ≤ f (argmaxAux f k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk w hw
    have hEq : w = ⟨0, hk⟩ := Fin.ext (by show w.val = 0; omega)
    rw [hEq]
    exact le_rfl
  | succ k ih =>
    intro hk w hw
    simp only [argmaxAux]
    split
    · rename_i hlt
      by_cases hwk : w.val ≤ k
      · exact Nat.le_trans (ih (by omega) w hwk) (Nat.le_of_lt hlt)
      · have hEq : w = ⟨k + 1, hk⟩ := Fin.ext (by show w.val = k + 1; omega)
        rw [hEq]
    · rename_i hnot
      by_cases hwk : w.val ≤ k
      · exact ih (by omega) w hwk
      · have hEq : w = ⟨k + 1, hk⟩ := Fin.ext (by show w.val = k + 1; omega)
        rw [hEq]
        omega

/-- A process attaining the minimum modified level at `horizon`. -/
def minModNode {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) (hn : 0 < n) : Fin n :=
  argminAux (fun v => modLevel edge input mask root horizon v) (n - 1) (by omega)

/-- A process attaining the maximum modified level at `horizon`. -/
def maxModNode {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) (hn : 0 < n) : Fin n :=
  argmaxAux (fun v => modLevel edge input mask root horizon v) (n - 1) (by omega)

/-- The minimum modified level across all processes at `horizon`. -/
def minModLevel {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) (hn : 0 < n) : Nat :=
  modLevel edge input mask root horizon (minModNode edge input mask root horizon hn)

/-- The maximum modified level across all processes at `horizon`. -/
def maxModLevel {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) (hn : 0 < n) : Nat :=
  modLevel edge input mask root horizon (maxModNode edge input mask root horizon hn)

theorem minModLevel_le {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) (hn : 0 < n) (w : Fin n) :
    minModLevel edge input mask root horizon hn ≤
      modLevel edge input mask root horizon w := by
  have hw : w.val ≤ n - 1 := by
    have := w.isLt
    omega
  exact argminAux_le (fun v => modLevel edge input mask root horizon v) (n - 1) (by omega) w hw

theorem le_maxModLevel {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) (hn : 0 < n) (w : Fin n) :
    modLevel edge input mask root horizon w ≤
      maxModLevel edge input mask root horizon hn := by
  have hw : w.val ≤ n - 1 := by
    have := w.isLt
    omega
  exact le_argmaxAux (fun v => modLevel edge input mask root horizon v) (n - 1) (by omega) w hw

theorem minModLevel_le_maxModLevel {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (root : Fin n) (horizon : Nat) (hn : 0 < n) :
    minModLevel edge input mask root horizon hn ≤
      maxModLevel edge input mask root horizon hn :=
  minModLevel_le edge input mask root horizon hn (maxModNode edge input mask root horizon hn)

theorem maxModLevel_le_minModLevel_succ {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) :
    maxModLevel edge input mask root horizon (by omega) ≤
      minModLevel edge input mask root horizon (by omega) + 1 :=
  modLevel_spread_le_one hn edge input mask root horizon
    (maxModNode edge input mask root horizon (by omega))
    (minModNode edge input mask root horizon (by omega))

theorem minModLevel_le_minInformationLevel {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) :
    minModLevel edge input mask root horizon (by omega) ≤
      minInformationLevel edge input mask horizon (by omega) :=
  Nat.le_trans
    (minModLevel_le edge input mask root horizon (by omega)
      (minInformationNode edge input mask horizon (by omega)))
    (modLevel_le_informationLevel hn edge input mask root horizon
      (minInformationNode edge input mask horizon (by omega)))

theorem minInformationLevel_le_minModLevel_succ {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (horizon : Nat) :
    minInformationLevel edge input mask horizon (by omega) ≤
      minModLevel edge input mask root horizon (by omega) + 1 :=
  Nat.le_trans
    (minInformationLevel_le edge input mask horizon (by omega)
      (minModNode edge input mask root horizon (by omega)))
    (informationLevel_le_modLevel_succ hn edge input mask root horizon
      (minModNode edge input mask root horizon (by omega)))

/-! ## Local Message-Passing Protocol Implementation -/

/-- Local state of each process in the signal-and-private-root-threshold protocol:
* `key`: the private positive key from `root`, initially `some k` only at `root` and `none`
  at every nonroot.
* `hasSignal`: whether a `true` initial input has causally reached this process.
* `height`: the process's current locally computed modified height.
* `table`: per-process maximum attained modified height learned so far. -/
structure LocalState (n : Nat) where
  key : Option Nat
  hasSignal : Bool
  height : Nat
  table : Fin n → Nat

/-- Keep the first available key. -/
def mergeKey (a b : Option Nat) : Option Nat :=
  match a with
  | some k => some k
  | none => b

/-- Extract the optional key carried by a delivered message. -/
def msgKey {n : Nat} : Option (LocalState n) → Option Nat
  | none => none
  | some msg => msg.key

/-- Propagate the private key from own state and actual delivered inbox slots. -/
def inboxKey {n : Nat} (cur : Option Nat) (inbox : Fin n → Option (LocalState n)) : Option Nat :=
  (List.finRange n).foldl (fun acc u => mergeKey acc (msgKey (inbox u))) cur

/-- Extract the true-signal bit carried by a delivered message. -/
def msgSignal {n : Nat} : Option (LocalState n) → Bool
  | none => false
  | some msg => msg.hasSignal

/-- Propagate the true-signal bit from own state and actual delivered inbox slots. -/
def inboxSignal {n : Nat} (cur : Bool) (inbox : Fin n → Option (LocalState n)) : Bool :=
  cur || (List.finRange n).any (fun u => msgSignal (inbox u))

/-- Extract the height table entry for process `j` from a delivered message. -/
def msgEntry {n : Nat} (j : Fin n) : Option (LocalState n) → Nat
  | none => 0
  | some msg => msg.table j

/-- Pointwise maximum of own height table and all received height tables. -/
def mergeTable {n : Nat} (cur : Fin n → Nat)
    (inbox : Fin n → Option (LocalState n)) (j : Fin n) : Nat :=
  (List.finRange n).foldl (fun acc u => max acc (msgEntry j (inbox u))) (cur j)

/-- Minimum evidence held by `v` across all distinct peers `j ≠ v`. -/
def minPeerEvidence {n : Nat} (v : Fin n) (tab : Fin n → Nat) : Nat :=
  (((List.finRange n).filter (fun j => decide (j ≠ v))).map tab).min?.getD 0

/-- Exact lower-bound specification of `minPeerEvidence` for `n ≥ 2`. -/
theorem le_minPeerEvidence_iff {n : Nat} (hn : 2 ≤ n) (v : Fin n)
    (tab : Fin n → Nat) (b : Nat) :
    b ≤ minPeerEvidence v tab ↔ ∀ j : Fin n, j ≠ v → b ≤ tab j := by
  let xs := ((List.finRange n).filter (fun j => decide (j ≠ v))).map tab
  have mem (j : Fin n) (hj : j ≠ v) : tab j ∈ xs :=
    List.mem_map.mpr ⟨j, by simp [hj], rfl⟩
  obtain ⟨j0, hj0⟩ := exists_distinct_peer hn v
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem (mem j0 hj0))
  change b ≤ xs.min?.getD 0 ↔ _
  rw [hm]
  change b ≤ m ↔ _
  rw [List.le_min?_iff hm]
  constructor
  · exact fun hle j hj => hle _ (mem j hj)
  · intro hle x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hle j (by simpa using hj)

private theorem foldl_mergeKey_eq_none_iff {α : Type} (xs : List α) (f : α → Option Nat) :
    ∀ init : Option Nat,
      xs.foldl (fun acc u => mergeKey acc (f u)) init = none ↔
        init = none ∧ ∀ u ∈ xs, f u = none := by
  induction xs with
  | nil =>
    intro init
    simp
  | cons a xs ih =>
    intro init
    rw [List.foldl_cons, ih]
    cases init with
    | some k =>
      simp [mergeKey]
    | none =>
      cases ha : f a <;> simp [mergeKey, ha]

private theorem foldl_mergeKey_inv {α : Type} (xs : List α) (f : α → Option Nat) (k : Nat) :
    ∀ init : Option Nat,
      (init = none ∨ init = some k) →
      (∀ u ∈ xs, f u = none ∨ f u = some k) →
      (xs.foldl (fun acc u => mergeKey acc (f u)) init = none ∨
        xs.foldl (fun acc u => mergeKey acc (f u)) init = some k) := by
  induction xs with
  | nil =>
    intro init hinit _
    exact hinit
  | cons a xs ih =>
    intro init hinit hall
    apply ih
    · rcases hinit with rfl | rfl
      · simpa [mergeKey] using hall a (by simp)
      · exact Or.inr rfl
    · intro u hu
      exact hall u (by simp [hu])

private theorem foldl_mergeKey_eq_some_iff {α : Type} (xs : List α) (f : α → Option Nat)
    (k : Nat) (init : Option Nat)
    (hinit : init = none ∨ init = some k)
    (hall : ∀ u ∈ xs, f u = none ∨ f u = some k) :
    xs.foldl (fun acc u => mergeKey acc (f u)) init = some k ↔
      init = some k ∨ ∃ u ∈ xs, f u = some k := by
  have hinv := foldl_mergeKey_inv xs f k init hinit hall
  have hnone := foldl_mergeKey_eq_none_iff xs f init
  constructor
  · intro hsome
    by_contra hnot
    have hi : init = none := by
      rcases hinit with h | h
      · exact h
      · exact False.elim (hnot (Or.inl h))
    have hf : ∀ u ∈ xs, f u = none := by
      intro u hu
      rcases hall u hu with h | h
      · exact h
      · exact False.elim (hnot (Or.inr ⟨u, hu, h⟩))
    have hres : xs.foldl (fun acc u => mergeKey acc (f u)) init = none :=
      hnone.mpr ⟨hi, hf⟩
    rw [hres] at hsome
    cases hsome
  · intro hor
    rcases hinv with hres | hres
    · rcases hnone.mp hres with ⟨hi, hf⟩
      rcases hor with h | ⟨u, hu, h⟩
      · rw [hi] at h
        cases h
      · rw [hf u hu] at h
        cases h
    · exact hres

private theorem le_foldl_max_iff {α : Type} (xs : List α) (f : α → Nat) (h : Nat) :
    ∀ init : Nat,
      h ≤ xs.foldl (fun acc u => max acc (f u)) init ↔
        h ≤ init ∨ ∃ u ∈ xs, h ≤ f u := by
  induction xs with
  | nil =>
    intro init
    simp
  | cons a xs ih =>
    intro init
    rw [List.foldl_cons, ih (max init (f a))]
    constructor
    · intro hor
      rcases hor with hmax | ⟨u, hu, hfu⟩
      · by_cases hle : init ≤ f a
        · rw [max_eq_right hle] at hmax
          exact Or.inr ⟨a, by simp, hmax⟩
        · rw [max_eq_left (by omega)] at hmax
          exact Or.inl hmax
      · exact Or.inr ⟨u, by simp [hu], hfu⟩
    · intro hor
      rcases hor with hi | ⟨u, hu, hfu⟩
      · exact Or.inl (Nat.le_trans hi (Nat.le_max_left init (f a)))
      · rw [List.mem_cons] at hu
        rcases hu with rfl | hmem
        · exact Or.inl (Nat.le_trans hfu (Nat.le_max_right init (f u)))
        · exact Or.inr ⟨u, hmem, hfu⟩

/-- The actual local message-passing protocol on directed graph `edge`, designated `root`,
and root-private key `k`. Only `root` starts with `some k`; nonroots start with `none`. -/
def thresholdProtocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat) :
    Protocol n Bool (LocalState n) (LocalState n) where
  edge := edge
  init := fun v b =>
    let hasKey := decide (v = root)
    let h0 := if hasKey && b then 1 else 0
    { key := if v = root then some k else none
      hasSignal := b
      height := h0
      table := fun j => if j = v then h0 else 0 }
  send := fun _ s _ => some s
  update := fun v s inbox =>
    let newKey := inboxKey s.key inbox
    let newSignal := inboxSignal s.hasSignal inbox
    let merged := mergeTable s.table inbox
    let base := if newKey.isSome && newSignal then 1 else 0
    let minPeer := minPeerEvidence v merged
    let peerBoost := if 0 < minPeer then minPeer + 1 else 0
    let newHeight := max base peerBoost
    { key := newKey
      hasSignal := newSignal
      height := newHeight
      table := fun j => if j = v then newHeight else merged j }

/-- State of process `v` after `t` rounds of `Omission.run (thresholdProtocol edge root k)`. -/
abbrev execState {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat)
    (input : Fin n → Bool) (mask : Mask n) (t : Nat) (v : Fin n) : LocalState n :=
  Omission.run (thresholdProtocol edge root k) input mask t v

/-- Exact characterization of delivered messages in `thresholdProtocol`. -/
theorem delivery_thresholdProtocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (mask : Mask n) (t : Nat) (s : Fin n → LocalState n) (u v : Fin n) :
    Omission.delivery (thresholdProtocol edge root k) mask t s u v =
      if edge u v && mask t u v then some (s u) else none := by
  cases he : edge u v <;> cases hm : mask t u v <;>
    simp [Omission.delivery, Synchronous.delivery, thresholdProtocol, he, hm]

/-- Own slot in the height table always equals the locally stored height. -/
theorem execState_own_table {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat)
    (input : Fin n → Bool) (mask : Mask n) (t : Nat) (v : Fin n) :
    (execState edge root k input mask t v).table v =
      (execState edge root k input mask t v).height := by
  cases t <;> simp [execState, Omission.run, Omission.round, thresholdProtocol]

/-- Key propagation and secrecy invariant: a process holds `some k` iff `(0, root)` lies
in its causal cone, and holds `none` otherwise. -/
theorem execState_key {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat)
    (input : Fin n → Bool) (mask : Mask n) (t : Nat) (v : Fin n) :
    (execState edge root k input mask t v).key =
      if inCone edge mask t v 0 root then some k else none := by
  induction t generalizing v with
  | zero =>
    by_cases h : v = root
    · subst h
      simp [execState, Omission.run, thresholdProtocol, inCone_horizon]
    · have hne : root ≠ v := Ne.symm h
      simp [execState, Omission.run, thresholdProtocol, inCone_horizon, h, hne]
  | succ t ih =>
    let st := execState edge root k input mask t
    let box := fun u => Omission.delivery (thresholdProtocol edge root k) mask t st u v
    have hinit : (st v).key = none ∨ (st v).key = some k := by
      rw [ih v]
      cases inCone edge mask t v 0 root <;> simp
    have hall : ∀ u ∈ List.finRange n,
        msgKey (box u) = none ∨ msgKey (box u) = some k := by
      intro u _
      simp only [box, delivery_thresholdProtocol]
      cases he : edge u v <;> cases hm : mask t u v <;> simp [msgKey]
      rw [ih u]
      cases inCone edge mask t u 0 root <;> simp
    have hinv := foldl_mergeKey_inv (List.finRange n) (fun u => msgKey (box u)) k (st v).key hinit hall
    have hsome := foldl_mergeKey_eq_some_iff (List.finRange n) (fun u => msgKey (box u)) k (st v).key hinit hall
    have hstep : (execState edge root k input mask (t + 1) v).key =
        (List.finRange n).foldl (fun acc u => mergeKey acc (msgKey (box u))) (st v).key := rfl
    have hsome_iff : (execState edge root k input mask (t + 1) v).key = some k ↔
        inCone edge mask (t + 1) v 0 root = true := by
      rw [hstep, hsome, inCone_succ_horizon_zero_iff]
      have hcur : (st v).key = some k ↔ inCone edge mask t v 0 root = true := by
        rw [ih v]
        cases inCone edge mask t v 0 root <;> simp
      have hmsg : ∀ u : Fin n,
          msgKey (box u) = some k ↔
            edge u v = true ∧ mask t u v = true ∧ inCone edge mask t u 0 root = true := by
        intro u
        simp only [box, delivery_thresholdProtocol]
        cases he : edge u v <;> cases hm : mask t u v <;> simp [msgKey]
        rw [ih u]
        cases inCone edge mask t u 0 root <;> simp
      constructor
      · intro hor
        rcases hor with hv | ⟨u, _, hu⟩
        · exact Or.inl (hcur.mp hv)
        · exact Or.inr ⟨u, (hmsg u).mp hu⟩
      · intro hor
        rcases hor with hv | ⟨u, he, hm, hu⟩
        · exact Or.inl (hcur.mpr hv)
        · exact Or.inr ⟨u, List.mem_finRange u, (hmsg u).mpr ⟨he, hm, hu⟩⟩
    cases hc : inCone edge mask (t + 1) v 0 root with
    | true =>
      simpa [hc] using hsome_iff.mpr hc
    | false =>
      have hnone : (execState edge root k input mask (t + 1) v).key = none := by
        rw [hstep] at hsome_iff ⊢
        rcases hinv with hnone | hsk
        · exact hnone
        · have htrue := hsome_iff.mp hsk
          rw [hc] at htrue
          cases htrue
      simpa [hc] using hnone

/-- Non-exposure before delivery: no process holds the key until causally reached from
`(0, root)`. -/
theorem key_none_before_root_delivery {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (k : Nat) (input : Fin n → Bool) (mask : Mask n)
    (t : Nat) (v : Fin n) (hno : inCone edge mask t v 0 root = false) :
    (execState edge root k input mask t v).key = none := by
  rw [execState_key, hno]
  rfl

/-- At time `0`, no nonroot holds the key. -/
theorem key_none_at_zero_nonroot {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (k : Nat) (input : Fin n → Bool) (mask : Mask n)
    {v : Fin n} (hne : v ≠ root) :
    (execState edge root k input mask 0 v).key = none :=
  key_none_before_root_delivery edge root k input mask 0 v (by
    rw [inCone_horizon]
    exact decide_eq_false (Ne.symm hne))

/-- True-signal propagation invariant: `hasSignal` is `true` iff some initial `true` input
lies in the process's causal cone. -/
theorem execState_signal {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat)
    (input : Fin n → Bool) (mask : Mask n) (t : Nat) (v : Fin n) :
    (execState edge root k input mask t v).hasSignal = true ↔
      ∃ source : Fin n, inCone edge mask t v 0 source = true ∧ input source = true := by
  induction t generalizing v with
  | zero =>
    constructor
    · intro h
      exact ⟨v, inCone_target edge mask 0 v, h⟩
    · rintro ⟨source, hcone, hin⟩
      rw [inCone_horizon] at hcone
      simp at hcone
      subst hcone
      exact hin
  | succ t ih =>
    let st := execState edge root k input mask t
    let box := fun u => Omission.delivery (thresholdProtocol edge root k) mask t st u v
    have hstep : (execState edge root k input mask (t + 1) v).hasSignal =
        inboxSignal (st v).hasSignal box := rfl
    have hmsg : ∀ u : Fin n,
        msgSignal (box u) = true ↔
          edge u v = true ∧ mask t u v = true ∧ (st u).hasSignal = true := by
      intro u
      simp only [box, delivery_thresholdProtocol]
      cases he : edge u v <;> cases hm : mask t u v <;> simp [msgSignal]
    rw [hstep]
    simp only [inboxSignal, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, hmsg]
    constructor
    · intro hor
      rcases hor with hv | ⟨u, he, hm, hu⟩
      · rcases (ih v).mp hv with ⟨source, hsrc, hin⟩
        exact ⟨source, (inCone_succ_horizon_zero_iff edge mask t v source).mpr (Or.inl hsrc), hin⟩
      · rcases (ih u).mp hu with ⟨source, hsrc, hin⟩
        exact ⟨source,
          (inCone_succ_horizon_zero_iff edge mask t v source).mpr (Or.inr ⟨u, he, hm, hsrc⟩), hin⟩
    · rintro ⟨source, hsrc, hin⟩
      rcases (inCone_succ_horizon_zero_iff edge mask t v source).mp hsrc with
        hv | ⟨u, he, hm, hu⟩
      · exact Or.inl ((ih v).mpr ⟨source, hv, hin⟩)
      · exact Or.inr ⟨u, he, hm, (ih u).mpr ⟨source, hu, hin⟩⟩

/-- Exact inductive table characterization: at every round `t`, node `v`, slot `j`, and
height `h`, `h ≤ table j` iff `h = 0` or some point `(s, j)` in the causal cone of `(t, v)`
attained modified height `h`. -/
theorem execState_table_iff {n : Nat} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (k : Nat) (input : Fin n → Bool) (mask : Mask n) :
    ∀ (t : Nat) (v j : Fin n) (h : Nat),
      h ≤ (execState edge root k input mask t v).table j ↔
        (h = 0 ∨ ∃ s : Nat, inCone edge mask t v s j = true ∧
          HasModHeight edge input mask root h s j) := by
  intro t
  induction t with
  | zero =>
    intro v j h
    by_cases hjv : j = v
    · subst hjv
      have htab0 : (execState edge root k input mask 0 j).table j =
          if decide (j = root) && input j then 1 else 0 := by
        simp [execState, Omission.run, thresholdProtocol]
      rw [htab0]
      cases h with
      | zero =>
        simp
      | succ m =>
        cases m with
        | zero =>
          constructor
          · intro hle
            right
            have hrb : j = root ∧ input j = true := by
              by_cases hjr : j = root
              · subst root
                cases hin : input j <;> simp [hin] at hle ⊢
              · simp [hjr] at hle
            refine ⟨0, inCone_target edge mask 0 j, ?_⟩
            refine ⟨⟨j, inCone_target edge mask 0 j, hrb.2⟩, ?_⟩
            rw [hrb.1]
            exact inCone_target edge mask 0 root
          · intro hor
            rcases hor with h0 | ⟨s, hcone, ⟨source, hsrc, hin⟩, hroot⟩
            · omega
            · have hs0 : s = 0 := by
                have := inCone_le_horizon edge mask 0 j s j hcone
                omega
              subst hs0
              rw [inCone_horizon] at hsrc hroot
              simp at hsrc hroot
              have hjr : j = root := hroot.symm
              have hjin : input j = true := hsrc ▸ hin
              have hrin : input root = true := hjr ▸ hjin
              have hboth : (decide (j = root) && input j) = true := by simp [hjr, hrin]
              simp only [hboth, ↓reduceIte, le_refl]
        | succ p =>
          constructor
          · intro hle
            split at hle <;> omega
          · intro hor
            rcases hor with h0 | ⟨s, hcone, hh⟩
            · omega
            · have hs0 : s = 0 := by
                have := inCone_le_horizon edge mask 0 j s j hcone
                omega
              subst hs0
              have hbound := hasModHeight_le_time_succ hn edge input mask root hh
              omega
    · have htab0 : (execState edge root k input mask 0 v).table j = 0 := by
        simp [execState, Omission.run, thresholdProtocol, hjv]
      rw [htab0]
      constructor
      · intro hle
        left
        omega
      · intro hor
        rcases hor with rfl | ⟨s, hcone, _⟩
        · exact le_rfl
        · have hlt := inCone_lt_horizon_of_ne edge mask hjv hcone
          omega
  | succ t ih =>
    intro v j h
    let st := execState edge root k input mask t
    let box := fun u => Omission.delivery (thresholdProtocol edge root k) mask t st u v
    let merged := mergeTable (st v).table box
    have hmerged : ∀ j' : Fin n, j' ≠ v → ∀ h' : Nat,
        h' ≤ merged j' ↔
          (h' = 0 ∨ ∃ s : Nat, inCone edge mask (t + 1) v s j' = true ∧
            HasModHeight edge input mask root h' s j') := by
      intro j' hj'v h'
      cases h' with
      | zero =>
        simp
      | succ r =>
        have hfold := le_foldl_max_iff (List.finRange n)
          (fun u => msgEntry j' (box u)) (r + 1) ((st v).table j')
        change r + 1 ≤ (List.finRange n).foldl _ _ ↔ _
        rw [hfold]
        have hentry : ∀ u : Fin n,
            r + 1 ≤ msgEntry j' (box u) ↔
              edge u v = true ∧ mask t u v = true ∧ r + 1 ≤ (st u).table j' := by
          intro u
          simp only [box, delivery_thresholdProtocol]
          cases he : edge u v <;> cases hm : mask t u v <;> simp [msgEntry]
        constructor
        · intro hor
          right
          rcases hor with hv_le | ⟨u, _, hu_le⟩
          · rcases (ih v j' (r + 1)).mp hv_le with h0 | ⟨s, hcone, hh⟩
            · omega
            · exact ⟨s, (inCone_succ_horizon_ne_iff edge mask t s hj'v).mpr (Or.inl hcone), hh⟩
          · rcases (hentry u).mp hu_le with ⟨he, hm, htab⟩
            rcases (ih u j' (r + 1)).mp htab with h0 | ⟨s, hcone, hh⟩
            · omega
            · exact ⟨s, (inCone_succ_horizon_ne_iff edge mask t s hj'v).mpr
                (Or.inr ⟨u, he, hm, hcone⟩), hh⟩
        · intro hor
          rcases hor with h0 | ⟨s, hcone, hh⟩
          · omega
          · rcases (inCone_succ_horizon_ne_iff edge mask t s hj'v).mp hcone with
              hwait | ⟨u, he, hm, hu⟩
            · exact Or.inl ((ih v j' (r + 1)).mpr (Or.inr ⟨s, hwait, hh⟩))
            · refine Or.inr ⟨u, List.mem_finRange u, (hentry u).mpr ⟨he, hm, ?_⟩⟩
              exact (ih u j' (r + 1)).mpr (Or.inr ⟨s, hu, hh⟩)
    by_cases hjv : j = v
    · subst hjv
      let newKey := inboxKey (st j).key box
      let newSignal := inboxSignal (st j).hasSignal box
      let base := if newKey.isSome && newSignal then 1 else 0
      let minPeer := minPeerEvidence j merged
      let peerBoost := if 0 < minPeer then minPeer + 1 else 0
      let newHeight := max base peerBoost
      have htab_self : (execState edge root k input mask (t + 1) j).table j = newHeight := by
        change (if j = j then newHeight else merged j) = newHeight
        simp
      rw [htab_self]
      have hrhs_iff :
          (h = 0 ∨ ∃ s : Nat, inCone edge mask (t + 1) j s j = true ∧
            HasModHeight edge input mask root h s j) ↔
          HasModHeight edge input mask root h (t + 1) j := by
        constructor
        · intro hor
          rcases hor with rfl | ⟨s, hcone, hh⟩
          · trivial
          · exact hasModHeight_mono_time edge input mask root
              (inCone_le_horizon edge mask (t + 1) j s j hcone) hh
        · intro hh
          exact Or.inr ⟨t + 1, inCone_target edge mask (t + 1) j, hh⟩
      rw [hrhs_iff]
      have hbase : 1 ≤ base ↔ HasModHeight edge input mask root 1 (t + 1) j := by
        have hkey : newKey = if inCone edge mask (t + 1) j 0 root then some k else none :=
          execState_key edge root k input mask (t + 1) j
        have hsig : newSignal = true ↔
            ∃ source : Fin n, inCone edge mask (t + 1) j 0 source = true ∧ input source = true :=
          execState_signal edge root k input mask (t + 1) j
        have hbase_iff : 1 ≤ base ↔ newKey.isSome = true ∧ newSignal = true := by
          dsimp [base]
          cases newKey.isSome <;> cases newSignal <;> simp
        have hkey_iff : newKey.isSome = true ↔ inCone edge mask (t + 1) j 0 root = true := by
          rw [hkey]
          cases inCone edge mask (t + 1) j 0 root <;> simp
        rw [hbase_iff, hkey_iff, hsig]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      cases h with
      | zero =>
        simp [HasModHeight]
      | succ m =>
        cases m with
        | zero =>
          constructor
          · intro hle
            by_cases hbp : base ≤ peerBoost
            · have hp : 1 ≤ peerBoost := by
                change 1 ≤ max base peerBoost at hle
                rwa [max_eq_right hbp] at hle
              have hmin : 1 ≤ minPeer := by
                dsimp [peerBoost] at hp
                split at hp <;> omega
              rcases exists_distinct_peer hn j with ⟨peer, hne⟩
              have hpeer_le : 1 ≤ merged peer :=
                (le_minPeerEvidence_iff hn j merged 1).mp hmin peer hne
              rcases (hmerged peer hne 1).mp hpeer_le with h0 | ⟨s, hcone, hh⟩
              · omega
              · exact hasModHeight_one_of_inCone edge input mask root hcone hh
            · have hb : 1 ≤ base := by
                change 1 ≤ max base peerBoost at hle
                rwa [max_eq_left (by omega)] at hle
              exact hbase.mp hb
          · intro h1
            exact Nat.le_trans (hbase.mpr h1) (Nat.le_max_left base peerBoost)
        | succ p =>
          have hbase_le : base ≤ 1 := by
            dsimp [base]
            split <;> omega
          have hboost : p + 2 ≤ newHeight ↔ p + 1 ≤ minPeer := by
            change p + 2 ≤ max base peerBoost ↔ p + 1 ≤ minPeer
            constructor
            · intro hle
              have hp : p + 2 ≤ peerBoost := by
                by_cases hbp : base ≤ peerBoost
                · rwa [max_eq_right hbp] at hle
                · rw [max_eq_left (by omega)] at hle
                  omega
              dsimp [peerBoost] at hp
              split at hp <;> omega
            · intro hle
              have hp : p + 2 ≤ peerBoost := by
                dsimp [peerBoost]
                have hpos : 0 < minPeer := by omega
                simp only [hpos, ↓reduceIte]
                omega
              exact Nat.le_trans hp (Nat.le_max_right base peerBoost)
          rw [hboost, le_minPeerEvidence_iff hn j merged (p + 1)]
          constructor
          · intro hall peer hne
            rcases (hmerged peer hne (p + 1)).mp (hall peer hne) with h0 | hex
            · omega
            · exact hex
          · intro hall peer hne
            exact (hmerged peer hne (p + 1)).mpr (Or.inr (hall peer hne))
    · have htab_other : (execState edge root k input mask (t + 1) v).table j = merged j := by
        change (if j = v then _ else merged j) = merged j
        simp [hjv]
      rw [htab_other]
      exact hmerged j hjv h

/-- Main protocol soundness theorem: on `n ≥ 2` processes, every node's locally computed
height in `Omission.run (thresholdProtocol edge root k)` equals its modified level
(independently of `k`). -/
theorem execState_height_eq_modLevel {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat)
    (input : Fin n → Bool) (mask : Mask n) (t : Nat) (v : Fin n) :
    (execState edge root k input mask t v).height =
      modLevel edge input mask root t v := by
  apply Nat.le_antisymm
  · have hown : (execState edge root k input mask t v).height ≤
        (execState edge root k input mask t v).table v := by
      rw [execState_own_table]
    rcases (execState_table_iff hn edge root k input mask t v v _).mp hown with
      h0 | ⟨s, hcone, hh⟩
    · omega
    · exact le_modLevel hn edge input mask root
        (hasModHeight_mono_time edge input mask root
          (inCone_le_horizon edge mask t v s v hcone) hh)
  · have hm : HasModHeight edge input mask root (modLevel edge input mask root t v) t v :=
      hasModHeight_modLevel edge input mask root t v
    have htab : modLevel edge input mask root t v ≤
        (execState edge root k input mask t v).table v :=
      (execState_table_iff hn edge root k input mask t v v _).mpr
        (Or.inr ⟨t, inCone_target edge mask t v, hm⟩)
    rwa [execState_own_table] at htab

/-! ## Independent Exact Finite Counting Lemmas on `Fin W` -/

private theorem length_filter_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    ((xs.map f).filter p).length = (xs.filter (fun x => p (f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp [ih]

private theorem length_filter_diff {α : Type} (xs : List α) (p q : α → Bool)
    (himp : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter (fun x => q x && !p x)).length + (xs.filter p).length =
      (xs.filter q).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hhead : p x = true → q x = true := himp x (by simp)
    have htail : ∀ y ∈ xs, p y = true → q y = true :=
      fun y hy => himp y (by simp [hy])
    have hrec := ih htail
    cases hp : p x <;> cases hq : q x
    · simp [hp, hq, hrec]
    · simp [hp, hq]
      omega
    · exact False.elim (Bool.false_ne_true (hq.symm.trans (hhead hp)))
    · simp [hp, hq]
      omega

/-- Exact count of elements `c : Fin W` with `c.val < a`, including saturation at `W`. -/
theorem countBelow_eq_min (W a : Nat) :
    ((List.finRange W).filter (fun c => decide (c.val < a))).length = min W a := by
  induction W generalizing a with
  | zero =>
    rw [List.finRange_zero, min_eq_left (Nat.zero_le a)]
    rfl
  | succ W ih =>
    cases a with
    | zero =>
      have hnil : (List.finRange (W + 1)).filter (fun c => decide (c.val < 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c _
        simp
      rw [hnil, min_eq_right (Nat.zero_le (W + 1))]
      rfl
    | succ b =>
      rw [List.finRange_succ, List.filter_cons]
      have h0 : decide ((0 : Fin (W + 1)).val < b + 1) = true := by simp
      rw [h0]
      simp only [↓reduceIte, List.length_cons, length_filter_map]
      have hfun : (fun x : Fin W => decide ((Fin.succ x).val < b + 1)) =
          (fun x : Fin W => decide (x.val < b)) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        change x.val + 1 < b + 1 ↔ x.val < b
        omega
      rw [hfun, ih b]
      by_cases hWb : W ≤ b
      · rw [min_eq_left hWb, min_eq_left (by omega)]
      · rw [min_eq_right (by omega), min_eq_right (by omega)]

/-- Exact count of elements `c : Fin W` in `[a, b)`, including saturation at `W`. -/
theorem countInterval_eq_sub_min (W a b : Nat) (hab : a ≤ b) :
    ((List.finRange W).filter (fun c => decide (a ≤ c.val ∧ c.val < b))).length =
      min W b - min W a := by
  have hfun : (fun c : Fin W => decide (a ≤ c.val ∧ c.val < b)) =
      (fun c : Fin W => decide (c.val < b) && !decide (c.val < a)) := by
    funext c
    by_cases h1 : c.val < a <;> by_cases h2 : c.val < b <;> simp [h1, h2]; omega
  rw [hfun]
  have hdiff := length_filter_diff (List.finRange W)
    (fun c => decide (c.val < a)) (fun c => decide (c.val < b))
    (fun c _ hc => by
      simp only [decide_eq_true_eq] at hc ⊢
      omega)
  rw [countBelow_eq_min W a, countBelow_eq_min W b] at hdiff
  omega

/-! ## Threshold Voting, Exact Finite Counts, Validity, and Veto Contrast -/

/-- Local terminal decision rule evaluated solely from a process's own state:
vote `false` if no key was ever delivered, otherwise vote `true` iff `k ≤ height`. -/
def localVote {n : Nat} (s : LocalState n) : Bool :=
  match s.key with
  | none => false
  | some k => decide (k ≤ s.height)

/-- Actual terminal vote of process `v` at `horizon` when `root` samples positive key
`c.val + 1 ∈ {1, ..., W}`. -/
def thresholdVote {n W : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (c : Fin W) (v : Fin n) : Bool :=
  localVote (execState edge root (c.val + 1) input mask horizon v)

/-- A process votes `true` in the actual run iff the sampled positive key `c.val + 1` is at
most its integer modified level. -/
theorem thresholdVote_eq_true_iff {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat)
    (c : Fin W) (v : Fin n) :
    thresholdVote edge root input mask horizon c v = true ↔
      c.val + 1 ≤ modLevel edge input mask root horizon v := by
  unfold thresholdVote localVote
  rw [execState_key, execState_height_eq_modLevel hn]
  cases hr : inCone edge mask horizon v 0 root with
  | false =>
    have h0 : modLevel edge input mask root horizon v = 0 :=
      modLevel_eq_zero_of_no_root hn edge input mask root horizon v hr
    rw [h0]
    simp
  | true =>
    simp

/-- Equivalent strict-inequality form on zero-based index `c : Fin W`. -/
theorem thresholdVote_iff_lt_modLevel {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat)
    (c : Fin W) (v : Fin n) :
    thresholdVote edge root input mask horizon c v = true ↔
      c.val < modLevel edge input mask root horizon v := by
  rw [thresholdVote_eq_true_iff hn]
  omega

def allTrueVote {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

def someTrueVote {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.finRange n).any f

def disagreeVote {n : Nat} (f : Fin n → Bool) : Bool :=
  someTrueVote f && !allTrueVote f

/-- Exact number of keys in `Fin W` yielding unanimous `true` votes. -/
def jointSuccessCount {n : Nat} (W : Nat) (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) : Nat :=
  ((List.finRange W).filter (fun c =>
    allTrueVote (thresholdVote edge root input mask horizon c))).length

/-- Exact number of keys in `Fin W` yielding agreement failure (at least one `true` and
at least one `false` vote). -/
def disagreementCount {n : Nat} (W : Nat) (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) : Nat :=
  ((List.finRange W).filter (fun c =>
    disagreeVote (thresholdVote edge root input mask horizon c))).length

theorem allTrueVote_thresholdVote_eq {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (c : Fin W) :
    allTrueVote (thresholdVote edge root input mask horizon c) =
      decide (c.val < minModLevel edge input mask root horizon (by omega)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allTrueVote, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, thresholdVote_iff_lt_modLevel hn]
  constructor
  · intro hall
    exact hall (minModNode edge input mask root horizon (by omega))
  · intro hlt v
    exact Nat.lt_of_lt_of_le hlt (minModLevel_le edge input mask root horizon (by omega) v)

theorem someTrueVote_thresholdVote_eq {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (c : Fin W) :
    someTrueVote (thresholdVote edge root input mask horizon c) =
      decide (c.val < maxModLevel edge input mask root horizon (by omega)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [someTrueVote, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, thresholdVote_iff_lt_modLevel hn]
  constructor
  · rintro ⟨v, hv⟩
    exact Nat.lt_of_lt_of_le hv (le_maxModLevel edge input mask root horizon (by omega) v)
  · intro hlt
    exact ⟨maxModNode edge input mask root horizon (by omega), hlt⟩

theorem disagreeVote_thresholdVote_eq {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (c : Fin W) :
    disagreeVote (thresholdVote edge root input mask horizon c) =
      decide (minModLevel edge input mask root horizon (by omega) ≤ c.val ∧
        c.val < maxModLevel edge input mask root horizon (by omega)) := by
  unfold disagreeVote
  rw [someTrueVote_thresholdVote_eq hn, allTrueVote_thresholdVote_eq hn]
  by_cases h1 : c.val < minModLevel edge input mask root horizon (by omega) <;>
    by_cases h2 : c.val < maxModLevel edge input mask root horizon (by omega) <;>
    simp [h1, h2]; omega

/-- Agreement failure occurs only in the single possible integer bucket `c.val = minModLevel`
between `minModLevel` and `maxModLevel`. -/
theorem disagreeVote_only_single_bucket {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (c : Fin W) :
    disagreeVote (thresholdVote edge root input mask horizon c) = true ↔
      c.val = minModLevel edge input mask root horizon (by omega) ∧
      minModLevel edge input mask root horizon (by omega) <
        maxModLevel edge input mask root horizon (by omega) := by
  rw [disagreeVote_thresholdVote_eq hn, decide_eq_true_eq]
  have hspread := maxModLevel_le_minModLevel_succ hn edge input mask root horizon
  omega

/-- Joint success occurs on exactly `min W (minModLevel ...)` keys in `Fin W`. -/
theorem jointSuccessCount_eq {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    jointSuccessCount W edge root input mask horizon =
      min W (minModLevel edge input mask root horizon (by omega)) := by
  unfold jointSuccessCount
  have hfun :
      (fun c : Fin W => allTrueVote (thresholdVote edge root input mask horizon c)) =
      (fun c : Fin W => decide (c.val < minModLevel edge input mask root horizon (by omega))) := by
    funext c
    exact allTrueVote_thresholdVote_eq hn edge root input mask horizon c
  rw [hfun]
  exact countBelow_eq_min W (minModLevel edge input mask root horizon (by omega))

/-- Agreement failure occurs on exactly `min W maxModLevel - min W minModLevel` keys
in `Fin W` (accounting for saturation at `W`). -/
theorem disagreementCount_eq {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    disagreementCount W edge root input mask horizon =
      min W (maxModLevel edge input mask root horizon (by omega)) -
      min W (minModLevel edge input mask root horizon (by omega)) := by
  unfold disagreementCount
  have hfun :
      (fun c : Fin W => disagreeVote (thresholdVote edge root input mask horizon c)) =
      (fun c : Fin W => decide (minModLevel edge input mask root horizon (by omega) ≤ c.val ∧
        c.val < maxModLevel edge input mask root horizon (by omega))) := by
    funext c
    exact disagreeVote_thresholdVote_eq hn edge root input mask horizon c
  rw [hfun]
  exact countInterval_eq_sub_min W
    (minModLevel edge input mask root horizon (by omega))
    (maxModLevel edge input mask root horizon (by omega))
    (minModLevel_le_maxModLevel edge input mask root horizon (by omega))

/-- Exact indicator formula for `disagreementCount`: `1` iff the single gap bucket lies
inside `Fin W`, and `0` otherwise. -/
theorem disagreementCount_eq_ite {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    disagreementCount W edge root input mask horizon =
      if minModLevel edge input mask root horizon (by omega) <
          maxModLevel edge input mask root horizon (by omega) ∧
        minModLevel edge input mask root horizon (by omega) < W
      then 1 else 0 := by
  rw [disagreementCount_eq hn]
  let L := minModLevel edge input mask root horizon (by omega)
  let H := maxModLevel edge input mask root horizon (by omega)
  have hLH : L ≤ H := minModLevel_le_maxModLevel edge input mask root horizon (by omega)
  have hspread : H ≤ L + 1 := maxModLevel_le_minModLevel_succ hn edge input mask root horizon
  change min W H - min W L = if L < H ∧ L < W then 1 else 0
  split <;> omega

/-- At most one key in `Fin W` can cause disagreement. -/
theorem disagreementCount_le_one {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    disagreementCount W edge root input mask horizon ≤ 1 := by
  rw [disagreementCount_eq_ite hn]
  split <;> omega

/-- Discrete uniform joint-success probability over `Fin W`. -/
def jointSuccessProb {n : Nat} (W : Nat) (_hW : 0 < W)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) : Rat :=
  (jointSuccessCount W edge root input mask horizon : Rat) / (W : Rat)

/-- Discrete uniform disagreement probability over `Fin W`. -/
def disagreementProbRat {n : Nat} (W : Nat) (_hW : 0 < W)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) : Rat :=
  (disagreementCount W edge root input mask horizon : Rat) / (W : Rat)

theorem jointSuccessProb_eq {n : Nat} (hn : 2 ≤ n) (W : Nat) (hW : 0 < W)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    jointSuccessProb W hW edge root input mask horizon =
      ((min W (minModLevel edge input mask root horizon (by omega)) : Nat) : Rat) / (W : Rat) := by
  unfold jointSuccessProb
  rw [jointSuccessCount_eq hn]

theorem disagreementProbRat_le {n : Nat} (hn : 2 ≤ n) (W : Nat) (hW : 0 < W)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    disagreementProbRat W hW edge root input mask horizon ≤ 1 / (W : Rat) := by
  have hle : disagreementCount W edge root input mask horizon ≤ 1 :=
    disagreementCount_le_one hn W edge root input mask horizon
  unfold disagreementProbRat
  apply Rat.mul_le_mul_of_nonneg_right
  · exact Rat.natCast_le_natCast.mpr hle
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hW))

/-- Comparison of achieved joint-success count against the unmodified minimum information
level (within at most one key). -/
theorem jointSuccessCount_le_minInformationLevel {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    jointSuccessCount W edge root input mask horizon ≤
      min W (minInformationLevel edge input mask horizon (by omega)) := by
  rw [jointSuccessCount_eq hn]
  have hle := minModLevel_le_minInformationLevel hn edge input mask root horizon
  by_cases h1 : W ≤ minModLevel edge input mask root horizon (by omega)
  · rw [min_eq_left h1, min_eq_left (by omega)]
  · by_cases h2 : W ≤ minInformationLevel edge input mask horizon (by omega)
    · rw [min_eq_right (by omega), min_eq_left h2]
      omega
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      exact hle

theorem minInformationLevel_le_jointSuccessCount_succ {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    min W (minInformationLevel edge input mask horizon (by omega)) ≤
      jointSuccessCount W edge root input mask horizon + 1 := by
  rw [jointSuccessCount_eq hn]
  have hle := minInformationLevel_le_minModLevel_succ hn edge input mask root horizon
  omega

/-! ## Weak Validity and Contrast with Single-Zero Veto -/

/-- Local causal weak validity: if no `true` initial input lies in the causal cone of
`(horizon, v)`, then `v` votes `false` for every positive key. -/
theorem no_true_vote_of_no_causal_signal {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat)
    (c : Fin W) (v : Fin n)
    (hno : ∀ source : Fin n, inCone edge mask horizon v 0 source = true → input source = false) :
    thresholdVote edge root input mask horizon c v = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hle := (thresholdVote_eq_true_iff hn edge root input mask horizon c v).mp htrue
  have h0 := modLevel_eq_zero_of_no_signal hn edge input mask root horizon v hno
  omega

/-- Global weak validity: when no process starts with `true`, no process ever votes `true`. -/
theorem no_true_vote_of_no_true_input {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat)
    (hzero : ∀ u : Fin n, input u = false) (c : Fin W) (v : Fin n) :
    thresholdVote edge root input mask horizon c v = false :=
  no_true_vote_of_no_causal_signal hn edge root input mask horizon c v
    (fun source _ => hzero source)

/-- With no `true` initial input, both joint-success and disagreement counts are `0`. -/
theorem counts_eq_zero_of_no_true_input {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat)
    (hzero : ∀ u : Fin n, input u = false) :
    jointSuccessCount W edge root input mask horizon = 0 ∧
      disagreementCount W edge root input mask horizon = 0 := by
  have hall0 : ∀ v : Fin n, modLevel edge input mask root horizon v = 0 :=
    fun v => modLevel_eq_zero_of_no_signal hn edge input mask root horizon v
      (fun source _ => hzero source)
  have hmin0 : minModLevel edge input mask root horizon (by omega) = 0 :=
    hall0 (minModNode edge input mask root horizon (by omega))
  have hmax0 : maxModLevel edge input mask root horizon (by omega) = 0 :=
    hall0 (maxModNode edge input mask root horizon (by omega))
  constructor
  · rw [jointSuccessCount_eq hn, hmin0, min_eq_right (Nat.zero_le W)]
  · rw [disagreementCount_eq hn, hmin0, hmax0]
    omega

/-- Complete directed graph without self-loops. -/
def completeDirectedEdge (n : Nat) : Fin n → Fin n → Bool :=
  fun u v => decide (u ≠ v)

/-- Boolean seed with `true` only at `root` and `false` at every nonroot. -/
def singleTrueInput {n : Nat} (root : Fin n) : Fin n → Bool :=
  fun v => decide (v = root)

/-- Contrast with strong-validity veto: under Boolean-seed weak validity, a `false` input
at a nonroot does not veto `true` votes. When only `root` holds `true`, on the complete open
graph after 1 round every process votes `true` for key `1` (index `0 : Fin W`). -/
theorem no_single_zero_veto {n W : Nat} (hn : 2 ≤ n) (hW : 0 < W) (root : Fin n) :
    (∃ w : Fin n, singleTrueInput root w = false) ∧
    (∀ v : Fin n,
      thresholdVote (completeDirectedEdge n) root (singleTrueInput root)
        Omission.allOpen 1 ⟨0, hW⟩ v = true) := by
  constructor
  · rcases exists_distinct_peer hn root with ⟨w, hw⟩
    exact ⟨w, by simp [singleTrueInput, hw]⟩
  · intro v
    rw [thresholdVote_eq_true_iff hn]
    have hcone : inCone (completeDirectedEdge n) Omission.allOpen 1 v 0 root = true := by
      by_cases hvr : v = root
      · subst hvr
        exact inCone_self (completeDirectedEdge n) Omission.allOpen (Nat.zero_le 1) v
      · have hne : root ≠ v := Ne.symm hvr
        have hflow : Flow (completeDirectedEdge n) Omission.allOpen 0 root 1 v :=
          Flow.send Flow.refl
            (by simp [completeDirectedEdge, hne])
            (by simp [Omission.allOpen])
        exact hflow.to_inCone
    have h1 : HasModHeight (completeDirectedEdge n) (singleTrueInput root)
        Omission.allOpen root 1 1 v :=
      ⟨⟨root, hcone, by simp [singleTrueInput]⟩, hcone⟩
    exact le_modLevel hn (completeDirectedEdge n) (singleTrueInput root) Omission.allOpen root h1

/-! ## Unit-Interval Arithmetic Equivalence for Continuous Thresholds -/

/-- Generic unit-interval comparison lemma: for any linearly ordered target `α` with a
monotone embedding `f : Nat → α`, a threshold `θ ∈ (f c, f (c + 1)]` compares against any
integer level `f L` identically to the discrete key comparison `c + 1 ≤ L`. -/
theorem unit_interval_le_iff_nat {α : Type u} [LinearOrder α] (f : Nat → α)
    (hf : ∀ a b : Nat, a ≤ b → f a ≤ f b)
    {θ : α} {c L : Nat} (hlo : f c < θ) (hhi : θ ≤ f (c + 1)) :
    θ ≤ f L ↔ c + 1 ≤ L := by
  constructor
  · intro hle
    by_contra hnot
    have hLc : L ≤ c := by omega
    exact lt_irrefl (f c) (lt_of_lt_of_le hlo (le_trans hle (hf L c hLc)))
  · intro hle
    exact le_trans hhi (hf (c + 1) L hle)

/-- Rational unit-interval equivalence: any `θ ∈ (c, c + 1]` yields the same threshold
decision as discrete key `c + 1`. -/
theorem rat_unit_interval_le_iff {θ : Rat} {c L : Nat}
    (hlo : (c : Rat) < θ) (hhi : θ ≤ ((c + 1 : Nat) : Rat)) :
    θ ≤ (L : Rat) ↔ c + 1 ≤ L :=
  unit_interval_le_iff_nat (fun k : Nat => (k : Rat))
    (fun _ _ h => Rat.natCast_le_natCast.mpr h) hlo hhi

/-- Extended-nonnegative-real unit-interval equivalence. -/
theorem ennreal_unit_interval_le_iff {θ : ℝ≥0∞} {c L : Nat}
    (hlo : (c : ℝ≥0∞) < θ) (hhi : θ ≤ ((c + 1 : Nat) : ℝ≥0∞)) :
    θ ≤ (L : ℝ≥0∞) ↔ c + 1 ≤ L :=
  unit_interval_le_iff_nat (fun k : Nat => (k : ℝ≥0∞))
    (fun _ _ h => Nat.cast_le.mpr h) hlo hhi

/-- Any threshold `θ` lying in the `(c.val + 1)`-st unit interval `(c.val, c.val + 1]`
produces the exact same vote at every process as the discrete key `c.val + 1` in the
actual protocol run. -/
theorem rat_unit_interval_threshold_equiv {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat)
    (c : Fin W) {θ : Rat}
    (hlo : (c.val : Rat) < θ) (hhi : θ ≤ ((c.val + 1 : Nat) : Rat))
    (v : Fin n) :
    θ ≤ (modLevel edge input mask root horizon v : Rat) ↔
      thresholdVote edge root input mask horizon c v = true := by
  rw [rat_unit_interval_le_iff hlo hhi, thresholdVote_eq_true_iff hn]

end DistributedAlgorithms.CoordinationThreshold

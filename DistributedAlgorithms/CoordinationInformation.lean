import DistributedAlgorithms.CausalClipping
import DistributedAlgorithms.CoordinationProbability

/-!
# Information levels for coordination under omissions

In the Boolean-input adaptation of Varghese and Lynch (Sections 5–6), height
one requires a true input in the causal past. Each higher height requires
evidence that every other process reached the preceding height. An enabled
open slot can carry causal information on any tape.

Clipping preserves the target’s information level and leaves another process
at a lower level when the target’s level is positive. Comparing those votes
in the clipped world gives the probability bound by induction.
-/

universe u

namespace DistributedAlgorithms.CoordinationInformation
open DistributedAlgorithms.Omission (Mask)
open DistributedAlgorithms.CausalClipping
open DistributedAlgorithms.CoordinationProbability
open MeasureTheory
open scoped ENNReal

/-! ## Causal Composition, Forward-Time Flow, and Incoming Slots -/

/-- When there are at least two processes, every node has a distinct peer. -/
theorem exists_distinct_peer {n : Nat} (hn : 2 ≤ n) (u : Fin n) :
    ∃ v : Fin n, v ≠ u := by
  by_cases h0 : u.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro h
    have hval := congrArg Fin.val h
    simp at hval
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro h
    have hval := congrArg Fin.val h
    simp at hval
    omega

/-- Any node distinct from `target` that belongs to the causal cone of `(horizon, target)`
must occur strictly before `horizon`. -/
theorem inCone_lt_horizon_of_ne {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    {horizon time : Nat} {target node : Fin n}
    (hne : node ≠ target)
    (hcone : inCone edge mask horizon target time node = true) :
    time < horizon := by
  have hle : time ≤ horizon := inCone_le_horizon edge mask horizon target time node hcone
  by_cases heq : time = horizon
  · subst heq
    rw [inCone_horizon] at hcone
    simp at hcone
    exact False.elim (hne hcone)
  · omega

/-- Causal-cone membership is transitive across intermediate points. -/
theorem inCone_trans {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    {t1 t2 t3 : Nat} {u v w : Fin n}
    (h1 : inCone edge mask t2 v t1 u = true)
    (h2 : inCone edge mask t3 w t2 v = true) :
    inCone edge mask t3 w t1 u = true := by
  have hle : t1 ≤ t2 := inCone_le_horizon edge mask t2 v t1 u h1
  have aux : ∀ rem t u, t ≤ t2 → t2 - t = rem →
      inCone edge mask t2 v t u = true →
      inCone edge mask t3 w t u = true := by
    intro rem
    induction rem with
    | zero =>
      intro t u ht hrem hcone
      have hEq : t = t2 := by omega
      subst hEq
      rw [inCone_horizon] at hcone
      simp at hcone
      subst hcone
      exact h2
    | succ r ih =>
      intro t u ht hrem hcone
      have hlt : t < t2 := by omega
      rw [inCone_step edge mask t2 v t u hlt, Bool.or_eq_true] at hcone
      rcases hcone with hwait | hedge
      · exact inCone_pred_wait edge mask t3 w t u
          (ih (t + 1) u (by omega) (by omega) hwait)
      · rw [List.any_eq_true] at hedge
        rcases hedge with ⟨x, _, hx⟩
        simp only [Bool.and_eq_true] at hx
        rcases hx with ⟨⟨he, hm⟩, hxcone⟩
        exact inCone_pred_edge edge mask t3 w t u x he hm
          (ih (t + 1) x (by omega) (by omega) hxcone)
  exact aux (t2 - t1) t1 u hle rfl h1

/-- Inductive forward-time causal reachability from `(t1, u)` to `(t2, v)`.
Each step either waits at the same node or traverses an enabled, open slot. -/
inductive Flow {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (t1 : Nat) (u : Fin n) : Nat → Fin n → Prop where
  | refl : Flow edge mask t1 u t1 u
  | wait {t2 : Nat} {v : Fin n} :
      Flow edge mask t1 u t2 v → Flow edge mask t1 u (t2 + 1) v
  | send {t2 : Nat} {v w : Fin n} :
      Flow edge mask t1 u t2 v →
      edge v w = true → mask t2 v w = true →
      Flow edge mask t1 u (t2 + 1) w

/-- Forward-time causal reachability is transitive. -/
theorem Flow.trans {n : Nat} {edge : Fin n → Fin n → Bool} {mask : Mask n}
    {t1 t2 t3 : Nat} {u v w : Fin n}
    (h1 : Flow edge mask t1 u t2 v) (h2 : Flow edge mask t2 v t3 w) :
    Flow edge mask t1 u t3 w := by
  induction h2 with
  | refl => exact h1
  | wait _ ih => exact Flow.wait ih
  | send _ he hm ih => exact Flow.send ih he hm

/-- Prepending a wait step preserves forward-time reachability. -/
theorem Flow.wait_left {n : Nat} {edge : Fin n → Fin n → Bool} {mask : Mask n}
    {t1 t2 : Nat} {u v : Fin n}
    (h : Flow edge mask (t1 + 1) u t2 v) :
    Flow edge mask t1 u t2 v := by
  have hstep : Flow edge mask t1 u (t1 + 1) u := Flow.wait Flow.refl
  exact Flow.trans hstep h

/-- Prepending a real open slot step preserves forward-time reachability. -/
theorem Flow.send_left {n : Nat} {edge : Fin n → Fin n → Bool} {mask : Mask n}
    {t1 t2 : Nat} {u v w : Fin n}
    (he : edge u v = true) (hm : mask t1 u v = true)
    (h : Flow edge mask (t1 + 1) v t2 w) :
    Flow edge mask t1 u t2 w := by
  have hstep : Flow edge mask t1 u (t1 + 1) v := Flow.send Flow.refl he hm
  exact Flow.trans hstep h

/-- Waiting from `t1` to any `t2 ≥ t1` stays at the same node. -/
theorem Flow.wait_le {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    {t1 t2 : Nat} (h : t1 ≤ t2) (u : Fin n) :
    Flow edge mask t1 u t2 u := by
  induction t2 with
  | zero =>
    have hEq : t1 = 0 := by omega
    rw [hEq]
    exact Flow.refl
  | succ t ih =>
    by_cases hEq : t1 = t + 1
    · rw [hEq]
      exact Flow.refl
    · exact Flow.wait (ih (by omega))

/-- Every forward-time causal path lies in the backwards causal cone. -/
theorem Flow.to_inCone {n : Nat} {edge : Fin n → Fin n → Bool} {mask : Mask n}
    {t1 t2 : Nat} {u v : Fin n}
    (h : Flow edge mask t1 u t2 v) :
    inCone edge mask t2 v t1 u = true := by
  induction h with
  | refl => exact inCone_target edge mask t1 u
  | wait _ ih =>
    exact inCone_trans edge mask ih
      (inCone_pred_wait edge mask _ _ _ _ (inCone_target edge mask _ _))
  | send _ he hm ih =>
    exact inCone_trans edge mask ih
      (inCone_pred_edge edge mask _ _ _ _ _ he hm (inCone_target edge mask _ _))

/-- Every point in the backwards causal cone is reached by a forward-time causal path. -/
theorem Flow.of_inCone {n : Nat} {edge : Fin n → Fin n → Bool} {mask : Mask n}
    {t1 t2 : Nat} {u v : Fin n}
    (h : inCone edge mask t2 v t1 u = true) :
    Flow edge mask t1 u t2 v := by
  have hle : t1 ≤ t2 := inCone_le_horizon edge mask t2 v t1 u h
  have aux : ∀ rem t u, t ≤ t2 → t2 - t = rem →
      inCone edge mask t2 v t u = true →
      Flow edge mask t u t2 v := by
    intro rem
    induction rem with
    | zero =>
      intro t u ht hrem hcone
      have hEq : t = t2 := by omega
      subst hEq
      rw [inCone_horizon] at hcone
      simp at hcone
      subst hcone
      exact Flow.refl
    | succ r ih =>
      intro t u ht hrem hcone
      have hlt : t < t2 := by omega
      rw [inCone_step edge mask t2 v t u hlt, Bool.or_eq_true] at hcone
      rcases hcone with hwait | hedge
      · exact Flow.wait_left (ih (t + 1) u (by omega) (by omega) hwait)
      · rw [List.any_eq_true] at hedge
        rcases hedge with ⟨x, _, hx⟩
        simp only [Bool.and_eq_true] at hx
        rcases hx with ⟨⟨he, hm⟩, hxcone⟩
        exact Flow.send_left he hm (ih (t + 1) x (by omega) (by omega) hxcone)
  exact aux (t2 - t1) t1 u hle rfl h

/-- Forward-time `Flow` is equivalent to backwards causal-cone membership `inCone`. -/
theorem flow_iff_inCone {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (t1 : Nat) (u : Fin n) (t2 : Nat) (v : Fin n) :
    Flow edge mask t1 u t2 v ↔ inCone edge mask t2 v t1 u = true :=
  ⟨Flow.to_inCone, Flow.of_inCone⟩

/-- Every node belongs to its own causal cone at every earlier time `t1 ≤ t2`. -/
theorem inCone_self {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    {t1 t2 : Nat} (h : t1 ≤ t2) (u : Fin n) :
    inCone edge mask t2 u t1 u = true :=
  (Flow.wait_le edge mask h u).to_inCone

/-- A real incoming slot to `v` at round `r` is an enabled, open incoming edge `(u, v)`
in the fixed world `(edge, mask)`, independent of any tape's sending behavior. -/
def HasIncoming {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (r : Nat) (v : Fin n) : Prop :=
  ∃ u : Fin n, edge u v = true ∧ mask r u v = true

/-- If `v` has no real incoming slot at round `r`, then any causal path ending at
`(r + 1, v)` either starts at `(r + 1, v)` or already reached `(r, v)`. -/
theorem Flow.elim_last_wait {n : Nat} {edge : Fin n → Fin n → Bool} {mask : Mask n}
    {t1 r : Nat} {u v : Fin n}
    (hno : ¬ HasIncoming edge mask r v)
    (hflow : Flow edge mask t1 u (r + 1) v) :
    (t1 = r + 1 ∧ u = v) ∨ Flow edge mask t1 u r v := by
  cases hflow with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | wait h' => exact Or.inr h'
  | send _ he hm => exact False.elim (hno ⟨_, he, hm⟩)

/-- With no real incoming slot to `v` at round `r`, any cone member at time `t1 ≤ r`
already belongs to the cone of `(r, v)`. -/
theorem inCone_pred_horizon_of_no_incoming_of_le {n : Nat}
    (edge : Fin n → Fin n → Bool) (mask : Mask n)
    {t1 r : Nat} {u v : Fin n}
    (hle : t1 ≤ r)
    (hno : ¬ HasIncoming edge mask r v)
    (hcone : inCone edge mask (r + 1) v t1 u = true) :
    inCone edge mask r v t1 u = true := by
  rcases Flow.elim_last_wait hno (Flow.of_inCone hcone) with ⟨ht, _⟩ | hflow
  · omega
  · exact hflow.to_inCone

/-- With no real incoming slot to `v` at round `r`, any distinct node `u ≠ v` in the cone
of `(r + 1, v)` already belongs to the cone of `(r, v)`. -/
theorem inCone_pred_horizon_of_no_incoming_of_ne {n : Nat}
    (edge : Fin n → Fin n → Bool) (mask : Mask n)
    {t1 r : Nat} {u v : Fin n}
    (hne : u ≠ v)
    (hno : ¬ HasIncoming edge mask r v)
    (hcone : inCone edge mask (r + 1) v t1 u = true) :
    inCone edge mask r v t1 u = true := by
  rcases Flow.elim_last_wait hno (Flow.of_inCone hcone) with ⟨_, huv⟩ | hflow
  · exact False.elim (hne huv)
  · exact hflow.to_inCone

/-- For any point `(t, u)` inside the causal cone of `(horizon, target)`, clipping the
mask to `(horizon, target)` leaves the local causal cone of `(t, u)` unchanged. -/
theorem inCone_clipMask_inCone {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) {t : Nat} {u : Fin n}
    (hcone : inCone edge mask horizon target t u = true)
    (s : Nat) (w : Fin n) :
    inCone edge (clipMask edge mask horizon target) t u s w =
      inCone edge mask t u s w := by
  by_cases hle : s ≤ t
  · have aux : ∀ rem s w, s ≤ t → t - s = rem →
        inCone edge (clipMask edge mask horizon target) t u s w =
          inCone edge mask t u s w := by
      intro rem
      induction rem with
      | zero =>
        intro s w hs hrem
        have hEq : s = t := by omega
        subst hEq
        rw [inCone_horizon, inCone_horizon]
      | succ r ih =>
        intro s w hs hrem
        have hlt : s < t := by omega
        have hs1 : s + 1 ≤ t := by omega
        have hrem1 : t - (s + 1) = r := by omega
        rw [inCone_step edge (clipMask edge mask horizon target) t u s w hlt,
            inCone_step edge mask t u s w hlt]
        rw [ih (s + 1) w hs1 hrem1]
        apply congrArg (fun b => inCone edge mask t u (s + 1) w || b)
        apply congrArg (List.any (List.finRange n))
        funext v
        rw [ih (s + 1) v hs1 hrem1]
        cases hv : inCone edge mask t u (s + 1) v with
        | false => simp
        | true =>
          have hvt : inCone edge mask horizon target (s + 1) v = true :=
            inCone_trans edge mask hv hcone
          simp only [clipMask, hvt]
          cases edge w v <;> cases mask s w v <;> rfl
    exact aux (t - s) s w hle rfl
  · have hgt : t < s := by omega
    rw [inCone_beyond edge (clipMask edge mask horizon target) t u s w hgt,
        inCone_beyond edge mask t u s w hgt]

/-! ## Recursive Information Height and Information Level -/

/-- Recursive coordination information height attained by `node` at `time` in a fixed
world `(edge, input, mask)`:
* Height `0` is unconditional.
* Height `1` requires a `true` initial input in the causal cone of `(time, node)`.
* Height `h + 2` requires every distinct peer `peer ≠ node` to attain height `h + 1` at
  some time flowing into `(time, node)`. -/
def HasHeight {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) : Nat → Nat → Fin n → Prop
  | 0, _, _ => True
  | 1, time, node =>
      ∃ source : Fin n, inCone edge mask time node 0 source = true ∧ input source = true
  | h + 2, time, node =>
      ∀ peer : Fin n, peer ≠ node →
        ∃ t : Nat, inCone edge mask time node t peer = true ∧
          HasHeight edge input mask (h + 1) t peer

/-- Computable Boolean evaluator for `HasHeight`. -/
def hasHeightBool {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) : Nat → Nat → Fin n → Bool
  | 0, _, _ => true
  | 1, time, node =>
      (List.finRange n).any (fun source =>
        inCone edge mask time node 0 source && input source)
  | h + 2, time, node =>
      (List.finRange n).all (fun peer =>
        decide (peer = node) ||
        (List.range time).any (fun t =>
          inCone edge mask time node t peer &&
          hasHeightBool edge input mask (h + 1) t peer))

/-- `hasHeightBool` agrees with `HasHeight`. -/
theorem hasHeightBool_eq_true {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) :
    ∀ h time node,
      hasHeightBool edge input mask h time node = true ↔
        HasHeight edge input mask h time node := by
  intro h
  induction h with
  | zero =>
    intro time node
    simp [hasHeightBool, HasHeight]
  | succ k ih =>
    cases k with
    | zero =>
      intro time node
      simp only [hasHeightBool, HasHeight, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨source, _, hcone, hin⟩
        exact ⟨source, hcone, hin⟩
      · rintro ⟨source, hcone, hin⟩
        exact ⟨source, List.mem_finRange source, hcone, hin⟩
    | succ m =>
      intro time node
      simp only [hasHeightBool, HasHeight, List.all_eq_true, Bool.or_eq_true,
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

/-- A `true` initial input at `node` yields height `1` at every horizon, even with no
incoming edges or receives. -/
theorem hasHeight_one_of_input_true {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (time : Nat) (node : Fin n)
    (hin : input node = true) :
    HasHeight edge input mask 1 time node :=
  ⟨node, inCone_self edge mask (Nat.zero_le time) node, hin⟩

/-- With at least two processes, every attained height at `time` is at most `time + 1`. -/
theorem hasHeight_le_time_succ {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n) :
    ∀ h time node, HasHeight edge input mask h time node → h ≤ time + 1 := by
  intro h
  induction h with
  | zero =>
    intro time _ _
    omega
  | succ k ih =>
    cases k with
    | zero =>
      intro time _ _
      omega
    | succ m =>
      intro time node hh
      rcases exists_distinct_peer hn node with ⟨peer, hne⟩
      rcases hh peer hne with ⟨t, hcone, hpeer⟩
      have hlt : t < time := inCone_lt_horizon_of_ne edge mask hne hcone
      have hbound : m + 1 ≤ t + 1 := ih t peer hpeer
      omega

/-- With at least two processes, attaining height `h + 1` implies attaining height `h`. -/
theorem hasHeight_pred {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n) :
    ∀ h time node, HasHeight edge input mask (h + 1) time node →
      HasHeight edge input mask h time node := by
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
      rcases hh peer hne with ⟨t, hcone, source, hsrc, hin⟩
      exact ⟨source, inCone_trans edge mask hsrc hcone, hin⟩
    | succ m =>
      intro time node hh peer hne
      rcases hh peer hne with ⟨t, hcone, hpeer⟩
      exact ⟨t, hcone, ih t peer hpeer⟩

/-- With at least two processes, attained information heights are downward closed. -/
theorem hasHeight_mono_le {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    {h1 h2 time : Nat} {node : Fin n} (hle : h1 ≤ h2)
    (hh : HasHeight edge input mask h2 time node) :
    HasHeight edge input mask h1 time node := by
  induction h2 with
  | zero =>
    have hEq : h1 = 0 := by omega
    subst hEq
    exact hh
  | succ k ih =>
    by_cases hEq : h1 = k + 1
    · subst hEq
      exact hh
    · exact ih (by omega) (hasHeight_pred hn edge input mask k time node hh)

/-- Attained information heights at every point `(t, u)` in the causal cone of
`(horizon, target)` are preserved by clipping the input and omission mask to
`(horizon, target)`. -/
theorem hasHeight_clip_inCone {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (target : Fin n) :
    ∀ h t u, inCone edge mask horizon target t u = true →
      (HasHeight edge (clipInput edge mask horizon target input)
          (clipMask edge mask horizon target) h t u ↔
        HasHeight edge input mask h t u) := by
  intro h
  induction h with
  | zero =>
    intro _ _ _
    exact Iff.rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro t u hcone
      constructor
      · rintro ⟨source, hsrc, hin⟩
        rw [inCone_clipMask_inCone edge mask horizon target hcone] at hsrc
        have hsrcT : inCone edge mask horizon target 0 source = true :=
          inCone_trans edge mask hsrc hcone
        simp only [clipInput, hsrcT, ite_true] at hin
        exact ⟨source, hsrc, hin⟩
      · rintro ⟨source, hsrc, hin⟩
        have hsrcT : inCone edge mask horizon target 0 source = true :=
          inCone_trans edge mask hsrc hcone
        refine ⟨source, ?_, ?_⟩
        · rw [inCone_clipMask_inCone edge mask horizon target hcone]
          exact hsrc
        · simp [clipInput, hsrcT, hin]
    | succ m =>
      intro t u hcone
      constructor
      · intro hall peer hne
        rcases hall peer hne with ⟨s, hs, hpeer⟩
        rw [inCone_clipMask_inCone edge mask horizon target hcone] at hs
        have hsT : inCone edge mask horizon target s peer = true :=
          inCone_trans edge mask hs hcone
        exact ⟨s, hs, (ih s peer hsT).mp hpeer⟩
      · intro hall peer hne
        rcases hall peer hne with ⟨s, hs, hpeer⟩
        have hsT : inCone edge mask horizon target s peer = true :=
          inCone_trans edge mask hs hcone
        refine ⟨s, ?_, (ih s peer hsT).mpr hpeer⟩
        rw [inCone_clipMask_inCone edge mask horizon target hcone]
        exact hs

/-- Attained information heights at `(horizon, target)` are stable under clipping. -/
theorem hasHeight_clip {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (target : Fin n) (h : Nat) :
    HasHeight edge (clipInput edge mask horizon target input)
      (clipMask edge mask horizon target) h horizon target ↔
    HasHeight edge input mask h horizon target :=
  hasHeight_clip_inCone edge input mask horizon target h horizon target
    (inCone_target edge mask horizon target)

/-- If `v` has no real incoming slot at round `r`, any height attained by `v` at `r + 1`
was already attained by `v` at `r`. -/
theorem hasHeight_pred_of_no_incoming {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) {h r : Nat} {v : Fin n}
    (hno : ¬ HasIncoming edge mask r v)
    (hh : HasHeight edge input mask h (r + 1) v) :
    HasHeight edge input mask h r v := by
  cases h with
  | zero => trivial
  | succ k =>
    cases k with
    | zero =>
      rcases hh with ⟨source, hsrc, hin⟩
      exact ⟨source,
        inCone_pred_horizon_of_no_incoming_of_le edge mask (Nat.zero_le r) hno hsrc, hin⟩
    | succ m =>
      intro peer hne
      rcases hh peer hne with ⟨s, hs, hpeer⟩
      exact ⟨s, inCone_pred_horizon_of_no_incoming_of_ne edge mask hne hno hs, hpeer⟩

/-- Any height attained by `v` at `t` was already attained either at time `0` (when `v`
receives no real incoming slot before `t`) or immediately after `v`'s last real incoming
slot before `t`. -/
theorem hasHeight_at_last_incoming_or_zero {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (h : Nat) (v : Fin n) :
    ∀ t : Nat, HasHeight edge input mask h t v →
      ((∀ r < t, ¬ HasIncoming edge mask r v) ∧ HasHeight edge input mask h 0 v) ∨
      (∃ r < t, HasIncoming edge mask r v ∧
        (∀ r', r < r' → r' < t → ¬ HasIncoming edge mask r' v) ∧
        HasHeight edge input mask h (r + 1) v) := by
  intro t
  induction t with
  | zero =>
    intro hh
    exact Or.inl ⟨fun r hr => by omega, hh⟩
  | succ t ih =>
    intro hh
    by_cases hinc : HasIncoming edge mask t v
    · exact Or.inr ⟨t, Nat.lt_succ_self t, hinc, fun r' h1 h2 => by omega, hh⟩
    · have hh' : HasHeight edge input mask h t v :=
        hasHeight_pred_of_no_incoming edge input mask hinc hh
      rcases ih hh' with ⟨hnone, hh0⟩ | ⟨r, hrlt, hrinc, hrnone, hhr⟩
      · refine Or.inl ⟨?_, hh0⟩
        intro r hr
        by_cases hrt : r < t
        · exact hnone r hrt
        · have hEq : r = t := by omega
          rw [hEq]
          exact hinc
      · refine Or.inr ⟨r, Nat.lt_succ_of_lt hrlt, hrinc, ?_, hhr⟩
        intro r' h1 h2
        by_cases hrt : r' < t
        · exact hrnone r' h1 hrt
        · have hEq : r' = t := by omega
          rw [hEq]
          exact hinc

/-- In a world clipped to `(horizon, target)`, any node `v` attaining positive height
`h + 1` at `horizon` already attained height `h + 1` at some time `s` lying in the
clipping cone of `(horizon, target)`: either at time `0` (when `v` receives no retained
slot, forcing its clipped input to be `true` and hence `(0, v)` into the clipping cone)
or immediately after its last retained incoming slot. -/
theorem exists_attaining_inCone_of_clipped {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target v : Fin n) (h : Nat)
    (hh : HasHeight edge (clipInput edge mask horizon target input)
      (clipMask edge mask horizon target) (h + 1) horizon v) :
    ∃ s : Nat, inCone edge mask horizon target s v = true ∧
      HasHeight edge (clipInput edge mask horizon target input)
        (clipMask edge mask horizon target) (h + 1) s v := by
  let input' := clipInput edge mask horizon target input
  let mask' := clipMask edge mask horizon target
  rcases hasHeight_at_last_incoming_or_zero edge input' mask' (h + 1) v horizon hh with
    ⟨_, hh0⟩ | ⟨r, _, ⟨u, _, hmask⟩, _, hhr⟩
  · have h1 : HasHeight edge input' mask' 1 0 v :=
      hasHeight_mono_le hn edge input' mask' (by omega : 1 ≤ h + 1) hh0
    rcases h1 with ⟨source, hsrc, hin⟩
    rw [inCone_horizon] at hsrc
    simp at hsrc
    rw [hsrc] at hin
    have hcone0 : inCone edge mask horizon target 0 v = true := by
      cases hc : inCone edge mask horizon target 0 v with
      | true => rfl
      | false =>
        simp [input', clipInput, hc] at hin
    exact ⟨0, hcone0, hh0⟩
  · simp only [mask', clipMask, Bool.and_eq_true] at hmask
    exact ⟨r + 1, hmask.2, hhr⟩

/-- Largest `k ≤ b` with `p k = true`, defaulting to `0` if none exists. -/
private def findMaxTrue (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => if p (b + 1) then b + 1 else findMaxTrue p b

private theorem findMaxTrue_le (p : Nat → Bool) (b : Nat) : findMaxTrue p b ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    simp only [findMaxTrue]
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

private theorem findMaxTrue_spec (p : Nat → Bool) (h0 : p 0 = true) (b : Nat) :
    p (findMaxTrue p b) = true := by
  induction b with
  | zero => exact h0
  | succ b ih =>
    simp only [findMaxTrue]
    split
    · assumption
    · exact ih

theorem le_findMaxTrue (p : Nat → Bool) {b k : Nat} (hk : k ≤ b) (hp : p k = true) :
    k ≤ findMaxTrue p b := by
  induction b with
  | zero =>
    have hEq : k = 0 := by omega
    rw [hEq]
    exact le_rfl
  | succ b ih =>
    simp only [findMaxTrue]
    split
    · exact hk
    · rename_i hnot
      have hne : k ≠ b + 1 := by
        intro hEq
        rw [hEq] at hp
        exact hnot hp
      exact ih (by omega)

private theorem findMaxTrue_congr {p q : Nat → Bool} {b : Nat}
    (h : ∀ k ≤ b, p k = q k) :
    findMaxTrue p b = findMaxTrue q b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have htop : p (b + 1) = q (b + 1) := h (b + 1) le_rfl
    simp only [findMaxTrue]
    cases hp : p (b + 1) with
    | true =>
      have hq : q (b + 1) = true := htop.symm.trans hp
      simp [hq]
    | false =>
      have hq : q (b + 1) = false := htop.symm.trans hp
      simp [hq, ih (fun k hk => h k (Nat.le_succ_of_le hk))]

/-- The information level of `(time, node)` in a fixed world `(edge, input, mask)`:
the greatest attained information height, found over the tight range `0, ..., time + 1`. -/
def informationLevel {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (time : Nat) (node : Fin n) : Nat :=
  findMaxTrue (fun h => hasHeightBool edge input mask h time node) (time + 1)

/-- The information level at `time` is at most `time + 1`. -/
theorem informationLevel_le_time_succ {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (time : Nat) (node : Fin n) :
    informationLevel edge input mask time node ≤ time + 1 :=
  findMaxTrue_le _ (time + 1)

/-- Every node attains its own information level. -/
theorem hasHeight_informationLevel {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (time : Nat) (node : Fin n) :
    HasHeight edge input mask (informationLevel edge input mask time node) time node :=
  (hasHeightBool_eq_true edge input mask _ time node).mp
    (findMaxTrue_spec (fun h => hasHeightBool edge input mask h time node) rfl (time + 1))

/-- With at least two processes, every attained height is at most the information level. -/
theorem le_informationLevel {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    {h time : Nat} {node : Fin n}
    (hh : HasHeight edge input mask h time node) :
    h ≤ informationLevel edge input mask time node :=
  le_findMaxTrue (fun k => hasHeightBool edge input mask k time node)
    (hasHeight_le_time_succ hn edge input mask h time node hh)
    ((hasHeightBool_eq_true edge input mask h time node).mpr hh)

/-- With at least two processes, attaining height `h` is equivalent to
`h ≤ informationLevel`. -/
theorem hasHeight_iff_le_informationLevel {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    (h time : Nat) (node : Fin n) :
    HasHeight edge input mask h time node ↔
      h ≤ informationLevel edge input mask time node := by
  constructor
  · exact le_informationLevel hn edge input mask
  · intro hle
    exact hasHeight_mono_le hn edge input mask hle
      (hasHeight_informationLevel edge input mask time node)

/-- With at least two processes, failing to attain height `h` implies strictly smaller
information level. -/
theorem informationLevel_lt_of_not_hasHeight {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    {h time : Nat} {node : Fin n}
    (hnot : ¬ HasHeight edge input mask h time node) :
    informationLevel edge input mask time node < h := by
  by_contra hge
  have hle : h ≤ informationLevel edge input mask time node := by omega
  exact hnot ((hasHeight_iff_le_informationLevel hn edge input mask h time node).mpr hle)

/-- With at least two processes, information level is `0` iff no `true` initial input
belongs to the node's causal cone. -/
theorem informationLevel_eq_zero_iff {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    (time : Nat) (node : Fin n) :
    informationLevel edge input mask time node = 0 ↔
      ∀ source : Fin n, inCone edge mask time node 0 source = true →
        input source = false := by
  constructor
  · intro h0 source hsrc
    cases hin : input source with
    | false => rfl
    | true =>
      have h1 : HasHeight edge input mask 1 time node := ⟨source, hsrc, hin⟩
      have hle : 1 ≤ informationLevel edge input mask time node :=
        le_informationLevel hn edge input mask h1
      omega
  · intro hno
    have hnot : ¬ HasHeight edge input mask 1 time node := by
      rintro ⟨source, hsrc, hin⟩
      have hf := hno source hsrc
      rw [hf] at hin
      exact Bool.false_ne_true hin
    have hlt : informationLevel edge input mask time node < 1 :=
      informationLevel_lt_of_not_hasHeight hn edge input mask hnot
    omega

/-- At zero horizon with at least two processes, a node's information level is `1` when
its own initial input is `true` and `0` otherwise. -/
theorem informationLevel_zero_horizon {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    (node : Fin n) :
    informationLevel edge input mask 0 node = if input node then 1 else 0 := by
  have hle : informationLevel edge input mask 0 node ≤ 1 :=
    informationLevel_le_time_succ edge input mask 0 node
  cases hin : input node with
  | true =>
    have hge : 1 ≤ informationLevel edge input mask 0 node :=
      le_informationLevel hn edge input mask
        (hasHeight_one_of_input_true edge input mask 0 node hin)
    simp
    omega
  | false =>
    have h0 : informationLevel edge input mask 0 node = 0 := by
      rw [informationLevel_eq_zero_iff hn]
      intro source hsrc
      rw [inCone_horizon] at hsrc
      simp at hsrc
      rw [hsrc]
      exact hin
    simp [h0]

/-- Information level is invariant under clipping at every point in the clipping cone. -/
theorem informationLevel_clip_inCone {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (target : Fin n)
    {t : Nat} {u : Fin n}
    (hcone : inCone edge mask horizon target t u = true) :
    informationLevel edge (clipInput edge mask horizon target input)
      (clipMask edge mask horizon target) t u =
    informationLevel edge input mask t u := by
  unfold informationLevel
  apply findMaxTrue_congr
  intro k _
  have hiff :
      hasHeightBool edge (clipInput edge mask horizon target input)
          (clipMask edge mask horizon target) k t u = true ↔
        hasHeightBool edge input mask k t u = true := by
    rw [hasHeightBool_eq_true, hasHeightBool_eq_true]
    exact hasHeight_clip_inCone edge input mask horizon target k t u hcone
  cases h1 : hasHeightBool edge (clipInput edge mask horizon target input)
      (clipMask edge mask horizon target) k t u <;>
    cases h2 : hasHeightBool edge input mask k t u
  · rfl
  · exact False.elim (Bool.false_ne_true (h1.symm.trans (hiff.mpr h2)))
  · exact False.elim (Bool.false_ne_true (h2.symm.trans (hiff.mp h1)))
  · rfl

/-- Information level at `(horizon, target)` is preserved by clipping. -/
theorem informationLevel_clip {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (target : Fin n) :
    informationLevel edge (clipInput edge mask horizon target input)
      (clipMask edge mask horizon target) horizon target =
    informationLevel edge input mask horizon target :=
  informationLevel_clip_inCone edge input mask horizon target
    (inCone_target edge mask horizon target)

/-! ## Core Laggard Lemma -/

/-- Core laggard lemma: with at least two processes, if `target` has positive
information level at `horizon`, then in the world clipped to `(horizon, target)` there
exists a distinct peer `laggard ≠ target` with strictly smaller information level. -/
theorem exists_laggard_in_clipped {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n)
    (hpos : 0 < informationLevel edge input mask horizon target) :
    ∃ laggard : Fin n, laggard ≠ target ∧
      informationLevel edge (clipInput edge mask horizon target input)
        (clipMask edge mask horizon target) horizon laggard <
      informationLevel edge input mask horizon target := by
  let L := informationLevel edge input mask horizon target
  let input' := clipInput edge mask horizon target input
  let mask' := clipMask edge mask horizon target
  obtain ⟨k, hLk⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  by_contra hnone
  have hall : ∀ peer : Fin n, peer ≠ target →
      HasHeight edge input' mask' (k + 1) horizon peer := by
    intro peer hne
    have hge : L ≤ informationLevel edge input' mask' horizon peer := by
      by_contra hlt
      exact hnone ⟨peer, hne, Nat.lt_of_not_ge hlt⟩
    rw [hLk] at hge
    exact (hasHeight_iff_le_informationLevel hn edge input' mask' (k + 1) horizon peer).mpr hge
  have hsucc' : HasHeight edge input' mask' (k + 2) horizon target := by
    intro peer hne
    rcases exists_attaining_inCone_of_clipped hn edge input mask horizon target peer k
      (hall peer hne) with ⟨s, hs, hhs⟩
    refine ⟨s, ?_, hhs⟩
    simp only [mask', inCone_clipMask]
    exact hs
  have hsucc : HasHeight edge input mask (k + 2) horizon target :=
    (hasHeight_clip edge input mask horizon target (k + 2)).mp hsucc'
  have hle : k + 2 ≤ L := le_informationLevel hn edge input mask hsucc
  omega

/-! ## Minimizer of Information Level Across Processes -/

/-- Index in `Fin n` with `val ≤ k` minimizing `f`. -/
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

/-- A node attaining the minimum information level across all processes at `horizon`. -/
def minInformationNode {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (hn : 0 < n) : Fin n :=
  argminAux (fun v => informationLevel edge input mask horizon v) (n - 1) (by omega)

/-- The minimum information level across all processes at `horizon`. -/
def minInformationLevel {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (hn : 0 < n) : Nat :=
  informationLevel edge input mask horizon (minInformationNode edge input mask horizon hn)

/-- `minInformationLevel` is at most every individual node's information level. -/
theorem minInformationLevel_le {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (hn : 0 < n) (w : Fin n) :
    minInformationLevel edge input mask horizon hn ≤
      informationLevel edge input mask horizon w := by
  have hw : w.val ≤ n - 1 := by
    have := w.isLt
    omega
  exact argminAux_le (fun v => informationLevel edge input mask horizon v)
    (n - 1) (by omega) w hw

/-- There exists a process attaining the minimum information level at `horizon`. -/
theorem exists_minimizer_informationLevel {n : Nat} (hn : 0 < n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (horizon : Nat) :
    ∃ v : Fin n, ∀ w : Fin n,
      informationLevel edge input mask horizon v ≤
        informationLevel edge input mask horizon w :=
  ⟨minInformationNode edge input mask horizon hn,
    minInformationLevel_le edge input mask horizon hn⟩

/-! ## Fixed-World Probabilistic Bounds over Arbitrary Tape Spaces -/

section ProbabilisticBounds

variable {n : Nat} {Ω : Type u} [MeasurableSpace Ω] {S M : Type}

/-- Fixed-world true-vote upper bound in terms of recursive information level.
Over an arbitrary measurable tape space `(Ω, μ)` (in particular any probability space)
with a common directed topology `edge` across tapes, pointwise all-zero validity
`WeakValid e`, and a fixed-world disagreement bound `disagreementProb μ e input mask ≤ ε`
for every fixed pair `(input, mask)`, every node's true-vote measure is at most
`(informationLevel edge input mask e.horizon target : ℝ≥0∞) * ε`. -/
theorem voteProb_le_informationLevel_mul (μ : Measure Ω)
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool)
    (fixedEdge : ∀ ω, (e.protocol ω).edge = edge)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε)
    (input : Fin n → Bool) (mask : Mask n) (target : Fin n) :
    voteProb μ e input mask target ≤
      (informationLevel edge input mask e.horizon target : ℝ≥0∞) * ε := by
  suffices hmain : ∀ level : Nat, ∀ (input : Fin n → Bool) (mask : Mask n) (target : Fin n),
      informationLevel edge input mask e.horizon target ≤ level →
      voteProb μ e input mask target ≤ (level : ℝ≥0∞) * ε by
    exact hmain (informationLevel edge input mask e.horizon target) input mask target le_rfl
  intro level
  induction level with
  | zero =>
    intro input mask target hlev
    have h0 : informationLevel edge input mask e.horizon target = 0 := by omega
    have hno : ∀ source : Fin n,
        inCone edge mask e.horizon target 0 source = true → input source = false :=
      (informationLevel_eq_zero_iff hn edge input mask e.horizon target).mp h0
    rw [voteProb_eq_zero_of_no_signal μ e edge fixedEdge valid input mask target hno]
    simp
  | succ k ih =>
    intro input mask target hlev
    have hstep : ((k + 1 : Nat) : ℝ≥0∞) * ε = (k : ℝ≥0∞) * ε + ε := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    by_cases hle : informationLevel edge input mask e.horizon target ≤ k
    · calc voteProb μ e input mask target
        _ ≤ (k : ℝ≥0∞) * ε := ih input mask target hle
        _ = (k : ℝ≥0∞) * ε + 0 := (add_zero _).symm
        _ ≤ (k : ℝ≥0∞) * ε + ε := add_le_add le_rfl (by simp)
        _ = ((k + 1 : Nat) : ℝ≥0∞) * ε := hstep.symm
    · have hpos : 0 < informationLevel edge input mask e.horizon target := by omega
      rcases exists_laggard_in_clipped hn edge input mask e.horizon target hpos with
        ⟨laggard, _, hlag⟩
      have hlag_le : informationLevel edge
          (clipInput edge mask e.horizon target input)
          (clipMask edge mask e.horizon target) e.horizon laggard ≤ k := by
        omega
      have hclip_prob :
          voteProb μ e input mask target =
            voteProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) target := by
        unfold voteProb
        rw [voteEvent_clip e edge fixedEdge input mask target]
      calc voteProb μ e input mask target
        _ = voteProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) target := hclip_prob
        _ ≤ voteProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) laggard +
            disagreementProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) :=
          marginal_le μ e (clipInput edge mask e.horizon target input)
            (clipMask edge mask e.horizon target) target laggard
        _ ≤ (k : ℝ≥0∞) * ε + ε :=
          add_le_add
            (ih (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) laggard hlag_le)
            (bound (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target))
        _ = ((k + 1 : Nat) : ℝ≥0∞) * ε := hstep.symm

/-- Fixed-world unanimous-`true` upper bound at every process `v`. -/
theorem allTrueProb_le_informationLevel_mul (μ : Measure Ω)
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool)
    (fixedEdge : ∀ ω, (e.protocol ω).edge = edge)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε)
    (input : Fin n → Bool) (mask : Mask n) (v : Fin n) :
    allTrueProb μ e input mask ≤
      (informationLevel edge input mask e.horizon v : ℝ≥0∞) * ε :=
  (allTrueProb_le_voteProb μ e input mask v).trans
    (voteProb_le_informationLevel_mul μ e hn edge fixedEdge valid ε bound input mask v)

/-- Fixed-world unanimous-`true` upper bound at the minimum information level across
all processes. -/
theorem allTrueProb_le_minInformationLevel_mul (μ : Measure Ω)
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool)
    (fixedEdge : ∀ ω, (e.protocol ω).edge = edge)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε)
    (input : Fin n → Bool) (mask : Mask n) :
    allTrueProb μ e input mask ≤
      (minInformationLevel edge input mask e.horizon (by omega) : ℝ≥0∞) * ε :=
  allTrueProb_le_informationLevel_mul μ e hn edge fixedEdge valid ε bound input mask
    (minInformationNode edge input mask e.horizon (by omega))

end ProbabilisticBounds

end DistributedAlgorithms.CoordinationInformation

import DistributedAlgorithms.Omission

namespace DistributedAlgorithms.CausalClipping
open DistributedAlgorithms.Synchronous (Protocol)
open DistributedAlgorithms.Omission (Mask)

/-- Auxiliary backwards causal-cone computation by recursion on remaining rounds `rem`
from `time` to `time + rem`. -/
def inConeAux {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (target : Fin n) : Nat → Nat → Fin n → Bool
  | _, 0, node => decide (node = target)
  | time, rem + 1, node =>
    inConeAux edge mask target (time + 1) rem node ||
    (List.finRange n).any (fun v =>
      edge node v && mask time node v &&
      inConeAux edge mask target (time + 1) rem v)

/-- Backwards causal cone of `(horizon, target)` at `(time, node)`.
False beyond the horizon, contains only `target` at the horizon, and includes earlier
nodes that can reach the cone by waiting or along an enabled and open edge. -/
def inCone {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n) : Bool :=
  if time ≤ horizon then
    inConeAux edge mask target time (horizon - time) node
  else
    false

/-- Beyond the horizon, no node belongs to the causal cone. -/
theorem inCone_beyond {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n)
    (h : horizon < time) :
    inCone edge mask horizon target time node = false := by
  simp [inCone, Nat.not_le.mpr h]

/-- At the horizon, exactly the target node belongs to the causal cone. -/
theorem inCone_horizon {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target node : Fin n) :
    inCone edge mask horizon target horizon node = decide (node = target) := by
  simp [inCone, inConeAux]

/-- The target node belongs to its own causal cone at the horizon. -/
theorem inCone_target {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) :
    inCone edge mask horizon target horizon target = true := by
  rw [inCone_horizon]
  exact decide_eq_true rfl

/-- Backwards recurrence for the causal cone strictly before the horizon. -/
theorem inCone_step {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n)
    (h : time < horizon) :
    inCone edge mask horizon target time node =
      (inCone edge mask horizon target (time + 1) node ||
        (List.finRange n).any (fun v =>
          edge node v && mask time node v &&
          inCone edge mask horizon target (time + 1) v)) := by
  have hle : time ≤ horizon := by omega
  have hle1 : time + 1 ≤ horizon := by omega
  have hsub : horizon - time = (horizon - (time + 1)) + 1 := by omega
  simp only [inCone, hle, hle1, ite_true]
  rw [hsub]
  rfl

/-- Every point in the causal cone has time at most the horizon. -/
theorem inCone_le_horizon {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n)
    (h : inCone edge mask horizon target time node = true) :
    time ≤ horizon := by
  unfold inCone at h
  split at h
  · assumption
  · cases h

/-- Waiting backwards preserves causal-cone membership. -/
theorem inCone_pred_wait {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n)
    (h : inCone edge mask horizon target (time + 1) node = true) :
    inCone edge mask horizon target time node = true := by
  have hle : time + 1 ≤ horizon := inCone_le_horizon edge mask horizon target (time + 1) node h
  have hlt : time < horizon := by omega
  rw [inCone_step edge mask horizon target time node hlt, h]
  simp

/-- Stepping backwards along an enabled and open edge preserves causal-cone membership. -/
theorem inCone_pred_edge {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (u v : Fin n)
    (he : edge u v = true) (hm : mask time u v = true)
    (hv : inCone edge mask horizon target (time + 1) v = true) :
    inCone edge mask horizon target time u = true := by
  have hle : time + 1 ≤ horizon := inCone_le_horizon edge mask horizon target (time + 1) v hv
  have hlt : time < horizon := by omega
  rw [inCone_step edge mask horizon target time u hlt, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  exact ⟨v, List.mem_finRange v, by simp [he, hm, hv]⟩

/-- Clipped omission mask retaining exactly original open slots on enabled edges
whose recipient at `t + 1` lies in the causal cone. -/
def clipMask {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) : Mask n :=
  fun t u v =>
    mask t u v && edge u v && inCone edge mask horizon target (t + 1) v

/-- Clipped Boolean input keeping original inputs for time-0 causal-cone members
and replacing all other inputs with `false`. -/
def clipInput {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (input : Fin n → Bool) : Fin n → Bool :=
  fun v =>
    if inCone edge mask horizon target 0 v then input v else false

/-- Clipping the omission mask to the causal cone leaves the causal cone unchanged. -/
theorem inCone_clipMask {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n) :
    inCone edge (clipMask edge mask horizon target) horizon target time node =
      inCone edge mask horizon target time node := by
  by_cases hle : time ≤ horizon
  · have aux : ∀ rem t u, t ≤ horizon → horizon - t = rem →
        inCone edge (clipMask edge mask horizon target) horizon target t u =
          inCone edge mask horizon target t u := by
      intro rem
      induction rem with
      | zero =>
        intro t u ht hrem
        have hEq : t = horizon := by omega
        subst hEq
        rw [inCone_horizon, inCone_horizon]
      | succ r ih =>
        intro t u _ht hrem
        have hlt : t < horizon := by omega
        have ht1 : t + 1 ≤ horizon := by omega
        have hrem1 : horizon - (t + 1) = r := by omega
        rw [inCone_step edge (clipMask edge mask horizon target) horizon target t u hlt,
            inCone_step edge mask horizon target t u hlt]
        rw [ih (t + 1) u ht1 hrem1]
        apply congrArg (fun b => inCone edge mask horizon target (t + 1) u || b)
        apply congrArg (List.any (List.finRange n))
        funext v
        rw [ih (t + 1) v ht1 hrem1]
        simp only [clipMask]
        cases edge u v <;> cases mask t u v <;>
          cases inCone edge mask horizon target (t + 1) v <;> rfl
    exact aux (horizon - time) time node hle rfl
  · have hgt : horizon < time := by omega
    rw [inCone_beyond edge (clipMask edge mask horizon target) horizon target time node hgt,
        inCone_beyond edge mask horizon target time node hgt]

/-- Clipping the input and omission mask to the causal cone preserves protocol states
at every point `(time, node)` in the original cone. -/
theorem run_clip_inCone {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (target : Fin n)
    (time : Nat) (node : Fin n)
    (hcone : inCone p.edge mask horizon target time node = true) :
    Omission.run p (clipInput p.edge mask horizon target input)
      (clipMask p.edge mask horizon target) time node =
    Omission.run p input mask time node := by
  induction time generalizing node with
  | zero =>
    simp [Omission.run, clipInput, hcone]
  | succ t ih =>
    have hwait : inCone p.edge mask horizon target t node = true :=
      inCone_pred_wait p.edge mask horizon target t node hcone
    simp only [Omission.run, Omission.round]
    rw [ih node hwait]
    apply congrArg (p.update node (Omission.run p input mask t node))
    funext u
    simp only [Omission.delivery, Synchronous.delivery, clipMask]
    by_cases he : p.edge u node = true
    · by_cases hm : mask t u node = true
      · have hu : inCone p.edge mask horizon target t u = true :=
          inCone_pred_edge p.edge mask horizon target t u node he hm hcone
        simp [he, hm, hcone, ih u hu]
      · simp [hm]
    · simp [he]

/-- Causal-clipping invariance at `(horizon, target)` for any Boolean-input protocol. -/
theorem run_clip {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (target : Fin n) :
    Omission.run p (clipInput p.edge mask horizon target input)
      (clipMask p.edge mask horizon target) horizon target =
    Omission.run p input mask horizon target :=
  run_clip_inCone p input mask horizon target horizon target
    (inCone_target p.edge mask horizon target)

end DistributedAlgorithms.CausalClipping

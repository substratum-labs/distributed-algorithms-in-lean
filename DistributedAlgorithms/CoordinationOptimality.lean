import DistributedAlgorithms.RandomCoordinationLower
import DistributedAlgorithms.NetworkRandomProbability

namespace DistributedAlgorithms.RandomCoordinationLower
open Synchronous Omission
variable {n W : Nat} {S M : Type}

private theorem fraction_lower {w d k : Nat} (hw : 0 < w) (hd : 0 < d) (h : w ≤ d*k) :
    1/(d : Rat) ≤ (k : Rat)/w := by
  have dpos := Rat.natCast_pos.mpr hd
  have wpos := Rat.natCast_pos.mpr hw
  have dn := Rat.ne_of_gt dpos
  have wn := Rat.ne_of_gt wpos
  apply Rat.le_of_mul_le_mul_right (c := (d : Rat)) _ dpos
  apply Rat.le_of_mul_le_mul_right (c := (w : Rat)) _ wpos
  rw [Rat.div_mul_cancel dn,Rat.one_mul,Rat.mul_assoc,Rat.mul_comm (d : Rat) (w : Rat),← Rat.mul_assoc,Rat.div_mul_cancel wn]
  have cast := Rat.natCast_le_natCast.mpr h
  simpa [Rat.natCast_mul,Rat.mul_comm] using cast

/-- The existential input and mask are fixed outside the uniform tape experiment. -/
theorem weak_probability_lower (e : Experiment n W S M) (hn : 2 ≤ n) (hw : 0 < W)
    (valid : WeakValid e) (success : Reliable e) :
    ∃ input mask, 1 / ((e.horizon+1 : Nat) : Rat) ≤ (badCount e input mask : Rat) / W := by
  obtain ⟨x,m,h⟩ := weak_fixed_world e hn valid success
  exact ⟨x,m,fraction_lower hw (by omega) h⟩

theorem veto_probability_lower (e : Experiment n W S M) (hn : 2 ≤ n) (hw : 0 < W) (hr : 0 < e.horizon)
    (veto : Veto e) (success : Reliable e) :
    ∃ input mask, 1 / (e.horizon : Rat) ≤ (badCount e input mask : Rat) / W := by
  obtain ⟨x,m,h⟩ := veto_fixed_world e hn veto success
  exact ⟨x,m,fraction_lower hw hr h⟩

def completeThreshold (n r : Nat) : Experiment n r (NetworkRandomCoordination.LocalState n) (NetworkRandomCoordination.LocalState n) where
  protocol := fun c => NetworkRandomCoordination.machine n (c.val+1)
  output := fun _ _ s => NetworkRandomCoordination.decision s
  horizon := r

theorem completeThreshold_valid {n r} (hn : 2 ≤ n) : Reliable (completeThreshold n r) ∧ Veto (completeThreshold n r) :=
  ⟨fun c v => NetworkRandomCoordination.reliable_joint_success hn c v,
   fun x m c v w => NetworkRandomCoordination.zero_input_veto hn x m c v w⟩

theorem completeThreshold_cost (n r : Nat) (x : Fin n → Bool) (m : Mask n) :
    badCount (completeThreshold n r) x m = NetworkRandomCoordination.disagreementCount r x m := by
  unfold badCount NetworkRandomCoordination.disagreementCount
  congr 1; congr 1; funext c
  apply Bool.eq_iff_iff.mpr
  simp only [bad, decide_eq_true_eq, Bool.and_eq_true_iff, Bool.not_eq_true']
  let f := NetworkRandomCoordination.vote x m c
  change (∃ a b, f a ≠ f b) ↔ NetworkRandomCoordination.someYes f = true ∧ NetworkRandomCoordination.allYes f = false
  simp only [NetworkRandomCoordination.someYes, NetworkRandomCoordination.allYes, List.any_eq_true,
    List.all_eq_false, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a,b,diff⟩
    cases ha : f a <;> cases hb : f b <;> simp_all
    · exact ⟨⟨b,hb⟩,a,ha⟩
    · exact ⟨⟨a,ha⟩,b,hb⟩
  · rintro ⟨⟨a,ha⟩,b,hb⟩
    exact ⟨a,b,by simp [ha,hb]⟩

/-- For each fixed network size, the complete-network threshold experiment
attains 1/r, and no finite-uniform competitor with veto and reliable success
can keep disagreement strictly below it on every fixed input and mask. -/
theorem network_threshold_optimal {n r} (hn : 2 ≤ n) (hr : 0 < r) (dest : Fin n) :
    let threshold := completeThreshold n r
    (Reliable threshold ∧ Veto threshold) ∧
    (∀ x m, (badCount threshold x m : Rat) / r ≤ 1/(r : Rat)) ∧
    ((badCount threshold (fun _ => true) (NetworkRandomCoordination.lastTo r dest) : Rat) / r = 1/(r : Rat)) ∧
    ∀ {W : Nat} {S M : Type} (e : Experiment n W S M), 0 < W → e.horizon = r → Reliable e → Veto e →
      ∃ x m, 1/(r : Rat) ≤ (badCount e x m : Rat)/W := by
  refine ⟨completeThreshold_valid hn, ?_, ?_, ?_⟩
  · intro x m
    rw [completeThreshold_cost]
    exact NetworkRandomCoordination.disagreement_probability_le hn r hr x m
  · rw [completeThreshold_cost]
    exact NetworkRandomCoordination.tight_disagreement_probability hn r hr dest
  · intro W S M e hw time reliable veto
    obtain ⟨x,m,h⟩ := veto_probability_lower e hn hw (by omega) veto reliable
    exact ⟨x,m,by simpa only [time] using h⟩

end DistributedAlgorithms.RandomCoordinationLower

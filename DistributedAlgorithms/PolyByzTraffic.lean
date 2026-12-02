import DistributedAlgorithms.PolyByz
import DistributedAlgorithms.ConsistentTraffic

namespace DistributedAlgorithms.PolyByz
open ConsistentBroadcast
variable {n : Nat}

/-- Physical copies on all real origin/stage instances through absolute time t. -/
def traffic (w : Network n) (f t : Nat) : Nat :=
  ((List.range (f+1)).map fun s =>
    ((List.finRange n).map fun p =>
      let e := instanceFor w (s, fired w f s) p
      wireInits e t + wireEchoes e f (t - (2*s+1))).sum).sum

/-- A silent correct origin's instance never causes a correct ECHO. -/
theorem silent_wire_echoes (w : Network n) (f s t : Nat) (p : Fin n)
    (budget : count (fun q => !w.good q) ≤ f)
    (good : w.good p=true) (silent : fired w f s p=false) :
    wireEchoes (instanceFor w (s,fired w f s) p) f t = 0 := by
  rw [wire_echoes_eq,physical_echo_cost_eq]
  unfold echoCost count
  have empty : ∀ q, ((instanceFor w (s,fired w f s) p).good q &&
      (run (instanceFor w (s,fired w f s) p) f t).echoed q) = false := by
    intro q
    cases h : w.good q with
    | false => simp [instanceFor,h]
    | true =>
      have x := silent_honest (instanceFor w (s,fired w f s) p) f budget good silent t q h
      simp [instanceFor,h] at x ⊢
      exact x
  have eq : (fun q => (instanceFor w (s,fired w f s) p).good q &&
      (run (instanceFor w (s,fired w f s) p) f t).echoed q) = fun _ => false := by
    funext q; exact empty q
  rw [eq]
  simp

private theorem sum_bounded {α : Type} (xs : List α) (g : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, g x ≤ B) : (xs.map g).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, g y ≤ B := by intro y hy; exact h y (by simp [hy])
    have tail := ih ht
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Conservative unconditional measured traffic bound, including every stage/tag. -/
theorem traffic_polynomial (w : Network n) (f t : Nat) :
    traffic w f t ≤ (f+1) * (n * ((n-1) + n*(n-1))) := by
  unfold traffic
  apply Nat.le_trans (sum_bounded _ _ (n * ((n-1) + n*(n-1))) ?_) (by simp)
  intro s _
  apply Nat.le_trans (sum_bounded _ _ ((n-1) + n*(n-1)) ?_) (by simp)
  intro p _
  let e := instanceFor w (s,fired w f s) p
  have init := init_cost_bound e t
  have echo := physical_echo_cost_bound e f (t-(2*s+1))
  have countle : count e.good ≤ n := by
    have h := good_count_eq e.good
    omega
  have mul := Nat.mul_le_mul_right (n-1) countle
  change wireInits e t + wireEchoes e f (t-(2*s+1)) ≤ _
  rw [wire_inits_eq,wire_echoes_eq]
  omega

end DistributedAlgorithms.PolyByz

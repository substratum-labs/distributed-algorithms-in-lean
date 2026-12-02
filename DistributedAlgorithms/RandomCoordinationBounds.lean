import DistributedAlgorithms.RandomCoordination

/-! Exact probabilities from the local two-process protocol under a fixed omission mask. -/
namespace DistributedAlgorithms.RandomCoordination
open DistributedAlgorithms.Synchronous

private def informed (input : Fin 2 → Bool) (k : Nat) (v : Fin 2) (s : LocalState) : Prop :=
  s.own = input v ∧ s.peer = (if 0 < s.level then some (input (peer v)) else none) ∧
  s.key = (if v = 0 ∨ 0 < s.level then some k else none)

private theorem knowledge_invariant (input : Fin 2 → Bool) (k : Nat) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) : informed input k v (Omission.run (machine k) input mask t v) := by
  induction t generalizing v with
  | zero => simp [informed,Omission.run,machine]
  | succ t ih =>
    let s := Omission.run (machine k) input mask t
    have i0 := ih 0
    have i1 := ih 1
    change informed input k 0 (s 0) at i0
    change informed input k 1 (s 1) at i1
    obtain ⟨own0,peer0,key0⟩ := i0
    obtain ⟨own1,peer1,key1⟩ := i1
    change informed input k v (Omission.round (machine k) mask t s v)
    have casesV : v = 0 ∨ v = 1 := by omega
    rcases casesV with rfl | rfl
    · cases h : mask t 1 0
      · simpa [Omission.round, Omission.delivery, machine, Synchronous.delivery, peer,h] using (show informed input k 0 (s 0) from ih 0)
      · have pos : 0 < max (s 0).level ((s 1).level+1) := by omega
        simp_all [informed,Omission.round,Omission.delivery,Synchronous.delivery,machine,peer]
    · cases h : mask t 0 1
      · simpa [Omission.round, Omission.delivery, machine, Synchronous.delivery, peer,h] using (show informed input k 1 (s 1) from ih 1)
      · have pos : 0 < max (s 1).level ((s 0).level+1) := by omega
        by_cases seen : 0 < (s 1).level <;>
          simp_all [informed,Omission.round,Omission.delivery,Synchronous.delivery,machine,peer]

/-- A positive level witnesses both the true peer input and the installed threshold. -/
theorem positive_level_information (input : Fin 2 → Bool) (k : Nat) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) (pos : 0 < (Omission.run (machine k) input mask t v).level) :
    (Omission.run (machine k) input mask t v).peer = some (input (peer v)) ∧
    (Omission.run (machine k) input mask t v).key = some k := by
  obtain ⟨_,bit,key⟩ := knowledge_invariant input k mask t v
  exact ⟨by simpa [pos] using bit, by simpa [pos] using key⟩

theorem terminal_decision_iff (input : Fin 2 → Bool) (k : Nat) (hk : 0 < k)
    (mask : Omission.Mask 2) (t : Nat) (v : Fin 2) :
    decision (Omission.run (machine k) input mask t v) = true ↔
      input 0 = true ∧ input 1 = true ∧ k ≤ (Omission.run (machine k) input mask t v).level := by
  let s := Omission.run (machine k) input mask t v
  obtain ⟨own,other,key⟩ := knowledge_invariant input k mask t v
  change s.own = input v at own
  change s.peer = (if 0<s.level then some (input (peer v)) else none) at other
  change s.key = (if v=0 ∨ 0<s.level then some k else none) at key
  change decision s = true ↔ _ ∧ _ ∧ k ≤ s.level
  by_cases pos : 0<s.level
  · have hv : v=0 ∨ v=1 := by omega
    rcases hv with h|h <;> simp [decision, own,other,key,pos,peer,h,and_assoc,and_comm]
  · have no : ¬ k ≤ s.level := by omega
    simp [decision,other,pos,no]



/-- Exactly b of r uniform threshold indices satisfy c.val < b when b ≤ r. -/
theorem count_below {r b : Nat} (bound : b ≤ r) :
    ((List.finRange r).filter (fun c => decide (c.val < b))).length = b := by
  induction r generalizing b with
  | zero =>
    obtain rfl : b = 0 := by omega
    rfl
  | succ r ih =>
    rw [List.finRange_succ_last]
    simp only [List.filter_append,List.length_append,List.filter_map]
    by_cases h : b ≤ r
    · have no : ¬ r < b := by omega
      simpa [Function.comp_def, no, Fin.last, h] using ih h
    · obtain rfl : b = r+1 := by omega
      simp [List.filter_eq_self.mpr]

private theorem filter_interval_partition (xs : List (Fin r)) (a b : Nat) (h : a ≤ b) :
    (xs.filter (fun i => decide (i.val < a))).length +
        (xs.filter (fun i => decide (a ≤ i.val ∧ i.val < b))).length =
      (xs.filter (fun i => decide (i.val < b))).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp at ih
    by_cases lo : i.val < a
    · have hi : i.val < b := by omega
      simp [lo,hi,Nat.not_le_of_gt lo]; omega
    · by_cases hi : i.val < b <;> simp [lo,hi,Nat.le_of_not_gt lo] <;> omega

theorem count_interval {r a b : Nat} (lo : a ≤ b) (hi : b ≤ r) :
    ((List.finRange r).filter (fun i => decide (a ≤ i.val ∧ i.val < b))).length = b-a := by
  have part := filter_interval_partition (List.finRange r) a b lo
  rw [count_below (Nat.le_trans lo hi),count_below hi] at part
  omega

private theorem actual_vote (input : Fin 2 → Bool) (k : Nat) (hk : 0 < k)
    (mask : Omission.Mask 2) (r : Nat) (v : Fin 2) :
    decision (Omission.run (machine k) input mask r v) =
      decide (input 0 = true ∧ input 1 = true ∧
        k ≤ (if v = 0 then (levels mask r).1 else (levels mask r).2)) := by
  have h := terminal_decision_iff input k hk mask r v
  obtain ⟨l,rgt⟩ := level_simulation k input mask r
  have hv : v=0 ∨ v=1 := by omega
  rcases hv with rfl|rfl
  · rw [l] at h
    cases hb : decision (Omission.run (machine k) input mask r 0) <;> simp_all
  · rw [rgt] at h
    cases hb : decision (Omission.run (machine k) input mask r 1) <;> simp_all

/-- Exact counts in a uniform experiment. The same loss mask is used in every
coin run. The minimum level counts successful keys; their gap counts disagreements. -/
theorem exact_counts (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2) :
    let a := (levels mask r).1
    let b := (levels mask r).2
    jointCount r input mask = (if input 0 && input 1 then min a b else 0) ∧
    disagreementCount r input mask = (if input 0 && input 1 then max a b - min a b else 0) := by
  let a := (levels mask r).1
  let b := (levels mask r).2
  have ⟨ha,hb,_,_⟩ := levels_bounds mask r
  change a ≤ r at ha
  change b ≤ r at hb
  by_cases yes : input 0 = true ∧ input 1 = true
  · obtain ⟨v0,v1⟩ := yes
    have votes (i : Fin r) :
        decision (Omission.run (machine (i.val+1)) input mask r 0) = decide (i.val < a) ∧
        decision (Omission.run (machine (i.val+1)) input mask r 1) = decide (i.val < b) := by
      constructor <;> rw [actual_vote _ _ (by omega)] <;> simp [v0,v1,a,b,Nat.lt_iff_add_one_le]
    have joint (i : Fin r) : (decision (Omission.run (machine (i.val+1)) input mask r 0) &&
        decision (Omission.run (machine (i.val+1)) input mask r 1)) = decide (i.val < min a b) := by
      rw [(votes i).1,(votes i).2]; simp [Nat.lt_min]
    have gap (i : Fin r) : (decision (Omission.run (machine (i.val+1)) input mask r 0) !=
        decision (Omission.run (machine (i.val+1)) input mask r 1)) =
        decide (min a b ≤ i.val ∧ i.val < max a b) := by
      rw [(votes i).1,(votes i).2]
      by_cases x : i.val < a <;> by_cases y : i.val < b <;> simp [x,y] <;> omega
    simp only [jointCount,disagreementCount,joint,gap,v0,v1,Bool.and_self,ite_true]
    exact ⟨count_below (by omega), count_interval (by omega) (by omega)⟩
  · have no (i : Fin r) (v : Fin 2) :
        decision (Omission.run (machine (i.val+1)) input mask r v) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have ⟨x,y,_⟩ := (terminal_decision_iff input _ (by omega) mask r v).mp h
      exact yes ⟨x,y⟩
    have hb : (input 0 && input 1) = false := by simpa using yes
    simp [jointCount,disagreementCount,hb,no,List.filter_eq_nil_iff.mpr]

/-- For r positive there are r equiprobable choices. At most one disagrees. -/
theorem disagreement_count_le_one (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2) :
    disagreementCount r input mask ≤ 1 := by
  rw [(exact_counts r input mask).2]
  obtain ⟨_,_,h₀,h₁⟩ := levels_bounds mask r
  split <;> omega

private theorem full_levels (mask : Omission.Mask 2) (r : Nat)
    (full : ∀ t < r, mask t 1 0 = true ∧ mask t 0 1 = true) : levels mask r = (r,r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr := ih (fun t ht => full t (by omega))
    obtain ⟨l,q⟩ := full r (by omega)
    simp [levels,hr,l,q]

theorem reliable_joint_success (r : Nat) (coin : Fin r) (v : Fin 2) :
    decision (Omission.run (machine (coin.val+1)) (fun _ => true) Omission.allOpen r v) = true := by
  have full := full_levels Omission.allOpen r (fun _ _ => ⟨rfl,rfl⟩)
  rw [actual_vote _ _ (by omega)]
  simp [full, Nat.succ_le_of_lt coin.isLt]

/-- All peer slots are open up to the final round, which delivers only to node 1. -/
def lastOneWay (r : Nat) : Omission.Mask 2 :=
  fun t u v => decide (t+1 < r ∨ (t+1 = r ∧ u = 0 ∧ v = 1))

theorem tight_disagreement_count (r : Nat) (hr : 0 < r) :
    disagreementCount r (fun _ => true) (lastOneWay r) = 1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have full := full_levels (lastOneWay (d+1)) d (fun t ht => by
    simp [lastOneWay,show t+1 < d+1 by omega])
  have pair : levels (lastOneWay (d+1)) (d+1) = (d,d+1) := by
    simp [levels,full,lastOneWay]
  simp [(exact_counts _ _ _).2,pair]

/-- Finite uniform disagreement probability for the experiment of size r. -/
def disagreementProbability (r : Nat) (_hr : 0 < r) (input : Fin 2 → Bool)
    (mask : Omission.Mask 2) : Rat := (disagreementCount r input mask : Rat) / r

theorem disagreement_probability_le (r : Nat) (hr : 0 < r) (input : Fin 2 → Bool)
    (mask : Omission.Mask 2) : disagreementProbability r hr input mask ≤ 1 / (r : Rat) := by
  apply Rat.mul_le_mul_of_nonneg_right
  · exact Rat.natCast_le_natCast.mpr (disagreement_count_le_one r input mask)
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hr))

theorem tight_disagreement_probability (r : Nat) (hr : 0 < r) :
    disagreementProbability r hr (fun _ => true) (lastOneWay r) = 1 / (r : Rat) := by
  simp [disagreementProbability,tight_disagreement_count r hr]

/-- A zero private input prevents every node from deciding one, for every coin. -/
theorem zero_input_veto (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (coin : Fin r) (v w : Fin 2) (hz : input w = false) :
    observe r (coin.val+1) input mask r v = some false := by
  have hnot : decision (Omission.run (machine (coin.val+1)) input mask r v) ≠ true := by
    intro yes
    obtain ⟨i,j,_⟩ := (terminal_decision_iff input _ (by omega) mask r v).mp yes
    have hw : w=0 ∨ w=1 := by omega
    rcases hw with rfl|rfl <;> simp_all
  simp [observe,Bool.eq_false_iff.mpr hnot]

end DistributedAlgorithms.RandomCoordination

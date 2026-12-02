import DistributedAlgorithms.PolyByzTraffic

namespace DistributedAlgorithms.PolyByz
open ConsistentBroadcast
variable {n : Nat}

/-- Honest nonself copies attributable to one origin and one designated stage. -/
def tagCost (w : Network n) (f time s : Nat) (p : Fin n) : Nat :=
  let e := instanceFor w (s,fired w f s) p
  wireInits e time + wireEchoes e f (time - (2*s+1))

def trafficBearing (w : Network n) (f time : Nat) : Nat :=
  ((List.finRange n).map fun p =>
    (List.range (f+1)).countP (fun s => decide (0 < tagCost w f time s p))).sum

private theorem sum_add (xs : List α) (a b : α → Nat) :
    (xs.map (fun x => a x + b x)).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem exchange (xs : List α) (ys : List β) (g : α → β → Nat) :
    (xs.map (fun x => (ys.map (g x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => g x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_add]

private theorem sum_mono (xs : List α) (a b : α → Nat) (le : ∀ x ∈ xs, a x ≤ b x) :
    (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (le x (by simp)) (ih (fun y m => le y (by simp [m])))

private theorem sum_mul (xs : List α) (a : α → Nat) (B : Nat) :
    (xs.map (fun x => a x * B)).sum = (xs.map a).sum * B := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [Nat.add_mul,ih]

theorem tag_bound (w : Network n) (f time s : Nat) (p : Fin n) :
    tagCost w f time s p ≤ (count w.good+1)*(n-1) := by
  let e := instanceFor w (s,fired w f s) p
  have init := init_cost_bound e time
  have echo := physical_echo_cost_bound e f (time-(2*s+1))
  change wireInits e time + wireEchoes e f _ ≤ _
  rw [wire_inits_eq,wire_echoes_eq]
  change physicalEchoCost e f _ ≤ count w.good * (n-1) at echo
  rw [Nat.succ_mul (count w.good) (n-1)]
  omega

private theorem sum_by_bearing (xs : List α) (a : α → Nat) (B : Nat) (bound : ∀ x ∈ xs, a x≤B) :
    (xs.map a).sum ≤ xs.countP (fun x => decide (0<a x)) * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := bound x (by simp)
    have t := ih (fun y m => bound y (by simp [m]))
    by_cases positive : 0<a x <;> simp [positive,Nat.add_mul] <;> omega

theorem traffic_by_bearing (w : Network n) (f t : Nat) :
    traffic w f t ≤ trafficBearing w f t * ((count w.good+1)*(n-1)) := by
  let xs := List.range (f+1)
  let ys := List.finRange n
  let B := (count w.good+1)*(n-1)
  change (xs.map (fun s => (ys.map (tagCost w f t s)).sum)).sum ≤ _
  rw [exchange xs ys]
  calc
    _ ≤ (ys.map (fun p => xs.countP (fun s => decide (0 < tagCost w f t s p)) * B)).sum :=
      sum_mono ys _ _ (fun p _ => sum_by_bearing xs _ B (fun s _ => tag_bound w f t s p))
    _ = _ := sum_mul ys _ B

private theorem not_bearing (w : Network n) (f t s : Nat) (p : Fin n) (gp : w.good p=true)
    (budget : count (fun p => !w.good p)≤f) (silent : fired w f s p=false) :
    tagCost w f t s p=0 := by
  simp only [tagCost]
  rw [silent_wire_echoes _ _ _ _ _ budget gp silent,wire_inits_eq,init_cost_silent _ _ silent]

private theorem at_most_one_stage (w : Network n) (f : Nat) (p : Fin n) (gp : w.good p=true)
    (test : Nat → Bool) (fires_of : ∀ i, test i=true → fired w f i p=true) :
    (List.range (f+1)).countP test ≤ 1 := by
  let hits := (List.range (f+1)).filter test
  have fires (i) (m : i ∈ hits) := fires_of i (List.mem_filter.mp m).2
  rw [List.countP_eq_length_filter]
  change hits.length ≤ 1
  by_cases any : ∃ i, i∈hits
  · obtain ⟨i,mem⟩ := any
    have time (k) (m : k ∈ hits) : k≤f := by
      have := List.mem_range.mp (List.mem_filter.mp m).1
      omega
    have sub : hits ⊆ [i] := by
      intro j mj
      have fi := fires i mem
      have fj := fires j mj
      by_cases eq : j=i
      · simp [eq]
      · rcases Nat.lt_or_gt_of_ne eq with lt | gt
        · have := honest_at_most_once w f j i p gp lt (time i mem) fj; simp_all
        · have := honest_at_most_once w f i j p gp gt (time j mj) fi; simp_all
    have nd : hits.Nodup := List.nodup_range.filter _
    simpa using nd.length_le_of_subset sub
  · have empty := List.eq_nil_iff_forall_not_mem.mpr (fun i m => any ⟨i,m⟩)
    simp [show hits=[] from empty]

private theorem bearing_per_honest (w : Network n) (f t : Nat) (p : Fin n) (gp : w.good p=true)
    (budget : count (fun p => !w.good p)≤f) :
    (List.range (f+1)).countP (fun s => decide (0<tagCost w f t s p)) ≤ 1 := by
  apply at_most_one_stage w f p gp
  intro i hit
  have pos := of_decide_eq_true hit
  cases yes : fired w f i p with
  | true => rfl
  | false => simp [not_bearing w f t i p gp budget yes] at pos

/-- All protocol-directed high-level calls from honest origins, including local-only broadcasts. -/
def honestCalls (w : Network n) (f : Nat) : Nat :=
  ((List.finRange n).map fun p => if w.good p then
    (List.range (f+1)).countP (fun i => fired w f i p) else 0).sum

theorem honest_calls_bound (w : Network n) (f : Nat) : honestCalls w f ≤ count w.good := by
  have tally (xs : List (Fin n)) :
      (xs.map (fun p => if w.good p then (List.range (f+1)).countP (fun i => fired w f i p) else 0)).sum
      ≤ xs.countP w.good := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      cases gp : w.good p with
      | false => simpa [gp] using ih
      | true =>
        have once := at_most_one_stage w f p gp (fun i => fired w f i p) (fun _ h => h)
        simp [gp]; omega
  exact tally _

theorem bearing_bound (w : Network n) (f t : Nat) (budget : count (fun p => !w.good p)≤f) :
    trafficBearing w f t ≤ count w.good + count (fun p => !w.good p)*(f+1) := by
  have cap (p : Fin n) : (List.range (f+1)).countP (fun s => decide (0<tagCost w f t s p)) ≤
      if w.good p then 1 else f+1 := by
    cases h : w.good p with
    | true => exact bearing_per_honest w f t p h budget
    | false => simpa [h] using (List.countP_le_length (l:=List.range (f+1))
          (p:=fun s => decide (0<tagCost w f t s p)))
  have total (xs : List (Fin n)) : (xs.map (fun p => if w.good p then 1 else f+1)).sum =
      xs.countP w.good + xs.countP (fun p => !w.good p)*(f+1) := by
    induction xs with
    | nil => simp
    | cons p xs ih => cases h : w.good p <;> simp [h,ih,Nat.add_mul] <;> omega
  unfold trafficBearing
  exact Nat.le_trans (sum_mono (List.finRange n) _ _ (fun p _ => cap p)) (Nat.le_of_eq (total _))

/-- The unconditional bound charges every faulty-origin stage separately. -/
theorem traffic_by_faults (w : Network n) (f t m : Nat)
    (faults : count (fun p => !w.good p)=m) (budget : m≤f) :
    traffic w f t ≤ ((n-m)+m*(f+1))*((n-m+1)*(n-1)) := by
  have enough : count (fun p => !w.good p)≤f := faults ▸ budget
  have tally := good_count_eq w.good
  have h : count w.good = n-m := by omega
  have le := bearing_bound w f t enough
  rw [h,faults] at le
  simpa [h] using Nat.le_trans (traffic_by_bearing w f t)
    (Nat.mul_le_mul_right ((count w.good+1)*(n-1)) le)

theorem traffic_cubic_if_bearing (w : Network n) (f t : Nat)
    (tags : trafficBearing w f t ≤ n) : traffic w f t ≤ n*((n+1)*(n-1)) := by
  have pop := good_count_eq w.good
  exact Nat.le_trans (traffic_by_bearing w f t)
    (Nat.mul_le_mul tags (Nat.mul_le_mul_right _ (by omega)))
end DistributedAlgorithms.PolyByz

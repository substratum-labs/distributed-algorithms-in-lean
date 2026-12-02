import DistributedAlgorithms.NetworkRandomKnowledge
import DistributedAlgorithms.RandomCoordinationBounds

namespace DistributedAlgorithms.NetworkRandomCoordination

/-- Use a fixed reference input and key to read the mask-dependent heights.
heights_independent proves these are the actual levels for every sampled key. -/
def finishLevel {n} (m : Omission.Mask n) (r : Nat) (v : Fin n) :=
  (states 1 (fun _ => false) m r v).level

private theorem values_nonempty {n} (hn : 2 ≤ n) (f : Fin n → Nat) : (List.map f (List.finRange n)) ≠ [] :=
  List.ne_nil_of_mem (List.mem_map.mpr ⟨⟨0,by omega⟩,List.mem_finRange _,rfl⟩)

def low {n} (hn : 2 ≤ n) (f : Fin n → Nat) := ((List.finRange n).map f).min (values_nonempty hn f)
def high {n} (hn : 2 ≤ n) (f : Fin n → Nat) := ((List.finRange n).map f).max (values_nonempty hn f)

private theorem extremes {n} (hn : 2 ≤ n) (f : Fin n → Nat) :
    (∃ i, f i = low hn f) ∧ (∃ j, f j = high hn f) ∧ ∀ v, low hn f ≤ f v ∧ f v ≤ high hn f := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (List.min_mem (values_nonempty hn f))
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.max_mem (values_nonempty hn f))
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,fun v => ?_⟩
  have mem := List.mem_map.mpr (⟨v,List.mem_finRange _,rfl⟩ : ∃ a ∈ List.finRange n, f a = f v)
  exact ⟨List.min_le_of_mem mem,List.le_max_of_mem mem⟩

def allYes {n} (f : Fin n → Bool) := (List.finRange n).all f
def someYes {n} (f : Fin n → Bool) := (List.finRange n).any f

private theorem all_yes {n} (f : Fin n → Bool) : allYes f = true ↔ ∀ v, f v = true := by simp [allYes]
private theorem some_yes {n} (f : Fin n → Bool) : someYes f = true ↔ ∃ v, f v = true := by simp [someYes]

/-- Actual terminal votes for one specific sampled key. -/
def vote {n r} (x : Fin n → Bool) (m : Omission.Mask n) (c : Fin r) (v : Fin n) :=
  decision (states (c.val+1) x m r v)

def jointCount {n} (r : Nat) (x : Fin n → Bool) (m : Omission.Mask n) :=
  ((List.finRange r).filter (fun c => allYes (vote x m c))).length

/-- A disagreement requires at least one positive and at least one negative vote. -/
def disagreementCount {n} (r : Nat) (x : Fin n → Bool) (m : Omission.Mask n) :=
  ((List.finRange r).filter (fun c => someYes (vote x m c) && !allYes (vote x m c))).length

theorem vote_iff {n r} (hn : 2 ≤ n) (x : Fin n → Bool) (m : Omission.Mask n) (c : Fin r) (v : Fin n) :
    vote x m c v = true ↔ allYes x = true ∧ c.val < finishLevel m r v := by
  rw [vote,decision_iff hn _ (by omega),all_yes,(heights_independent (c.val+1) 1 x (fun _ => false) m r v).1]
  rfl

theorem exact_counts {n} (hn : 2 ≤ n) (r : Nat) (x : Fin n → Bool) (m : Omission.Mask n) :
    let f := finishLevel m r
    jointCount r x m = (if allYes x then low hn f else 0) ∧
      disagreementCount r x m = (if allYes x then high hn f - low hn f else 0) := by
  let f := finishLevel m r
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,bounds⟩ := extremes hn f
  have cap : high hn f ≤ r := hv ▸ level_le_round hn 1 (fun _ => false) m r v
  have order : low hn f ≤ high hn f := hv ▸ (bounds v).1
  by_cases yes : allYes x = true
  · have each (c : Fin r) (j : Fin n) : vote x m c j = true ↔ c.val < f j := by
      simpa [yes,f] using vote_iff hn x m c j
    have all (c : Fin r) : allYes (vote x m c) = decide (c.val < low hn f) := by
      apply Bool.eq_iff_iff.mpr
      rw [all_yes,decide_eq_true_eq]
      exact ⟨fun h => hu ▸ (each c u).mp (h u), fun h j => (each c j).mpr (Nat.lt_of_lt_of_le h (bounds j).1)⟩
    have any (c : Fin r) : someYes (vote x m c) = decide (c.val < high hn f) := by
      apply Bool.eq_iff_iff.mpr
      rw [some_yes,decide_eq_true_eq]
      constructor
      · rintro ⟨j,hit⟩; exact Nat.lt_of_lt_of_le ((each c j).mp hit) (bounds j).2
      · intro h; exact ⟨v,(each c v).mpr (hv.symm ▸ h)⟩
    have gap (c : Fin r) : (someYes (vote x m c) && !allYes (vote x m c)) =
        decide (low hn f ≤ c.val ∧ c.val < high hn f) := by
      rw [all,any]; by_cases a : c.val < low hn f <;> by_cases b : c.val < high hn f <;> simp [a,b] <;> omega
    constructor
    · simp only [jointCount,all,yes,ite_true]
      exact RandomCoordination.count_below (Nat.le_trans order cap)
    · simp only [disagreementCount,gap,yes,ite_true]
      exact RandomCoordination.count_interval order cap
  · have no (c : Fin r) (v : Fin n) : vote x m c v = false :=
      Bool.eq_false_iff.mpr (fun hit => yes ((vote_iff hn x m c v).mp hit).1)
    have empty (c : Fin r) : someYes (vote x m c) = false := by simp [someYes,funext (no c)]
    have fail (c : Fin r) : allYes (vote x m c) = false := by
      apply Bool.eq_false_iff.mpr; intro h; simpa [no] using (all_yes _).mp h u
    simp [jointCount,disagreementCount,yes,fail,empty,List.filter_eq_nil_iff.mpr]

def disagreementProbability {n} (r : Nat) (_hr : 0 < r) (x : Fin n → Bool) (m : Omission.Mask n) : Rat :=
  (disagreementCount r x m : Rat) / r

theorem disagreement_probability_le {n} (hn : 2 ≤ n) (r : Nat) (hr : 0 < r) (x : Fin n → Bool)
    (m : Omission.Mask n) : disagreementProbability r hr x m ≤ 1/(r : Rat) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,_⟩ := extremes hn (finishLevel m r)
  have near := levels_spread hn 1 (fun _ => false) m r v u
  change finishLevel m r v ≤ finishLevel m r u + 1 at near
  rw [hu,hv] at near
  have small : disagreementCount r x m ≤ 1 := by rw [(exact_counts hn r x m).2]; split <;> omega
  apply Rat.mul_le_mul_of_nonneg_right
  · exact Rat.natCast_le_natCast.mpr small
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hr))

theorem reliable_joint_success {n r} (hn : 2 ≤ n) (c : Fin r) (v : Fin n) :
    vote (fun _ => true) Omission.allOpen c v = true := by
  apply (vote_iff hn _ _ _ _).mpr
  refine ⟨(all_yes _).mpr (by simp),?_⟩
  unfold finishLevel
  rw [full_round_levels hn _ _ _ r (by simp [Omission.allOpen])]
  exact c.isLt

theorem zero_input_veto {n r} (hn : 2 ≤ n) (x : Fin n → Bool) (m : Omission.Mask n) (c : Fin r)
    (v w : Fin n) (zero : x w = false) : vote x m c v = false := by
  apply Bool.eq_false_iff.mpr; intro yes
  have h := (all_yes x).mp ((vote_iff hn x m c v).mp yes).1 w
  simp_all

/-- In the last round only the designated recipient still hears its peers. -/
def lastTo {n} (r : Nat) (dest : Fin n) : Omission.Mask n :=
  fun t _ v => decide (t+1 < r ∨ (t+1 = r ∧ v=dest))

theorem tight_levels {n} (hn : 2 ≤ n) (d : Nat) (dest v : Fin n) :
    finishLevel (lastTo (d+1) dest) (d+1) v = if v = dest then d+1 else d := by
  let m := lastTo (d+1) dest
  let x := fun _ : Fin n => false
  have old (j : Fin n) : (states 1 x m d j).level = d := by
    apply full_round_levels hn
    intro t ht u w _; simp [m,lastTo,show t+1 < d+1 by omega]
  change (states 1 x m (d+1) v).level = _
  by_cases eq : v=dest
  · subst v; rw [ite_eq_left rfl]
    exact level_from_all hn _ _ _ _ _ old (fun j _ => by simp [m,lastTo])
  · rw [ite_eq_right eq]
    refine Nat.le_antisymm (missed_round_bound hn _ _ _ _ _ (fun j _ => by simp [m,lastTo,eq])) ?_
    exact Nat.le_trans (Nat.le_of_eq (old v).symm) (level_monotone_step n 1 x m d v)

theorem tight_disagreement_probability {n} (hn : 2 ≤ n) (r : Nat) (hr : 0 < r) (dest : Fin n) :
    disagreementProbability r hr (fun _ => true) (lastTo r dest) = 1/(r : Rat) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  let f := finishLevel (lastTo (d+1) dest) (d+1)
  obtain ⟨u,ne⟩ := other_exists hn dest
  obtain ⟨⟨l,hl⟩,⟨h,hh⟩,range⟩ := extremes hn f
  have low' : f u = d := by simpa [f,ne] using tight_levels hn d dest u
  have high' : f dest = d+1 := by simpa [f] using tight_levels hn d dest dest
  have hl' : d ≤ f l := by dsimp [f]; rw [tight_levels hn]; split <;> omega
  have hh' : f h ≤ d+1 := by dsimp [f]; rw [tight_levels hn]; split <;> omega
  have lo : low hn f = d := by have := (range u).1; omega
  have hi : high hn f = d+1 := by have := (range dest).2; omega
  have hits := (exact_counts hn (d+1) (fun _ => true) (lastTo (d+1) dest)).2
  have all : allYes (fun _ : Fin n => true) = true := (all_yes _).mpr (by simp)
  change disagreementCount _ _ _ = (if allYes _ then high hn f - low hn f else 0) at hits
  simp [all,lo,hi] at hits
  simp [disagreementProbability,hits]

end DistributedAlgorithms.NetworkRandomCoordination

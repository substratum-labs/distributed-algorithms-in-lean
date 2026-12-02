import Mathlib.Data.Finset.Lattice.Fold
import DistributedAlgorithms.MutualExclusion.Dijkstra

/-! Process-task fairness on the projected protocol path. End-of-word
padding repeats only states. In particular it never supplies a task event. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
open IOA
variable {n : Nat} {c : Convention} {r : Run n}

def ScanOK (c : Convention) (n : Nat) := 2 ≤ n ∨ c = .vacuous

private theorem check_incomplete {c} (ok : ScanOK c n) {i o : Fin n} {f p e q v}
    (m : Move c i o f p e q v) (prior : ∀ S, p = .check S → S ≠ Finset.univ) {S} (h : q = .check S) : S ≠ Finset.univ := by
  cases m <;> simp_all [beginScan]
  split at h <;> simp_all
  subst S
  intro full
  have size := congrArg Finset.card full
  simp at size
  rcases ok with peers | rfl <;> simp_all; omega

theorem scan_ready (legal : Legal c r) (ok : ScanOK c n) (k i S)
    (h : (r.stateAt k).pc i = .check S) : S ≠ Finset.univ := by
  induction k generalizing S with
  | zero => obtain ⟨o,ho⟩ := legal.start; simp [Path.stateAt,ho,initial] at h
  | succ k ih =>
    cases he : r.events.get? k with
    | none => exact ih _ (by simpa [Path.stateAt,he] using h)
    | some x =>
      obtain ⟨⟨j,e⟩,t⟩ := x
      have st := legal.event k _ t he
      simp only [Path.stateAt,he] at h
      by_cases eq : i = j
      · subst j; exact check_incomplete ok st.1 ih h
      · exact ih _ ((st.2 i eq).symm.trans h)

def performed (r : Run n) (k : Nat) := (r.events.get? k).map Prod.fst

theorem occurs_iff {k i e} : Occurs r k i e ↔ performed r k = some (i,e) := by
  cases h : r.events.get? k with
  | none => simp [Occurs,performed,h]
  | some x => obtain ⟨⟨j,b⟩,s⟩ := x; simp [Occurs,performed,h]

abbrev Now (r : Run n) (k : Nat) (i : Fin n) := (r.stateAt k).pc i

/-- Frame steps include an absent word position at a finite endpoint. -/
theorem local_view (legal : Legal c r) (k i) :
    Now r (k+1) i = Now r k i ∨
    ∃ e, performed r k = some (i,e) ∧
      Move c i (r.stateAt k).turn (fun j => (Now r k j).flag)
        (Now r k i) e (Now r (k+1) i) (r.stateAt (k+1)).turn := by
  cases he : r.events.get? k with
  | none => exact .inl (by simp [Now,Path.stateAt,he])
  | some x =>
    obtain ⟨⟨j,e⟩,t⟩ := x
    have st := legal.event k _ t he
    by_cases eq : i = j
    · subst j
      exact .inr ⟨e,by simp [performed,he],by simpa [Now,Path.stateAt,he] using st.1⟩
    · exact .inl (by simpa [Now,Path.stateAt,he] using st.2 i eq)

theorem actual_move (legal : Legal c r) {k i e} (act : performed r k = some (i,e)) :
    Move c i (r.stateAt k).turn (fun j => (Now r k j).flag)
      (Now r k i) e (Now r (k+1) i) (r.stateAt (k+1)).turn := by
  obtain ⟨t,ht⟩ := occurs_iff.mpr act
  simpa [Now,Path.stateAt,ht] using (legal.event _ _ _ ht).1

theorem turn_view (legal : Legal c r) (k) :
    (r.stateAt (k+1)).turn = (r.stateAt k).turn ∨
    ∃ i, performed r k = some (i,.writeTurn) ∧ Now r k i = .setTurn ∧
      (r.stateAt (k+1)).turn = i := by
  cases he : r.events.get? k with
  | none => exact .inl (by simp [Path.stateAt,he])
  | some x =>
    obtain ⟨⟨i,e⟩,t⟩ := x
    have aux {o : Fin n} {f p e q v} (m : Move c i o f p e q v) :
        v = o ∨ e = .writeTurn ∧ p = .setTurn ∧ v = i := by cases m <;> simp
    rcases aux (legal.event k _ t he).1 with eq | ⟨he',hp,hv⟩
    · exact .inl (by simpa [Path.stateAt,he] using eq)
    · exact .inr ⟨i,by simpa [performed,he] using he',hp,by simpa [Path.stateAt,he] using hv⟩

theorem local_enabled {s : State n} {i : Fin n}
    (active : Active (s.pc i).region)
    (ready : ∀ S, s.pc i = .check S → S ≠ Finset.univ) : Enabled c s i := by
  have lift {e q v} (own : Event.localTask e)
      (m : Move c i s.turn (fun j => (s.pc j).flag) (s.pc i) e q v) : Enabled c s i :=
    ⟨e,⟨v,Function.update s.pc i q⟩,own,by simpa using m,fun _ ne => Function.update_of_ne ne ..⟩
  cases hp : s.pc i with
  | remainder | critical => simp [hp,PC.region,Active] at active
  | set1 b => apply lift (e := .writeFlag .one) trivial; rw [hp]; constructor
  | testTurn =>
    by_cases h : s.turn = i
    · apply lift (e := .readTurn) trivial; rw [hp]; exact .mine h
    · apply lift (e := .readTurn) trivial; rw [hp]; exact .other h
  | testFlag j =>
    by_cases h : (s.pc j).flag = .zero
    · apply lift (e := .readFlag j) trivial; rw [hp]; exact .free j h
    · apply lift (e := .readFlag j) trivial; rw [hp]; exact .busy j h
  | setTurn => apply lift (e := .writeTurn) trivial; rw [hp]; constructor
  | set2 => apply lift (e := .writeFlag .two) trivial; rw [hp]; constructor
  | check S =>
    obtain ⟨j,hj⟩ := show ∃ j, j ∉ S by
      by_contra! all
      exact ready S hp (Finset.eq_univ_of_forall all)
    by_cases hit : (s.pc j).flag = .two
    · apply lift (e := .readFlag j) trivial; rw [hp]; exact .collision S j hj hit
    by_cases full : insert j S = Finset.univ
    · apply lift (e := .readFlag j) trivial; rw [hp]; exact .last S j hj hit full
    · apply lift (e := .readFlag j) trivial; rw [hp]; exact .more S j hj hit full
  | leaveTry => apply lift (e := .output .grant) trivial; rw [hp]; constructor
  | reset => apply lift (e := .writeFlag .zero) trivial; rw [hp]; constructor
  | leaveExit => apply lift (e := .output .done) trivial; rw [hp]; constructor

theorem active_enabled (legal : Legal c r) (ok : ScanOK c n) {k i}
    (active : Active (Now r k i).region) : Enabled c (r.stateAt k) i :=
  local_enabled active (scan_ready legal ok k i)

def Tail (P : Nat → Prop) := ∃ k, ∀ l ≥ k, P l

theorem Tail.and {P Q : Nat → Prop} (p : Tail P) (q : Tail Q) : Tail (fun l => P l ∧ Q l) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  exact ⟨max a b,fun l h => ⟨ha l ((le_max_left ..).trans h),hb l ((le_max_right ..).trans h)⟩⟩

theorem Tail.map {P Q : Nat → Prop} (p : Tail P) (h : ∀ l, P l → Q l) : Tail Q := by
  obtain ⟨k,hk⟩ := p
  exact ⟨k,fun l hl => h l (hk l hl)⟩

theorem tail_all {P : Fin n → Nat → Prop} (each : ∀ i, Tail (P i)) : Tail (fun l => ∀ i, P i l) := by
  classical
  choose k hk using each
  exact ⟨Finset.univ.sup k,fun l hl i => hk i l ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans hl)⟩

/-- Select the least value attained on a nonincreasing suffix. -/
theorem rank_constant (w : Nat → Nat) (desc : Tail (fun k => w (k+1) ≤ w k)) :
    ∃ v, Tail (fun k => w k = v) := by
  obtain ⟨b,hb⟩ := desc
  let P v := ∃ k ≥ b, w k = v
  have ex : ∃ v, P v := ⟨_,b,le_rfl,rfl⟩
  classical
  obtain ⟨k,bk,hk⟩ := Nat.find_spec ex
  refine ⟨_,k,fun l kl => le_antisymm (?_ : w l ≤ Nat.find ex) (Nat.find_min' ex ⟨l,bk.trans kl,rfl⟩)⟩
  induction kl with
  | refl => exact hk.le
  | step h ih => exact (hb _ (bk.trans h)).trans ih

/-- A constant suffix rank cannot fall on the next scheduled process step.
This turns strict decreases on process actions into a suffix of rank zero. -/
theorem fair_rank (fair : Fair c r) (i : Fin n) (w : PC n → Nat)
    (desc : Tail (fun k => w (Now r (k+1) i) ≤ w (Now r k i)))
    (enabled : Tail (fun k => w (Now r k i) ≠ 0 → Enabled c (r.stateAt k) i))
    (drop : Tail (fun k => ∀ e, performed r k = some (i,e) → e.localTask →
      w (Now r k i) ≠ 0 → w (Now r (k+1) i) < w (Now r k i))) :
    Tail (fun k => w (Now r k i) = 0) := by
  obtain ⟨v,stable⟩ := rank_constant (fun k => w (Now r k i)) desc
  by_cases zero : v = 0
  · simpa [zero] using stable
  obtain ⟨b,hb⟩ := (stable.and enabled).and drop
  obtain ⟨k,bk,e,own,act⟩ := fair i b (fun k bk => (hb k bk).1.2 (by rwa [(hb k bk).1.1]))
  have lt := (hb k bk).2 e (occurs_iff.mp act) own (by rwa [(hb k bk).1.1])
  rw [(hb k bk).1.1,(hb (k+1) (by omega)).1.1] at lt
  omega

end DistributedAlgorithms.MutualExclusion.Dijkstra

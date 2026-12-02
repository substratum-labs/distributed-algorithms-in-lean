import DistributedAlgorithms.MutualExclusion.DijkstraFair

/-! The untimed progress argument for Theorem 10.6. Every suffix condition
below is obtained from the initial obligation and the actual fair execution. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra
open IOA
variable {n : Nat} {c : Convention} {r : Run n}

def Emits (r : Run n) (k : Nat) (b : Reply) := ∃ i, Occurs r k i (.output b)

private def Allowed (r : Run n) (k : Nat) (i : Fin n) (p : PC n) (e : Event n) :=
  p = Now r k i ∧ performed r k = some (i,e)

def Desc (w : PC n → Nat) (p : PC n) (e : Event n) (q : PC n) :=
  w q ≤ w p ∧ (e.localTask → w p ≠ 0 → w q < w p)

private theorem ranked (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    (i : Fin n) (w : PC n → Nat)
    (active : Tail (fun k => w (Now r k i) ≠ 0 → Active (Now r k i).region))
    (moves : Tail (fun k => ∀ {p e q v}, Allowed r k i p e →
      Move c i (r.stateAt k).turn (fun j => (Now r k j).flag) p e q v → Desc w p e q)) :
    Tail (fun k => w (Now r k i) = 0) := by
  apply fair_rank fair i w
  · apply moves.map
    intro k hm
    rcases local_view legal k i with eq | ⟨e,act,m⟩
    · rw [eq]
    · exact (hm ⟨rfl,act⟩ m).1
  · exact active.map fun _ h nz => active_enabled legal ok (h nz)
  · exact moves.map fun _ h _ act => (h ⟨rfl,act⟩ (actual_move legal act)).2

private def exitWeight : PC n → Nat | .reset => 2 | .leaveExit => 1 | _ => 0

/-- An exiting actor emits rem even if every other environment withholds input. -/
theorem exit_progress (legal : Legal c r) (fair : Fair c r) {k i}
    (exiting : (Now r k i).region = .exit) : ∃ l ≥ k, Occurs r l i (.output .done) := by
  by_contra! never
  have pos : ∀ l ≥ k, exitWeight (Now r l i) ≠ 0 := by
    intro l le
    induction le with
    | refl => cases hp : Now r k i <;> simp_all [PC.region,exitWeight]
    | @step l le ih =>
      rcases local_view legal l i with eq | ⟨e,act,m⟩
      · rwa [eq]
      have nd : e ≠ .output .done := fun h => never l le (occurs_iff.mpr (h ▸ act))
      generalize Now r l i = p at ih m
      generalize Now r (l+1) i = q at m ⊢
      generalize (r.stateAt (l+1)).turn = v at m
      cases m <;> simp_all [exitWeight]
  have down : Tail (fun l => exitWeight (Now r (l+1) i) ≤ exitWeight (Now r l i)) := by
    refine ⟨k, fun l le => ?_⟩
    rcases local_view legal l i with eq | ⟨e,act,m⟩
    · rw [eq]
    have h := pos l le
    generalize Now r l i = p at h m ⊢
    generalize Now r (l+1) i = q at m ⊢
    generalize (r.stateAt (l+1)).turn = v at m
    cases m <;> simp_all [exitWeight]
  obtain ⟨b,hb⟩ := fair_rank fair i exitWeight down (by
    refine ⟨k,fun l _ h => local_enabled ?_ ?_⟩
    · cases hp : Now r l i <;> simp_all [Now,PC.region,Active,exitWeight]
    · intro S hp
      change Now r l i = _ at hp
      simp [hp,exitWeight] at h
    ) (by
    refine ⟨k,fun l _ e act own h => ?_⟩
    have m := actual_move legal act
    generalize Now r l i = p at h m ⊢
    generalize Now r (l+1) i = q at m ⊢
    generalize (r.stateAt (l+1)).turn = v at m
    cases m <;> simp_all [exitWeight, Event.localTask])
  exact pos (max b k) (le_max_right ..) (hb _ (le_max_left ..))

/-- Stage zero consists of contenders that have already written flag 1.
On a suffix without grants, only stage two (remainder) can coexist with it
after stabilization. The initial trying witness can never reach stage two. -/
def stage : PC n → Nat
  | .critical => 5 | .reset => 4 | .leaveExit => 3 | .remainder => 2
  | .set1 b => if b then 0 else 1 | _ => 0

theorem stage_move {i o : Fin n} {f p e q v} (m : Move c i o f p e q v)
    (ng : e ≠ .output .grant) : stage q ≤ stage p := by
  cases m <;> simp_all [stage]
  unfold beginScan
  split_ifs <;> rfl

private theorem stage_changes {i o : Fin n} {f p e q v} (m : Move c i o f p e q v)
    (own : e.localTask) (nz : stage p ≠ 0) (nr : stage p ≠ 2) (small : stage p < 5) : stage q ≠ stage p := by
  cases m <;> simp_all [stage, Event.localTask]

/-- Without grants the process stage can only decrease. Finite population
gives a single boundary after which every process has its final stage. -/
private theorem stages (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n) {k}
    (ng : ∀ l ≥ k, ¬ Emits r l .grant) (nc : ∀ i, (Now r k i).region ≠ .critical)
    (i : Fin n) : ∃ v, (v = 0 ∨ v = 2) ∧ Tail (fun l => stage (Now r l i) = v) ∧
      v ≤ stage (Now r k i) := by
  have down l (le : k ≤ l) : stage (Now r (l+1) i) ≤ stage (Now r l i) := by
    rcases local_view legal l i with eq | ⟨e,act,m⟩
    · rw [eq]
    exact stage_move m (fun h => ng l le ⟨i,occurs_iff.mpr (h ▸ act)⟩)
  obtain ⟨v,b,hb⟩ := rank_constant (fun l => stage (Now r l i)) ⟨k,down⟩
  have bound l (le : k ≤ l) : stage (Now r l i) ≤ stage (Now r k i) := by
    induction le with
    | refl => rfl
    | step le ih => exact (down _ le).trans ih
  have lim : v ≤ stage (Now r k i) := hb _ (le_max_left b k) ▸ bound _ (le_max_right b k)
  refine ⟨v,?_,⟨b,hb⟩,lim⟩
  by_contra! bad
  have small : stage (Now r k i) < 5 := by
    specialize nc i
    cases h : Now r k i <;> simp_all [PC.region,stage]
    split <;> decide
  have enabled l (le : l ≥ b) : Enabled c (r.stateAt l) i := by
    apply active_enabled legal ok
    have st := hb l le
    cases h : Now r l i <;> simp_all [stage,PC.region,Active]
    omega
  obtain ⟨l,le,e,own,act⟩ := fair i b enabled
  have m := actual_move legal (occurs_iff.mp act)
  have h := hb l le
  have h' := hb (l+1) (by omega)
  exact stage_changes m own (by omega) (by omega) (by omega) (h'.trans h.symm)

private def Fixed (T : Fin n → Bool) (s : State n) :=
  ∀ i, (T i = true → stage (s.pc i) = 0) ∧ (T i = false → s.pc i = .remainder)

private theorem stage_two {p : PC n} (h : stage p = 2) : p = .remainder := by
  cases p <;> simp_all [stage]
  split at h <;> contradiction

theorem prime_active {p : PC n} (h : stage p = 0) : Active p.region := by
  cases p <;> simp_all [stage,PC.region,Active]

theorem prime_flag {p : PC n} (h : stage p = 0) : p.flag ≠ .zero := by
  cases p <;> simp_all [stage,PC.flag]

private theorem cohort (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n) {k i}
    (ng : ∀ l ≥ k, ¬ Emits r l .grant) (nc : ∀ j, (Now r k j).region ≠ .critical)
    (trying : (Now r k i).region = .trying) :
    ∃ T : Fin n → Bool, T i = true ∧ Tail (fun l => Fixed T (r.stateAt l)) := by
  choose v hv hs least using stages legal fair ok ng nc
  let T j := decide (v j = 0)
  have small : stage (Now r k i) ≤ 1 := by
    cases h : Now r k i <;> simp_all [stage, PC.region]
    split <;> decide
  refine ⟨T,by simp [T]; specialize hv i; specialize least i; omega,?_⟩
  apply (tail_all hs).map
  intro l hl j
  constructor
  · simp [T,hl j]
  · intro off
    apply stage_two
    rw [hl j]
    rcases hv j with zero | two
    · simp [T,zero] at off
    · exact two

private theorem fixed_flag {T : Fin n → Bool} {s : State n} (h : Fixed T s) (j) :
    (s.pc j).flag = .zero ↔ T j = false := by
  cases eq : T j with
  | false => simp [((h j).2 eq),PC.flag]
  | true => simp [prime_flag ((h j).1 eq)]

private theorem member_rank (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    {T : Fin n → Bool} {i} (member : T i = true) (fixed : Tail (fun k => Fixed T (r.stateAt k)))
    (w : PC n → Nat) {P : Nat → Prop} (tail : Tail P)
    (law : ∀ k, P k → Fixed T (r.stateAt k) → ∀ {p e q v}, Allowed r k i p e →
      Move c i (r.stateAt k).turn (fun j => (Now r k j).flag) p e q v → Desc w p e q) :
    Tail (fun k => w (Now r k i) = 0) :=
  ranked legal fair ok i w (fixed.map fun _ h _ => prime_active ((h i).1 member))
    ((tail.and fixed).map fun k h => law k h.1 h.2)

theorem lower_scan {S : Finset (Fin n)} {j} (fresh : j ∉ S) :
    n - (insert j S).card < n - S.card := by
  have bound := Finset.card_le_univ (insert j S)
  simp [Finset.card_insert_of_notMem fresh] at bound ⊢
  omega

/-- Until turn names a contender a cached noncontender leads to a write,
and a cached contender leads back to a fresh turn read. -/
private def seek (T : Fin n → Bool) : PC n → Nat
  | .setTurn => 1 | .testFlag j => if T j then 4 else 2 | .testTurn => 3
  | .set1 _ => 5 | .check S => 6 + (n - S.card) | .set2 => n + 7
  | _ => 1

private theorem seek_pos (T : Fin n → Bool) (p : PC n) : seek T p ≠ 0 := by
  cases p <;> simp [seek]
  split <;> decide

private theorem seek_move {T : Fin n → Bool} {i o : Fin n} {f p e q v}
    (m : Move c i o f p e q v) (member : T i = true) (outside : T o = false)
    (flags : ∀ j, f j = .zero ↔ T j = false) (prime : stage p = 0)
    (ng : e ≠ .output .grant) (nw : e ≠ .writeTurn) : Desc (seek T) p e q := by
  cases m <;> simp_all [Desc,seek,stage,Event.localTask]
  all_goals first
    | unfold beginScan; split_ifs <;> simp; omega
    | have := lower_scan (by assumption); omega

private theorem contender_turn (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    {T : Fin n → Bool} {i} (member : T i = true) (fixed : Tail (fun k => Fixed T (r.stateAt k)))
    (ng : Tail (fun k => ¬ Emits r k .grant)) : Tail (fun k => T (r.stateAt k).turn = true) := by
  obtain ⟨b,hb⟩ := fixed.and ng
  have writer k (bk : b ≤ k) j (hp : Now r k j = .setTurn) : T j = true := by
    cases h : T j with
    | true => rfl
    | false => exact absurd (((hb k bk).1 j).2 h) (by change Now r k j ≠ _; simp [hp])
  have keep k (bk : b ≤ k) (inside : T (r.stateAt k).turn = true) :
      T (r.stateAt (k+1)).turn = true := by
    rcases turn_view legal k with same | ⟨j,_,hp,eq⟩
    · rwa [same]
    · rw [eq]; exact writer k bk j hp
  by_cases visit : ∃ k ≥ b, T (r.stateAt k).turn = true
  · obtain ⟨k,bk,hk⟩ := visit
    refine ⟨k,fun l le => ?_⟩
    induction le with
    | refl => exact hk
    | step le ih => exact keep _ (bk.trans le) ih
  have out k (le : k ≥ b) : T (r.stateAt k).turn = false := by
    cases h : T (r.stateAt k).turn <;> simp_all
  have tail : Tail (fun k => b ≤ k) := ⟨b,fun _ h => h⟩
  obtain ⟨l,hl⟩ := member_rank legal fair ok member fixed (seek T) tail (by
    intro k bk fx p e q v a m
    apply seek_move m member (out k bk) (fixed_flag fx) (a.1 ▸ (fx i).1 member)
    · exact fun eq => (hb k bk).2 ⟨i,occurs_iff.mpr (eq ▸ a.2)⟩
    · intro eq
      have actual := actual_move legal (eq ▸ a.2 : performed r k = some (i,.writeTurn))
      have who {o : Fin n} {f p q v} (m : Move c i o f p .writeTurn q v) : v = i := by cases m; rfl
      have ho := out (k+1) (by omega)
      rw [who actual,member] at ho
      contradiction)
  exact (seek_pos T _ (hl l le_rfl)).elim

/-- A cached noncontender can still authorize one write after turn first
enters the cohort. New reads can no longer manufacture such a cache. -/
private def pending (T : Fin n → Bool) : PC n → Nat
  | .testFlag j => if T j then 0 else 2
  | .setTurn => 1
  | _ => 0

private theorem pending_move {T : Fin n → Bool} {i o : Fin n} {f p e q v}
    (m : Move c i o f p e q v) (inside : T o = true)
    (flags : ∀ j, f j = .zero ↔ T j = false) : Desc (pending T) p e q := by
  cases m <;> simp_all [Desc,pending,Event.localTask]
  unfold beginScan
  split_ifs <;> rfl

private theorem final_owner (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    {T : Fin n → Bool} (fixed : Tail (fun k => Fixed T (r.stateAt k)))
    (inside : Tail (fun k => T (r.stateAt k).turn = true)) :
    ∃ o, T o = true ∧ Tail (fun k => (r.stateAt k).turn = o ∧ ∀ i, pending T (Now r k i) = 0) := by
  have cleared (i : Fin n) : Tail (fun k => pending T (Now r k i) = 0) := by
    apply ranked legal fair ok i
    · refine ⟨0, fun k _ h => ?_⟩
      cases hp : Now r k i <;> simp_all [pending,PC.region,Active]
    · exact (fixed.and inside).map fun _ ⟨fx,ins⟩ _ _ _ _ _ m => pending_move m ins (fixed_flag fx)
  obtain ⟨b,hb⟩ := inside.and (tail_all cleared)
  refine ⟨_,(hb b le_rfl).1,b,fun l le => ⟨?_,(hb l le).2⟩⟩
  induction le with
  | refl => rfl
  | @step l le ih =>
    rcases turn_view legal l with eq | ⟨i,_,hp,_⟩
    · exact eq.trans ih
    · have h := (hb l le).2 i
      simp [hp,pending] at h

/-- Under the final owner, a nonowner can finish or abandon one residual scan.
A collision must still pass through set1 to lower its flag to 1. -/
private def drain : PC n → Nat
  | .set1 _ | .leaveTry => 1 | .check S => 2 + (n - S.card) | .set2 => n + 3
  | _ => 0

private theorem drain_move {T : Fin n → Bool} {i o : Fin n} {f p e q v}
    (m : Move c i o f p e q v) (other : i ≠ o) (clear : pending T p = 0)
    (prime : stage p = 0) (ng : e ≠ .output .grant) : Desc drain p e q := by
  cases m <;> simp_all [Desc,drain,pending,stage,Event.localTask]
  all_goals first
    | unfold beginScan; split_ifs <;> simp; omega
    | have := lower_scan (by assumption); omega

private theorem others_clear (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    {T : Fin n → Bool} (fixed : Tail (fun k => Fixed T (r.stateAt k)))
    (ng : Tail (fun k => ¬ Emits r k .grant)) {o : Fin n}
    (stable : Tail (fun k => (r.stateAt k).turn = o ∧ ∀ i, pending T (Now r k i) = 0)) :
    Tail (fun k => ∀ i, i ≠ o → (Now r k i).flag ≠ .two) := by
  apply tail_all
  intro i
  by_cases other : i = o
  · exact ⟨0,fun _ _ ne => (ne other).elim⟩
  cases mem : T i with
  | false =>
    exact fixed.map fun k fx _ => by
      change ((r.stateAt k).pc i).flag ≠ _
      simp [(fx i).2 mem,PC.flag]
  | true =>
    have drained := member_rank legal fair ok mem fixed drain (ng.and stable) (by
      intro k h fx p e q v a m
      apply drain_move (T := T) m (h.2.1 ▸ other) (a.1 ▸ h.2.2 i) (a.1 ▸ (fx i).1 mem)
      exact fun eq => h.1 ⟨i,occurs_iff.mpr (eq ▸ a.2)⟩)
    apply (drained.and fixed).map
    intro k ⟨zero,fx⟩ _
    have prime := (fx i).1 mem
    change stage (Now r k i) = 0 at prime
    cases h : Now r k i <;> simp_all [drain,stage,PC.flag]

theorem check_self (legal : Legal c r) (k i) :
    ∀ S, Now r k i = .check S → i ∈ S := by
  induction k with
  | zero => obtain ⟨o,ho⟩ := legal.start; simp [Now,Path.stateAt,ho,initial]
  | succ k ih =>
    intro S hp
    rcases local_view legal k i with eq | ⟨e,_,m⟩
    · exact ih S (eq ▸ hp)
    have advance {o : Fin n} {f p e q v} (m : Move c i o f p e q v)
        (prev : ∀ A, p = .check A → i ∈ A) (h : q = .check S) : i ∈ S := by
      cases m <;> simp_all [beginScan]
      all_goals first | split at h <;> simp_all; subst S; simp | subst S; simp_all
    exact advance m ih hp

/-- Once all other flags differ from 2, each fresh register read shrinks
the final owner’s remaining scan. Self is already in its scanned set. -/
def finish : PC n → Nat
  | .check S => 2 + (n - S.card) | .set2 => n+3 | .setTurn | .testTurn => n+4
  | .testFlag _ | .set1 _ => n+5 | _ => 1

theorem finish_move {i : Fin n} {f p e q v} (m : Move c i i f p e q v)
    (others : ∀ j, j ≠ i → f j ≠ .two) (self : ∀ S, p = .check S → i ∈ S)
    (prime : stage p = 0) (ng : e ≠ .output .grant) : Desc finish p e q := by
  cases m <;> simp_all [Desc,finish,stage,Event.localTask]
  all_goals first
    | unfold beginScan; split_ifs <;> simp; omega
    | have := lower_scan (by assumption); omega
    | grind

/-- Global entry progress. The output may belong to any contender. -/
theorem entry_progress (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n) {k}
    (trying : ∃ i, (Now r k i).region = .trying)
    (noHolder : ∀ j, (Now r k j).region ≠ .critical) : ∃ l ≥ k, Emits r l .grant := by
  by_contra! never
  obtain ⟨i,hi⟩ := trying
  obtain ⟨T,mem,fx⟩ := cohort legal fair ok never noHolder hi
  have ng : Tail (fun l => ¬ Emits r l .grant) := ⟨k,never⟩
  have inside := contender_turn legal fair ok mem fx ng
  obtain ⟨o,owner,stable⟩ := final_owner legal fair ok fx inside
  have clear := others_clear legal fair ok fx ng stable
  obtain ⟨l,hl⟩ := member_rank legal fair ok owner fx finish ((ng.and stable).and clear) (by
    intro l h fixed p e q v a m
    have own := h.1.2.1
    rw [own] at m
    apply finish_move m (h.2) (a.1 ▸ check_self legal l o) (a.1 ▸ (fixed o).1 owner)
    exact fun eq => h.1.1 ⟨o,occurs_iff.mpr (eq ▸ a.2)⟩)
  have zero := hl l le_rfl
  cases h : Now r l o <;> simp_all [finish]

end DistributedAlgorithms.MutualExclusion.Dijkstra

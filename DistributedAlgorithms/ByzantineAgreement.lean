import DistributedAlgorithms.ByzantineTree
namespace DistributedAlgorithms.ByzantineTree
variable {n : Nat} {V : Type} [DecidableEq V]

private theorem count_le (xs : List α) (p q : α → Bool)
    (incl : ∀ x ∈ xs, p x = true → q x = true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    specialize ih (fun b h => incl b (by simp [h]))
    have ha := incl a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- A strict majority of honest eligible children determine the result. -/
theorem vote_honest {f : Nat} (e : Execution n V) (l : List (Fin n)) (vals : Fin n → V)
    (v : V) (nd : l.Nodup) (depth : l.length ≤ f) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (same : ∀ p ∈ eligible l, e.good p=true → vals p=v) : vote l vals e.fallback = v := by
  let xs := eligible l
  let votes := fun a : V => xs.countP fun p => decide (vals p = a)
  have more := eligible_honest_majority l e.good nd depth size budget
  have hm := count_le xs e.good (fun p => decide (vals p = v)) (fun p m h => by simp [same p m h])
  have majority : xs.length < 2*votes v := by
    change xs.length < 2*xs.countP _; rw [← List.countP_eq_length_filter] at more; change xs.length < 2 * xs.countP e.good at more; omega
  have occurs : ∃ p ∈ xs, vals p = v := by
    have pos : 0 < votes v := by omega
    simpa [votes,List.countP_pos_iff] using pos
  obtain ⟨p,mem,eq⟩ := occurs
  let wins := fun p => decide (xs.length < 2*votes (vals p))
  have found : (xs.find? wins).isSome := List.find?_isSome.mpr ⟨p,mem,by simp [wins,eq,majority]⟩
  change (match xs.find? wins with | some i => vals i | none => e.fallback) = v
  cases h : xs.find? wins with
  | none => simp [h] at found
  | some i =>
    have win : xs.length < 2*votes (vals i) := by simpa [wins] using List.find?_some h
    apply Classical.byContradiction
    intro ne
    have disjoint := count_le xs (fun a => decide (vals a=vals i))
      (fun a => decide (¬ decide (vals a=v) = true)) (by intro a _ yes; simp_all)
    have partition := List.length_eq_countP_add_countP (fun a => decide (vals a=v)) (l := xs)
    unfold votes at win majority
    omega

omit [DecidableEq V] in
theorem history_stable (e : Execution n V) (l : List (Fin n)) (q : Fin n) (h t : Nat)
    (len : l.length ≤ h) (later : h ≤ t) : history e t q l = history e h q l := by
  induction later with
  | refl => rfl
  | @step t ht ih => rw [history_persist e t q l (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans len ht))),ih]

private theorem extend_nd {l : List (Fin n)} {p} (nd : l.Nodup) (fresh : p ∉ l) :
    (l++[p]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nd,by simp,?_⟩
  intro a m b mb eq
  have bp : b=p := by simpa using mb
  exact fresh ((eq.trans bp) ▸ m)

/-- At the deadline, an honest last sender's reported value survives resolution. -/
theorem honest_last (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (h : Nat) (stem : List (Fin n)) (p q : Fin n)
    (nd : stem.Nodup) (fresh : p ∉ stem) (good : e.good p=true)
    (level : (stem++[p]).length + h = f+1) :
    resolve (history e (f+1) q) e.fallback h (stem++[p]) = history e stem.length p stem := by
  induction h generalizing stem p q with
  | zero =>
    simp only [resolve]
    rw [history_stable e (stem++[p]) q (stem.length+1) (f+1) (by simp) (by simp at level; omega)]
    exact honest_raw e _ _ _ _ rfl nd fresh good
  | succ h ih =>
    let l := stem++[p]
    have simple : l.Nodup := extend_nd nd fresh
    have depth : l.length ≤ f := by dsimp [l]; omega
    apply vote_honest e l _ _ simple depth size budget
    intro u mem yes
    have absent : u ∉ l := by simpa [eligible] using mem
    have next : (l++[u]).length + h = f+1 := by simpa [l,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using level
    rw [ih l u q simple absent yes next]
    simpa [l] using honest_raw e stem.length u p stem rfl nd fresh good

private theorem find_congr (xs : List α) (p q : α → Bool)
    (eq : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.find?_cons,eq a (by simp),ih (fun b hb => eq b (by simp [hb]))]

theorem vote_congr (l : List (Fin n)) (x y : Fin n → V) (d : V)
    (eq : ∀ p ∈ eligible l, x p=y p) : vote l x d = vote l y d := by
  let xs := eligible l
  let wins := fun (v : Fin n → V) p => decide (xs.length < 2* xs.countP (fun a => decide (v a=v p)))
  have same : xs.find? (wins x) = xs.find? (wins y) := by
    apply find_congr
    intro p m
    have counts : xs.countP (fun a => decide (x a=x p)) = xs.countP (fun a => decide (y a=y p)) :=
      List.countP_congr (fun a ha => by rw [eq a ha,eq p m])
    simp only [wins,counts]
  unfold vote
  change (match xs.find? (wins x) with | some p => x p | none => d) =
      (match xs.find? (wins y) with | some p => y p | none => d)
  rw [same]
  cases h : xs.find? (wins y) with
  | none => rfl
  | some p => exact eq p (List.mem_of_find?_eq_some h)

/-- Each full branch has a prefix whose final reporter is honest. -/
theorem honest_prefix_cover {f : Nat} (good : Fin n → Bool) (l : List (Fin n))
    (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (nd : l.Nodup) (len : l.length=f+1) :
    ∃ stem p tail, l=stem++p::tail ∧ good p=true := by
  by_cases has : ∃ p ∈ l, good p=true
  · obtain ⟨p,m,h⟩ := has
    obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp m
    exact ⟨u,p,v,eq,h⟩
  · have sub : l ⊆ (List.finRange n).filter (fun p => !(good p)) := by
      intro p m
      have bad : good p=false := by cases e : good p <;> simp_all
      simp [bad]
    have bound := nd.length_le_of_subset sub
    omega

/-- At an uncovered (all-faulty) prefix each child is either honest-ended or
    itself uncovered. A full branch cannot remain uncovered. -/
private theorem common (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (q r : Fin n) (h : Nat) (l : List (Fin n)) (nd : l.Nodup)
    (bad : ∀ p ∈ l, e.good p=false) (len : l.length+h=f+1) :
    resolve (history e (f+1) q) e.fallback h l =
      resolve (history e (f+1) r) e.fallback h l := by
  induction h generalizing l with
  | zero =>
    obtain ⟨pre,p,post,rfl,good⟩ := honest_prefix_cover e.good l budget nd (by simpa using len)
    have := bad p (by simp)
    simp_all
  | succ h ih =>
    apply vote_congr
    intro p m
    have fresh : p ∉ l := by simpa [eligible] using m
    have level : (l++[p]).length+h=f+1 := by simp at *; omega
    cases hp : e.good p with
    | true => rw [honest_last _ _ size budget _ _ _ q nd fresh hp level,
                  honest_last _ _ size budget _ _ _ r nd fresh hp level]
    | false =>
      apply ih _ (extend_nd nd fresh) _ level
      intro u mem
      rcases List.mem_append.mp mem with old | last
      · exact bad u old
      · obtain rfl : u=p := by simpa using last
        exact hp

def decision (e : Execution n V) (f : Nat) (q : Fin n) : V :=
  resolve (history e (f+1) q) e.fallback (f+1) []

/-- Agreement of the computed root at honest observers. -/
theorem agreement (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (q r : Fin n) (_hq : e.good q=true) (_hr : e.good r=true) :
    decision e f q = decision e f r :=
  common e f size budget q r (f+1) [] (by simp) (by simp) (by simp)

theorem honest_unanimity (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (v : V) (inputs : ∀ p, e.good p=true → e.input p=v) (q : Fin n) (_hq : e.good q=true) :
    decision e f q = v := by
  apply vote_honest e [] _ v (by simp) (by simp) size budget
  intro p _ hp
  have same := honest_last e f size budget f [] p q (by simp) (by simp) hp (by simp [Nat.add_comm])
  simpa [history,inputs p hp] using same

def observe (e : Execution n V) (f t : Nat) (q : Fin n) : Option V :=
  if f+1≤t then some (decision e f q) else none

theorem termination (e : Execution n V) (f : Nat) (q : Fin n) :
    ∃ v, (∀ t < f+1, observe e f t q = none) ∧ (∀ t ≥ f+1, observe e f t q = some v) :=
  ⟨decision e f q,fun _ h => by simp [observe,Nat.not_le_of_gt h],fun _ h => by simp [observe,h]⟩

end DistributedAlgorithms.ByzantineTree

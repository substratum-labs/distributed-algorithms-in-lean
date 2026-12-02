import DistributedAlgorithms.ConsistentBroadcast
namespace DistributedAlgorithms.PolyByz
open ConsistentBroadcast
variable {n : Nat}

structure Network (n : Nat) where
  input : Fin n → Bool
  good : Fin n → Bool
  faulty : Nat → Fin n → Fin n → List (Packet n Unit)

abbrev StageEntry (n : Nat) := Nat × (Fin n → Bool)

def instanceFor (w : Network n) (s : StageEntry n) (p : Fin n) : Execution n Unit :=
  ⟨w.good,⟨p,2*s.1+1,()⟩,s.2 p,w.faulty⟩

/-- OR over stages for the same origin, then count origin identities externally. -/
def knows (w : Network n) (f : Nat) (past : List (StageEntry n)) (t : Nat) (q p : Fin n) :=
  past.any fun s => acceptedBy (instanceFor w s p) f t q

def activate (w : Network n) (f s : Nat) (past : List (StageEntry n)) (p : Fin n) :=
  w.good p && !(past.any fun a => a.2 p) &&
    (if s=0 then w.input p else decide (f+s ≤ count (knows w f past (2*s) p)))

def stages (w : Network n) (f : Nat) : Nat → List (StageEntry n)
  | 0 => []
  | s+1 =>
    let past := stages w f s
    past ++ [(s,activate w f s past)]

def fired (w : Network n) (f s : Nat) := activate w f s (stages w f s)
def sourceAt (w : Network n) (f s t : Nat) := knows w f (stages w f s) t

theorem entry_iff (w : Network n) (f s : Nat) (a : StageEntry n) :
    a ∈ stages w f s ↔ ∃ i<s, a=(i,fired w f i) := by
  induction s with
  | zero => simp [stages]
  | succ s ih =>
    simp only [stages,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,lt,eq⟩ | eq)
      · exact ⟨i,by omega,eq⟩
      · exact ⟨s,by omega,eq⟩
    · rintro ⟨i,lt,eq⟩
      by_cases last : i=s
      · subst i; exact .inr eq
      · exact .inl ⟨i,by omega,eq⟩

theorem source_iff (w : Network n) (f s t : Nat) (q p : Fin n) :
    sourceAt w f s t q p=true ↔ ∃ i<s, acceptedBy (instanceFor w (i,fired w f i) p) f t q=true := by
  simp only [sourceAt,knows,List.any_eq_true]
  constructor
  · rintro ⟨a,mem,yes⟩
    obtain ⟨i,lt,rfl⟩ := (entry_iff w f s a).mp mem
    exact ⟨i,lt,yes⟩
  · rintro ⟨i,lt,yes⟩
    exact ⟨_,(entry_iff w f s _).mpr ⟨i,lt,rfl⟩,yes⟩

private theorem time_bound (w : Network n) (f i t : Nat) (q p : Fin n)
    (h : acceptedBy (instanceFor w (i,fired w f i) p) f t q=true) : 2*i+1 ≤ t := by
  unfold acceptedBy at h
  split at h
  · assumption
  · contradiction

theorem no_future (w : Network n) (f s S : Nat) (q p : Fin n) (le : s≤S) :
    sourceAt w f S (2*s) q p = sourceAt w f s (2*s) q p := by
  apply Bool.eq_iff_iff.mpr
  rw [source_iff,source_iff]
  constructor
  · rintro ⟨i,_,yes⟩
    have := time_bound _ _ _ _ _ _ yes
    exact ⟨i,by omega,yes⟩
  · rintro ⟨i,lt,yes⟩; exact ⟨i,by omega,yes⟩

private theorem ack_persists (e : Execution n Unit) (f t u : Nat) (q : Fin n)
    (le : t≤u) (yes : acceptedBy e f t q=true) : acceptedBy e f u q=true := by
  unfold acceptedBy at *
  split at yes <;> try contradiction
  rename_i past
  have later : e.tag.round ≤ u := by omega
  simp only [later,↓reduceIte]
  have persist (k) (h : t-e.tag.round≤k) : (run e f k).accepted q=true := by
    induction h with
    | refl => exact yes
    | step _ ih => exact persists_accept _ _ _ _ ih
  exact persist _ (by omega)

theorem source_stable (w : Network n) (f S t u : Nat) (q p : Fin n) (le : t≤u)
    (yes : sourceAt w f S t q p=true) : sourceAt w f S u q p=true := by
  obtain ⟨i,hi,acc⟩ := (source_iff _ _ _ _ _ _).mp yes
  exact (source_iff _ _ _ _ _ _).mpr ⟨i,hi,ack_persists _ _ _ _ _ le acc⟩

theorem source_relay (w : Network n) (f S t : Nat) (q p other : Fin n) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (yes : sourceAt w f S t q p=true) :
    sourceAt w f S (t+1) other p=true := by
  obtain ⟨i,hi,acc⟩ := (source_iff _ _ _ _ _ _).mp yes
  exact (source_iff _ _ _ _ _ _).mpr ⟨i,hi,relay_by_next _ _ _ size budget q acc other⟩

theorem actual_origin (w : Network n) (f S t : Nat) (q p : Fin n) (gp : w.good p=true)
    (size : 3*f<n) (budget : count (fun p => !w.good p) ≤ f) (yes : sourceAt w f S t q p=true) :
    ∃ i<S, 2*i+1≤t ∧ fired w f i p=true := by
  obtain ⟨i,hi,acc⟩ := (source_iff _ _ _ _ _ _).mp yes
  refine ⟨i,hi,time_bound _ _ _ _ _ _ acc,?_⟩
  cases b : fired w f i p with
  | true => rfl
  | false =>
    have no := unforgeable_at (instanceFor w (i,fired w f i) p) f size budget gp b t q
    simp_all

theorem good_delivery (w : Network n) (f S i : Nat) (p q : Fin n) (gp : w.good p=true)
    (budget : count (fun p => !w.good p) ≤ f) (lt : i<S) (yes : fired w f i p=true) :
    sourceAt w f S (2*i+2) q p=true :=
  (source_iff _ _ _ _ _ _).mpr ⟨i,lt,correctness_by (instanceFor w (i,fired w f i) p) f budget gp yes q⟩

abbrev known (w : Network n) (f t : Nat) := sourceAt w f (f+1) t
def decision (w : Network n) (f : Nat) (q : Fin n) :=
  decide (2*f+1 ≤ count (known w f (2*(f+1)) q))

theorem activation_rule (w : Network n) (f s : Nat) (p : Fin n) (good : w.good p=true) (time : s≤f) :
    fired w f s p=true ↔
      (∀ i<s, fired w f i p=false) ∧
      (if s=0 then w.input p=true else f+s≤count (known w f (2*s) p)) := by
  have clock : sourceAt w f s (2*s) p = known w f (2*s) p := by
    funext q
    exact (no_future _ _ _ _ _ _ (by omega)).symm
  have old : ((stages w f s).any (fun a => a.2 p))=false ↔ ∀ i<s, fired w f i p=false := by
    rw [List.any_eq_false]
    constructor
    · intro all i hi; simpa using all (i,fired w f i) ((entry_iff _ _ _ _).mpr ⟨i,hi,rfl⟩)
    · intro all a ha; obtain ⟨i,hi,rfl⟩ := (entry_iff _ _ _ _).mp ha; simpa using all i hi
  change (w.good p && !((stages w f s).any (fun a => a.2 p)) &&
     (if s=0 then w.input p else decide (f+s≤count (sourceAt w f s (2*s) p))))=true ↔ _
  by_cases hz : s=0
  · subst s; simp [good,stages]
  · simp [good,clock,old,hz]

private theorem due_by_end (w : Network n) (f s : Nat) (p q : Fin n)
    (budget : count (fun p => !w.good p) ≤ f) (good : w.good p=true) (lt : 0<s) (time : s≤f)
    (enough : f+s≤count (known w f (2*s) p)) : known w f (2*s+2) q p=true := by
  by_cases earlier : ∃ i<s, fired w f i p=true
  · obtain ⟨i,hi,yes⟩ := earlier
    apply source_stable w f _ (2*i+2) _ q p (by omega)
    exact good_delivery w f _ i p q good budget (by omega) yes
  · have now := (activation_rule w f s p good time).mpr ⟨by
        intro i hi; cases h : fired w f i p <;> simp_all,
      by simpa [show s≠0 by omega] using enough⟩
    exact good_delivery _ _ _ _ _ _ good budget (by omega) now

private theorem count_extra (a b : Fin n → Bool) (j : Fin n) (sub : ∀ p, a p=true → b p=true)
    (absent : a j=false) (present : b j=true) : count a + 1 ≤ count b := by
  have le (xs : List (Fin n)) : xs.countP a + xs.count j ≤ xs.countP b := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have h := sub p
      by_cases eq : p=j
      · subst p; simp [absent,present]; omega
      · have ne := Ne.symm eq
        cases h₁ : a p <;> cases h₂ : b p <;> simp_all <;> omega
  simpa only [count,(List.nodup_finRange n).count_of_mem (List.mem_finRange j)] using le (List.finRange n)

/-- One later honest activation adds a fresh source for everyone by its stage end. -/
theorem later_increases (w : Network n) (f s : Nat) (j : Fin n) (good : w.good j=true)
    (budget : count (fun p => !w.good p) ≤ f) (size : 3*f<n) (pos : 0<s) (time : s≤f)
    (yes : fired w f s j=true) (q : Fin n) : f+s+1≤count (known w f (2*s+2) q) := by
  obtain ⟨no,prior⟩ := (activation_rule w f s j good time).mp yes
  have lower : f+s ≤ count (known w f (2*s) j) := by simpa [show s≠0 by omega] using prior
  have share (p) (old : known w f (2*s) j p=true) : known w f (2*s+2) q p=true := by
    exact source_stable _ _ _ (2*s+1) _ q p (by omega) (source_relay _ _ _ _ j p q size budget old)
  have absent : known w f (2*s) j j=false := by
    cases h : known w f (2*s) j j with
    | false => rfl
    | true =>
      obtain ⟨i,_,started,m⟩ := actual_origin _ _ _ _ _ _ good size budget h
      have := no i (by omega)
      simp_all
  have fresh := good_delivery w f (f+1) s j q good budget (by omega) yes
  have := count_extra _ _ j share absent fresh
  omega


private theorem quorum_decides (w : Network n) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (q : Fin n)
    (seen : ∀ p, w.good p=true → known w f (2*(f+1)) q p=true) : decision w f q=true := by
  have h := honest_threshold _ _ budget seen
  apply decide_eq_true
  omega

private theorem all_enabled (w : Network n) (f s : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (pos : 0<s) (time : s≤f)
    (enough : ∀ p, w.good p=true → f+s ≤ count (known w f (2*s) p)) :
    ∀ q, decision w f q=true := by
  intro q
  apply quorum_decides w f size budget q
  intro p gp
  exact source_stable _ _ _ (2*s+2) _ _ _ (by omega) (due_by_end _ _ _ p q budget gp pos time (enough p gp))

theorem after_later_activation (w : Network n) (f s : Nat) (j : Fin n) (good : w.good j=true)
    (budget : count (fun p => !w.good p) ≤ f) (size : 3*f<n) (pos : 0<s) (time : s≤f)
    (yes : fired w f s j=true) : ∀ q, decision w f q=true := by
  have inc := later_increases w f s j good budget size pos time yes
  by_cases last : s=f
  · subst s
    intro q
    apply decide_eq_true
    have h := inc q
    simpa [Nat.mul_add,Nat.mul_two,Nat.two_mul,Nat.add_assoc] using h
  · apply all_enabled w f (s+1) size budget (by omega) (by omega)
    intro p _
    simpa [Nat.mul_add,Nat.add_assoc] using inc p

theorem propagate_one (w : Network n) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (q : Fin n) (one : decision w f q=true) :
    ∀ r, decision w f r=true := by
  by_cases late : ∃ s, 0<s ∧ s≤f ∧ ∃ p, w.good p=true ∧ fired w f s p=true
  · obtain ⟨s,pos,time,p,gp,firedP⟩ := late
    exact after_later_activation w f s p gp budget size pos time firedP
  · have high : 2*f+1 ≤ count (known w f (2*(f+1)) q) := of_decide_eq_true one
    have early (r : Fin n) : f+1 ≤ count (known w f 2 r) := by
      have sub (p : Fin n) (gp : w.good p=true) (hp : known w f (2*(f+1)) q p=true) :
          known w f 2 r p=true := by
        obtain ⟨i,lt,_,sent⟩ := actual_origin _ _ _ _ _ _ gp size budget hp
        have zero : i=0 := by
          apply Classical.byContradiction; intro ne
          exact late ⟨i,by omega,by omega,p,gp,sent⟩
        subst i
        exact good_delivery w f _ 0 p r gp budget (by omega) sent
      have bound (ids : List (Fin n)) :
          ids.countP (known w f (2*(f+1)) q) ≤ ids.countP (known w f 2 r) + ids.countP (fun p => !w.good p) := by
        induction ids with
        | nil => simp
        | cons p ids ih =>
          have share := sub p
          cases gp : w.good p <;> cases localHit : known w f (2*(f+1)) q p <;>
            cases remote : known w f 2 r p <;> simp_all <;> omega
      have h := bound (List.finRange n)
      unfold count at *
      omega
    cases f with
    | zero => intro r; exact decide_eq_true (early r)
    | succ f =>
      apply all_enabled w (f+1) 1 size budget (by omega) (by omega)
      intro r _
      exact early r

theorem agreement (w : Network n) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (q r : Fin n)
    (_ : w.good q=true) (_ : w.good r=true) : decision w f q = decision w f r := by
  cases h : decision w f q <;> cases k : decision w f r <;> try rfl
  · have := propagate_one _ _ size budget r k q; simp_all
  · have := propagate_one _ _ size budget q h r; simp_all

/-- With all honest inputs zero, no honest stage can be the first to initiate. -/
theorem silent_if_unanimous_zero (w : Network n) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (all : ∀ p, w.good p=true → w.input p=false)
    (s : Nat) (time : s≤f) : ∀ p, w.good p=true → fired w f s p=false := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro p gp
    cases send : fired w f s p with
    | false => rfl
    | true =>
      have rule := ((activation_rule _ _ _ _ gp time).mp send).2
      by_cases first : s=0
      · simp [first,all p gp] at rule
      · have cap := cannot_bootstrap w.good (known w f (2*s) p) budget (by
          intro u gu
          cases received : known w f (2*s) p u with
          | false => rfl
          | true =>
            obtain ⟨i,_,prior,yes⟩ := actual_origin _ _ _ _ _ _ gu size budget received
            have := ih i (by omega) (by omega) u gu
            simp_all)
        simp [first] at rule
        omega

theorem honest_unanimity (w : Network n) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !w.good p) ≤ f) (v : Bool) (all : ∀ p, w.good p=true → w.input p=v)
    (q : Fin n) (_ : w.good q=true) : decision w f q=v := by
  cases v with
  | true =>
    apply quorum_decides w f size budget q
    intro p gp
    have initial : fired w f 0 p=true := by simp [fired,activate,stages,gp,all p gp]
    exact source_stable _ _ _ 2 _ _ _ (by omega) (good_delivery w f _ 0 p q gp budget (by omega) initial)
  | false =>
    have never := silent_if_unanimous_zero w f size budget all
    have cap := cannot_bootstrap w.good (known w f (2*(f+1)) q) budget (by
      intro p gp
      cases hp : known w f (2*(f+1)) q p with
      | false => rfl
      | true =>
        obtain ⟨i,lt,_,yes⟩ := actual_origin _ _ _ _ _ _ gp size budget hp
        have := never i (by omega) p gp
        simp_all)
    simp [decision,show ¬2*f+1 ≤ count (known w f (2*(f+1)) q) by omega]

/-- A correct origin can initiate in at most one stage. -/
theorem honest_at_most_once (w : Network n) (f i j : Nat) (p : Fin n)
    (good : w.good p=true) (lt : i<j) (within : j≤f)
    (sent : fired w f i p=true) : fired w f j p=false := by
  cases h : fired w f j p with
  | false => rfl
  | true =>
    have no := ((activation_rule w f j p good within).mp h).1 i lt
    simp_all

/-- Stage-zero initiation is exactly a correct origin's positive input. -/
theorem initial_iff (w : Network n) (f : Nat) (p : Fin n) (good : w.good p=true) :
    fired w f 0 p=true ↔ w.input p=true := by
  simp [fired,activate,stages,good]

/-- The output is latched at the deadline, regardless of later arrivals. -/
def decisionAt (w : Network n) (f t : Nat) (q : Fin n) : Option Bool :=
  if t < 2*(f+1) then none else some (decision w f q)

theorem decision_before (w : Network n) (f t : Nat) (q : Fin n)
    (h : t < 2*(f+1)) : decisionAt w f t q = none := by simp [decisionAt,h]

theorem decision_at_or_after (w : Network n) (f t : Nat) (q : Fin n)
    (h : 2*(f+1) ≤ t) : decisionAt w f t q = some (decision w f q) := by
  simp [decisionAt, Nat.not_lt_of_ge h]

end DistributedAlgorithms.PolyByz

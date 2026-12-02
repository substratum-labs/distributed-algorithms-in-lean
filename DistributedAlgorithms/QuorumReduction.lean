import DistributedAlgorithms.ByzantineAgreement

/-! The candidate/plurality reduction of Lynch §6.3.3. This construction is
independent of the local state of the 1984 Turpin–Coan algorithm. -/
namespace DistributedAlgorithms.QuorumReduction

private theorem monotone (xs : List α) (p q : α → Bool)
    (sub : ∀ i ∈ xs, p i=true → q i=true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    specialize ih (fun i m => sub _ (by simp [m]))
    have ha := sub a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem honest_core {n f : Nat} {V : Type} [DecidableEq V] (good : Fin n → Bool)
    (sent row : Fin n → Option V) (v : V)
    (faithful : ∀ i, good i=true → row i=sent i)
    (threshold : n-f ≤ (List.finRange n).countP (fun i => decide (row i=some v))) :
    n-f ≤ (List.finRange n).countP (fun i => good i && decide (sent i=some v)) +
      (List.finRange n).countP (fun i => !(good i)) := by
  have count (xs : List (Fin n)) :
      xs.countP (fun i => decide (row i=some v)) ≤
      xs.countP (fun i => good i && decide (sent i=some v)) + xs.countP (fun i => !(good i)) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases hg : good a
      · by_cases val : row a=some v <;> simp [hg,val] <;> omega
      · by_cases val : sent a=some v <;> simp [hg,val,faithful a hg] <;> omega
  exact Nat.le_trans threshold (count _)

theorem thresholds_unique {n f : Nat} {V : Type} [DecidableEq V] (good : Fin n → Bool)
    (sent left right : Fin n → Option V) (v w : V) (size : 3*f<n)
    (budget : (List.finRange n).countP (fun i => !(good i)) ≤ f)
    (L : ∀ i, good i=true → left i=sent i) (R : ∀ i, good i=true → right i=sent i)
    (lv : n-f ≤ (List.finRange n).countP (fun i => decide (left i=some v)))
    (rw : n-f ≤ (List.finRange n).countP (fun i => decide (right i=some w))) : v=w := by
  have core := honest_core good sent left v L lv
  apply Classical.byContradiction; intro ne
  let ids := List.finRange n
  have sub := monotone ids (fun i => good i && decide (sent i=some v))
    (fun i => decide (¬ decide (right i=some w) = true)) (by
      intro i _ yes
      obtain ⟨hi,val⟩ : good i=true ∧ sent i=some v := by simpa using yes
      simp [R i hi,val,ne])
  have parts := List.length_eq_countP_add_countP (fun i => decide (right i=some w)) (l := ids)
  have len : ids.length=n := List.length_finRange
  change n-f ≤ ids.countP _ + ids.countP _ at core
  change n-f ≤ ids.countP _ at rw
  change ids.countP _ ≤ f at budget
  omega

def mostAux {V : Type} (score : V → Nat) : List V → Option V
  | [] => none
  | a::xs =>
    match mostAux score xs with
    | none => some a
    | some b => some (if score b ≤ score a then a else b)

theorem most_spec {V : Type} (score : V → Nat) (xs : List V) :
    match mostAux score xs with
    | none => xs=[]
    | some w => w ∈ xs ∧ ∀ a ∈ xs, score a ≤ score w := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mostAux]
    cases h : mostAux score xs with
    | none =>
      rw [h] at ih
      subst xs
      simp
    | some b =>
      rw [h] at ih
      obtain ⟨mem,largest⟩ := ih
      by_cases ha : score b ≤ score a
      · simp only [ha,↓reduceIte,List.mem_cons_self,true_and]
        intro v m
        rcases List.mem_cons.mp m with rfl | old
        · exact Nat.le_refl _
        · exact Nat.le_trans (largest _ old) ha
      · simp only [ha,↓reduceIte]
        refine ⟨by simp [mem],?_⟩
        intro v m
        rcases List.mem_cons.mp m with rfl | old
        · omega
        · exact largest _ old

theorem most_unique {V : Type} (score : V → Nat) (xs : List V) (v : V) (mem : v ∈ xs)
    (wins : ∀ w ∈ xs, w≠v → score w < score v) : mostAux score xs = some v := by
  have spec := most_spec score xs
  cases h : mostAux score xs with
  | none => simp [h] at spec; simp [spec] at mem
  | some w =>
    simp only [h] at spec
    have eq : w=v := by
      by_cases eq : w=v
      · exact eq
      · exact False.elim (Nat.not_lt_of_ge (spec.2 v mem) (wins w spec.1 eq))
    simp [eq]

/-- A faulty port has a transport layer and an explicit optional report. Both
missing transport and an explicit null normalize to the outer `none`. -/
structure Execution (n : Nat) (V : Type) where
  input : Fin n → V
  good : Fin n → Bool
  fallback : V
  firstWire : Fin n → Fin n → Option (Option V)
  secondWire : Fin n → Fin n → Option (Option V)

variable {n : Nat} {V : Type} [DecidableEq V]

def firstRow (e : Execution n V) (q p : Fin n) : Option V :=
  if p = q ∨ e.good p then some (e.input p) else (e.firstWire q p).getD none

def count (row : Fin n → Option V) (v : V) : Nat :=
  (List.finRange n).countP (fun p => decide (row p = some v))

def candidates (row : Fin n → Option V) : List V :=
  (List.finRange n).filterMap row

def candidate (e : Execution n V) (f : Nat) (q : Fin n) : Option V :=
  (candidates (firstRow e q)).find? (fun v => decide (n-f ≤ count (firstRow e q) v))

def secondRow (e : Execution n V) (f : Nat) (q p : Fin n) : Option V :=
  if p = q ∨ e.good p then candidate e f p else (e.secondWire q p).getD none

def vote (e : Execution n V) (f : Nat) (q : Fin n) : Bool :=
  ((candidates (secondRow e f q)).find? (fun v => decide (n-f ≤ count (secondRow e f q) v))).isSome

def plurality (e : Execution n V) (f : Nat) (q : Fin n) : Option V :=
  mostAux (count (secondRow e f q)) (candidates (secondRow e f q))

def decision (e : Execution n V) (f : Nat) (out : Fin n → Bool) (q : Fin n) : V :=
  if out q then (plurality e f q).getD e.fallback else e.fallback

theorem candidate_threshold (e : Execution n V) (f : Nat) (q : Fin n) (v : V)
    (h : candidate e f q = some v) : n-f ≤ count (firstRow e q) v := by
  have h' := List.find?_some h
  simpa using h'

theorem unique_candidate (e : Execution n V) (f : Nat)
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (q r : Fin n) (v w : V) (hq : candidate e f q = some v)
    (hr : candidate e f r = some w) : v = w := by
  apply thresholds_unique e.good (fun p => some (e.input p)) (firstRow e q) (firstRow e r) v w size budget
  · intro p hp; simp [firstRow, hp]
  · intro p hp; simp [firstRow, hp]
  · exact candidate_threshold e f q v hq
  · exact candidate_threshold e f r w hr

/-- The only assumptions on the binary run are agreement and honest unanimity
on the votes computed by this execution. -/
structure BinaryContract (e : Execution n V) (f : Nat) (out : Fin n → Bool) : Prop where
  agreement : ∀ q r, e.good q = true → e.good r = true → out q = out r
  unanimous : ∀ b, (∀ q, e.good q = true → vote e f q = b) →
    ∀ q, e.good q = true → out q = b

theorem positive_has_voter (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out) (q : Fin n) (hq : e.good q = true)
    (positive : out q = true) : ∃ p, e.good p = true ∧ vote e f p = true := by
  apply Classical.byContradiction
  intro no
  have all : ∀ p, e.good p = true → vote e f p = false := by
    intro p hp
    cases hv : vote e f p with
    | false => rfl
    | true => exact False.elim (no ⟨p, hp, hv⟩)
  have h := contract.unanimous false all q hq
  simp [positive] at h

theorem vote_threshold (e : Execution n V) (f : Nat) (q : Fin n)
    (h : vote e f q = true) : ∃ v, n-f ≤ count (secondRow e f q) v := by
  unfold vote at h
  have ex : ∃ v, (candidates (secondRow e f q)).find?
      (fun v => decide (n-f ≤ count (secondRow e f q) v)) = some v := by
    exact Option.isSome_iff_exists.mp h
  obtain ⟨v, hv⟩ := ex
  exact ⟨v, by simpa using List.find?_some hv⟩

theorem plurality_of_true_voter (e : Execution n V) (f : Nat)
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (p q : Fin n) (_hp : e.good p = true) (hv : vote e f p = true) :
    ∃ v, plurality e f q = some v ∧ ∀ r, plurality e f r = some v := by
  obtain ⟨v, threshold⟩ := vote_threshold e f p hv
  let ids := List.finRange n
  have faithful : ∀ i, e.good i = true → secondRow e f p i = candidate e f i := by
    intro i hi; simp [secondRow, hi]
  have core := honest_core e.good (candidate e f) (secondRow e f p) v faithful threshold
  have lower : ∀ r, ids.countP (fun i => e.good i && decide (candidate e f i = some v)) ≤
      count (secondRow e f r) v := by
    intro r
    apply monotone
    intro i _ hi
    obtain ⟨hg, hc⟩ : e.good i = true ∧ candidate e f i = some v := by simpa using hi
    simp [secondRow, hg, hc]
  have others : ∀ r w, w ≠ v → count (secondRow e f r) w ≤ f := by
    intro r w ne
    apply Nat.le_trans _ budget
    apply monotone
    intro i _ hi
    cases hg : e.good i with
    | false => simp
    | true =>
      have hc : candidate e f i = some w := by simpa [secondRow, hg, count] using hi
      have pos : 0 < ids.countP (fun i => e.good i && decide (candidate e f i = some v)) := by
        change n-f ≤ ids.countP _ + ids.countP _ at core
        change ids.countP _ ≤ f at budget
        omega
      obtain ⟨j, _, hj⟩ := List.countP_pos_iff.mp pos
      obtain ⟨_, hjc⟩ : e.good j = true ∧ candidate e f j = some v := by simpa using hj
      have eq := unique_candidate e f size budget i j w v hc hjc
      exact False.elim (ne eq)
  have each : ∀ r, plurality e f r = some v := by
    intro r
    have lv := lower r
    have pos : 0 < count (secondRow e f r) v := by
      change n-f ≤ ids.countP _ + ids.countP _ at core
      change ids.countP _ ≤ f at budget
      omega
    have mem : v ∈ candidates (secondRow e f r) := by
      have ex := List.countP_pos_iff.mp pos
      obtain ⟨i, hi, he⟩ := ex
      have he' : secondRow e f r i = some v := by simpa using he
      simp only [candidates, List.mem_filterMap]
      exact ⟨i, hi, he'⟩
    apply most_unique
    · exact mem
    · intro w _ ne
      have ow := others r w ne
      change n-f ≤ ids.countP _ + ids.countP _ at core
      change ids.countP _ ≤ f at budget
      omega
  exact ⟨v, each q, each⟩

theorem agreement (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out) (size : 3*f<n)
    (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (q r : Fin n) (hq : e.good q = true) (hr : e.good r = true) :
    decision e f out q = decision e f out r := by
  have bits := contract.agreement q r hq hr
  cases bq : out q with
  | false => simp [decision, bq, ← bits]
  | true =>
    obtain ⟨p, hp, hv⟩ := positive_has_voter e f out contract q hq bq
    obtain ⟨v, hqv, all⟩ := plurality_of_true_voter e f size budget p q hp hv
    simp [decision, bq, ← bits, hqv, all r]

private theorem good_count (good : Fin n → Bool) (f : Nat)
    (budget : (List.finRange n).countP (fun i => !(good i)) ≤ f) :
    n-f ≤ (List.finRange n).countP good := by
  have parts := List.length_eq_countP_add_countP good (l := List.finRange n)
  simp only [List.length_finRange] at parts
  have eq : (List.finRange n).countP (fun i => decide (¬ good i = true)) =
      (List.finRange n).countP (fun i => !(good i)) := by
    apply List.countP_congr
    intro i _
    cases good i <;> simp
  rw [eq] at parts
  omega

private theorem unanimous_row_count (good : Fin n → Bool) (row : Fin n → Option V)
    (f : Nat) (v : V) (budget : (List.finRange n).countP (fun i => !(good i)) ≤ f)
    (same : ∀ i, good i = true → row i = some v) : n-f ≤ count row v := by
  have h := monotone (List.finRange n) good (fun i => decide (row i = some v)) (by
    intro i _ hi; simp [same i hi])
  exact Nat.le_trans (good_count good f budget) h

private theorem candidate_unanimous (e : Execution n V) (f : Nat) (v : V)
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (same : ∀ i, e.good i = true → e.input i = v) (q : Fin n) :
    candidate e f q = some v := by
  have hcount := unanimous_row_count e.good (firstRow e q) f v budget (by
    intro i hi; simp [firstRow, hi, same i hi])
  have pos : 0 < count (firstRow e q) v := by omega
  obtain ⟨i, hi, he⟩ := List.countP_pos_iff.mp pos
  have he' : firstRow e q i = some v := by simpa using he
  have mem : v ∈ candidates (firstRow e q) := by
    simp only [candidates, List.mem_filterMap]
    exact ⟨i, hi, he'⟩
  have existsCandidate : (candidate e f q).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨v, mem, by simpa using hcount⟩
  cases hc : candidate e f q with
  | none => simp [hc] at existsCandidate
  | some w =>
    have hw := candidate_threshold e f q w hc
    have eq : w = v := by
      apply thresholds_unique e.good (fun _ => some v) (firstRow e q) (fun _ => some v) w v size budget
      · intro i hi; simp [firstRow, hi, same i hi]
      · intro i hi; rfl
      · exact hw
      · simp
    simp [eq]

/-- Unanimous honest inputs give each honest receiver a true vote and the
input value as its nonempty plurality after the two candidate rounds. -/
theorem unanimous_vote_plurality (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (v : V) (same : ∀ i, e.good i = true → e.input i = v)
    (q : Fin n) (hq : e.good q = true) : vote e f q = true ∧ plurality e f q = some v := by
  have candidatesSame : ∀ i, candidate e f i = some v := candidate_unanimous e f v size budget same
  have counts : ∀ r, n-f ≤ count (secondRow e f r) v := by
    intro r
    apply unanimous_row_count e.good _ f v budget
    intro i hi; simp [secondRow, hi, candidatesSame]
  have votes : ∀ r, vote e f r = true := by
    intro r
    have pos : 0 < count (secondRow e f r) v := by have := counts r; omega
    obtain ⟨i, hi, he⟩ := List.countP_pos_iff.mp pos
    have he' : secondRow e f r i = some v := by simpa using he
    have mem : v ∈ candidates (secondRow e f r) := by
      simp only [candidates, List.mem_filterMap]
      exact ⟨i, hi, he'⟩
    unfold vote
    apply List.find?_isSome.mpr
    exact ⟨v, mem, by simpa using counts r⟩
  obtain ⟨w, hqv, _⟩ := plurality_of_true_voter e f size budget q q hq (votes q)
  have sameResult : w = v := by
    have hcount := counts q
    have spec := most_spec (count (secondRow e f q)) (candidates (secondRow e f q))
    have hplural : mostAux (count (secondRow e f q)) (candidates (secondRow e f q)) = some w := hqv
    rw [hplural] at spec
    apply Classical.byContradiction
    intro ne
    have upper : count (secondRow e f q) w ≤ f := by
      apply Nat.le_trans _ budget
      apply monotone
      intro i _ hi
      cases hg : e.good i with
      | false => simp
      | true =>
        have eq : v = w := by simpa [secondRow, hg, candidatesSame] using hi
        exact False.elim (ne eq.symm)
    have pos : 0 < count (secondRow e f q) v := by omega
    obtain ⟨i, hi, he⟩ := List.countP_pos_iff.mp pos
    have he' : secondRow e f q i = some v := by simpa using he
    have mem : v ∈ candidates (secondRow e f q) := by
      simp only [candidates, List.mem_filterMap]
      exact ⟨i, hi, he'⟩
    have := spec.2 v mem
    omega
  exact ⟨votes q, sameResult ▸ hqv⟩

theorem honest_unanimity (e : Execution n V) (f : Nat) (out : Fin n → Bool)
    (contract : BinaryContract e f out) (size : 3*f<n)
    (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (v : V) (same : ∀ i, e.good i = true → e.input i = v)
    (q : Fin n) (hq : e.good q = true) : decision e f out q = v := by
  have both := unanimous_vote_plurality e f size budget v same
  have bit := contract.unanimous true (fun i hi => (both i hi).1) q hq
  simp [decision, bit, (both q hq).2]

def eigExecution (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool)) :
    ByzantineTree.Execution n Bool where
  input := vote e f
  good := e.good
  fallback := false
  faultyWire := wire

theorem eig_contract (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f < n)
    (budget : (List.finRange n).countP (fun p => !(e.good p)) ≤ f) :
    BinaryContract e f (ByzantineTree.decision (eigExecution e f wire) f) := by
  have bound : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f := by
    simpa [List.countP_eq_length_filter] using budget
  constructor
  · intro q r hq hr
    exact ByzantineTree.agreement (eigExecution e f wire) f size bound q r hq hr
  · intro b same q hq
    exact ByzantineTree.honest_unanimity (eigExecution e f wire) f size bound b same q hq

def timedDecision (e : Execution n V) (f : Nat)
    (obs : Nat → Fin n → Option Bool) (t : Nat) (q : Fin n) : Option V :=
  if t < 2 then none else
    (obs (t - 2) q).map (fun b => decision e f (fun _ => b) q)

theorem timed_composition (e : Execution n V) (f R : Nat)
    (obs : Nat → Fin n → Option Bool) (out : Fin n → Bool)
    (q : Fin n) (early : ∀ t < R, obs t q = none)
    (stable : ∀ t ≥ R, obs t q = some (out q)) :
    (∀ t < R + 2, timedDecision e f obs t q = none) ∧
    (∀ t ≥ R + 2, timedDecision e f obs t q = some (decision e f out q)) := by
  constructor
  · intro t ht
    by_cases h : t < 2
    · simp [timedDecision, h]
    · have h' : t - 2 < R := by omega
      simp [timedDecision, h, early _ h']
  · intro t ht
    have h : ¬ t < 2 := by omega
    have h' : R ≤ t - 2 := by omega
    simp [timedDecision, h, stable _ h', decision]

theorem timed_eig (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool)) (q : Fin n) :
    (∀ t < f + 3, timedDecision e f (ByzantineTree.observe (eigExecution e f wire) f) t q = none) ∧
    (∀ t ≥ f + 3, timedDecision e f (ByzantineTree.observe (eigExecution e f wire) f) t q =
      some (decision e f (ByzantineTree.decision (eigExecution e f wire) f) q)) := by
  have h := timed_composition e f (f+1) (ByzantineTree.observe (eigExecution e f wire) f)
    (ByzantineTree.decision (eigExecution e f wire) f) q
    (by intro t ht; simp [ByzantineTree.observe, Nat.not_le_of_gt ht])
    (by intro t ht; simp [ByzantineTree.observe, ht])
  simpa [Nat.add_assoc] using h

theorem eig_agreement (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (q r : Fin n) (hq : e.good q = true) (hr : e.good r = true) :
    decision e f (ByzantineTree.decision (eigExecution e f wire) f) q =
      decision e f (ByzantineTree.decision (eigExecution e f wire) f) r :=
  agreement e f _ (eig_contract e f wire size budget) size budget q r hq hr

theorem eig_honest_unanimity (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (size : 3*f<n) (budget : (List.finRange n).countP (fun i => !(e.good i)) ≤ f)
    (v : V) (same : ∀ i, e.good i = true → e.input i = v)
    (q : Fin n) (hq : e.good q = true) :
    decision e f (ByzantineTree.decision (eigExecution e f wire) f) q = v :=
  honest_unanimity e f _ (eig_contract e f wire size budget) size budget v same q hq

/-- Honest packets exclude the simulated self-copy. The outer option represents
transport; the second-round payload itself is optional. -/
def firstPacket (e : Execution n V) (p q : Fin n) : Option V :=
  if p ≠ q ∧ e.good p then some (e.input p) else none

def secondPacket (e : Execution n V) (f : Nat) (p q : Fin n) : Option (Option V) :=
  if p ≠ q ∧ e.good p then some (candidate e f p) else none

omit [DecidableEq V] in
/-- Packet delivery and the simulated self-copy produce the local first row. -/
theorem firstRow_packets (e : Execution n V) (q p : Fin n) :
    firstRow e q p = if p = q then some (e.input p) else
      if e.good p then firstPacket e p q else (e.firstWire q p).getD none := by
  by_cases h : p = q <;> cases hp : e.good p <;> simp [firstRow, firstPacket, h, hp]

/-- A sent null candidate is a packet carrying `none`, distinct from silence. -/
theorem secondRow_packets (e : Execution n V) (f : Nat) (q p : Fin n) :
    secondRow e f q p = if p = q then candidate e f p else
      if e.good p then (secondPacket e f p q).getD none else (e.secondWire q p).getD none := by
  by_cases h : p = q <;> cases hp : e.good p <;> simp [secondRow, secondPacket, h, hp]

def firstTraffic (e : Execution n V) : Nat :=
  ((List.finRange n).flatMap fun p => (List.finRange n).map fun q => (p,q)).countP
    (fun pq => (firstPacket e pq.1 pq.2).isSome)

def secondTraffic (e : Execution n V) (f : Nat) : Nat :=
  ((List.finRange n).flatMap fun p => (List.finRange n).map fun q => (p,q)).countP
    (fun pq => (secondPacket e f pq.1 pq.2).isSome)

private theorem other_count (p : Fin n) :
    (List.finRange n).countP (fun q => decide (p ≠ q)) = n - 1 := by
  have one : (List.finRange n).countP (fun q => decide (p = q)) = 1 := by
    have h := (List.nodup_finRange n).count_of_mem (List.mem_finRange p)
    rw [List.count_eq_countP] at h
    calc
      _ = (List.finRange n).countP (fun q => q == p) := by
        apply List.countP_congr
        intro q _
        simp only [decide_eq_true_eq, beq_iff_eq]
        exact eq_comm
      _ = 1 := h
  have h := List.length_eq_countP_add_countP (fun q : Fin n => decide (p = q))
    (l := List.finRange n)
  simp only [List.length_finRange] at h
  have eq : (List.finRange n).countP (fun q => decide (¬ (decide (p = q) = true))) =
      (List.finRange n).countP (fun q => decide (p ≠ q)) := by
    apply List.countP_congr
    intro q _
    simp
  rw [one, eq] at h
  omega

private theorem sum_counts (xs : List (Fin n)) (enabled : Fin n → Bool)
    (packet : Fin n → Fin n → Bool)
    (h : ∀ p q, packet p q = (enabled p && decide (p ≠ q))) :
    ((xs.flatMap fun p => (List.finRange n).map fun q => (p,q)).countP
      (fun pq => packet pq.1 pq.2)) = xs.countP enabled * (n - 1) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_map,
      List.countP_cons, Nat.add_mul]
    rw [ih]
    cases hp : enabled p with
    | false => simp [h, hp]
    | true =>
      have hc : (List.finRange n).countP (fun q => packet p q) = n - 1 := by
        rw [show (fun q => packet p q) = (fun q => decide (p ≠ q)) by
          funext q; simp [h, hp]]
        exact other_count p
      change (List.finRange n).countP (fun q => packet p q) + _ = _
      simp [hc, Nat.add_comm]


omit [DecidableEq V] in
theorem firstTraffic_exact (e : Execution n V) :
    firstTraffic e = (List.finRange n).countP e.good * (n - 1) := by
  apply sum_counts _ e.good (fun p q => (firstPacket e p q).isSome)
  intro p q
  by_cases h : p = q <;> cases hp : e.good p <;> simp [firstPacket, h, hp]

theorem secondTraffic_exact (e : Execution n V) (f : Nat) :
    secondTraffic e f = (List.finRange n).countP e.good * (n - 1) := by
  apply sum_counts _ e.good (fun p q => (secondPacket e f p q).isSome)
  intro p q
  by_cases h : p = q <;> cases hp : e.good p <;> simp [secondPacket, h, hp]

omit [DecidableEq V] in
theorem firstTraffic_bound (e : Execution n V) : firstTraffic e ≤ n * (n - 1) := by
  rw [firstTraffic_exact]
  apply Nat.mul_le_mul_right
  simpa using (List.countP_le_length (p := e.good) (l := List.finRange n))

theorem secondTraffic_bound (e : Execution n V) (f : Nat) : secondTraffic e f ≤ n * (n - 1) := by
  rw [secondTraffic_exact]
  apply Nat.mul_le_mul_right
  simpa using (List.countP_le_length (p := e.good) (l := List.finRange n))

end DistributedAlgorithms.QuorumReduction

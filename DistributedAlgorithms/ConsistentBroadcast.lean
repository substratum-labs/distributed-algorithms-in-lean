import Std

namespace DistributedAlgorithms.ConsistentBroadcast
variable {n : Nat} {V : Type} [DecidableEq V]

structure Tag (n : Nat) (V : Type) where
  origin : Fin n
  round : Nat
  payload : V
  deriving DecidableEq, Repr

inductive Packet (n : Nat) (V : Type)
  | init (tag : Tag n V)
  | echo (tag : Tag n V)
  deriving DecidableEq, Repr

structure Execution (n : Nat) (V : Type) where
  good : Fin n → Bool
  tag : Tag n V
  initiated : Bool
  faulty : Nat → Fin n → Fin n → List (Packet n V)

structure State (n : Nat) where
  echoed : Fin n → Bool
  seen : Fin n → Fin n → Bool
  accepted : Fin n → Bool

/-- At absolute round r examine only the designated origin port. -/
def gotInit (e : Execution n V) (q : Fin n) : Bool :=
  let tag := e.tag
  let inbox := if e.good tag.origin then (if e.initiated then [.init tag] else [])
               else e.faulty tag.round tag.origin q
  decide (.init tag ∈ inbox)

def count {n : Nat} (ids : Fin n → Bool) := (List.finRange n).countP ids

/-- Offset 0 sends the first ECHO at absolute r+1. -/
def emit (e : Execution n V) (f offset : Nat) (s : State n) (p : Fin n) : Bool :=
  e.good p && !(s.echoed p) &&
    (if offset=0 then gotInit e p else decide (f+1 ≤ count (s.seen p)))

def echoPort (e : Execution n V) (f offset : Nat) (s : State n) (p q : Fin n) : Bool :=
  let inbox := if e.good p then
      (if emit e f offset s p then [.echo e.tag] else [])
    else e.faulty (e.tag.round+offset+1) p q
  decide (.echo e.tag ∈ inbox)

def step (e : Execution n V) (f offset : Nat) (s : State n) : State n :=
  let seen := fun q p => s.seen q p || echoPort e f offset s p q
  ⟨fun p => s.echoed p || emit e f offset s p,seen,
   fun q => s.accepted q || decide (n-f ≤ count (seen q))⟩

/-- Boundary k is the end of absolute round r+k, so run 0 has no eligible echoes. -/
def run (e : Execution n V) (f : Nat) : Nat → State n
  | 0 => ⟨fun _ => false,fun _ _ => false,fun _ => false⟩
  | k+1 => step e f k (run e f k)

theorem honest_echo_shared (e : Execution n V) (f k : Nat) (q p : Fin n) (good : e.good p=true) :
    (run e f k).seen q p = (run e f k).echoed p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run,step,ih,echoPort,good,↓reduceIte]
    cases h : emit e f k (run e f k) p <;> simp

theorem persists_accept (e : Execution n V) (f k : Nat) (q : Fin n)
    (h : (run e f k).accepted q=true) : (run e f (k+1)).accepted q=true := by
  simp [run,step,h]

theorem count_mono {n : Nat} {a b : Fin n → Bool} (h : ∀ p, a p=true → b p=true) :
    count a ≤ count b := by
  have aux (xs : List (Fin n)) : xs.countP a ≤ xs.countP b := by
    induction xs with
    | nil => simp
    | cons p xs ih => have := h p; cases ha : a p <;> cases hb : b p <;> simp_all <;> omega
  exact aux _

/-- Honest holders of a sender identity have received its actual unique ECHO.
    If one observer accepted, all honest observers already exceed the relay threshold
    as soon as these common senders are included. -/
theorem relay_threshold {n f : Nat} (good seen elsewhere : Fin n → Bool)
    (size : 3*f<n) (budget : count (fun p => !good p) ≤ f) (ack : n-f ≤ count seen)
    (shared : ∀ p, good p=true → seen p=true → elsewhere p=true) : f+1 ≤ count elsewhere := by
  have lower (xs : List (Fin n)) : xs.countP seen ≤ xs.countP elsewhere + xs.countP (fun p => !good p) := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have := shared p
      cases hg : good p <;> cases hs : seen p <;> cases he : elsewhere p <;> simp_all <;> omega
  have cover := lower (List.finRange n)
  unfold count at *
  omega

theorem honest_threshold {n f : Nat} (good seen : Fin n → Bool)
    (budget : count (fun p => !good p) ≤ f) (all : ∀ p, good p=true → seen p=true) :
    n-f ≤ count seen := by
  have h := count_mono all
  have sum (xs : List (Fin n)) : xs.countP good + xs.countP (fun p => !good p)=xs.length := by
    induction xs with
    | nil => simp
    | cons p xs ih => cases hp : good p <;> simp_all <;> omega
  have eq := sum (List.finRange n)
  simp only [List.length_finRange] at eq
  unfold count at *
  omega

theorem cannot_bootstrap {n f : Nat} (good seen : Fin n → Bool)
    (budget : count (fun p => !good p) ≤ f) (silent : ∀ p, good p=true → seen p=false) :
    count seen < f+1 := by
  have bound := count_mono (a:=seen) (b:=fun p => !good p) (by
    intro p hp
    cases hg : good p <;> simp_all)
  omega


theorem seen_grows (e : Execution n V) (f k : Nat) (q p : Fin n)
    (seen : (run e f k).seen q p=true) : (run e f (k+1)).seen q p=true := by
  simp [run,step,seen]

/-- Remembering a prior acceptance cannot create a threshold without receptions. -/
theorem accepted_threshold (e : Execution n V) (f k : Nat) (q : Fin n)
    (ack : (run e f k).accepted q=true) : n-f ≤ count ((run e f k).seen q) := by
  induction k with
  | zero => simp [run] at ack
  | succ k ih =>
    change ((run e f k).accepted q || decide (n-f ≤ count ((run e f (k+1)).seen q))) = true at ack
    rcases Bool.or_eq_true_iff.mp ack with old | new
    · exact Nat.le_trans (ih old) (count_mono (fun p hp => seen_grows e f k q p hp))
    · simpa using new

theorem accept_if_threshold (e : Execution n V) (f k : Nat) (q : Fin n)
    (hits : n-f ≤ count ((run e f (k+1)).seen q)) : (run e f (k+1)).accepted q=true := by
  change ((run e f k).accepted q || decide (n-f ≤ count ((run e f (k+1)).seen q))) = true
  simp [hits]

theorem correctness (e : Execution n V) (f : Nat) (budget : count (fun p => !(e.good p)) ≤ f)
    (goodOrigin : e.good e.tag.origin=true) (yes : e.initiated=true) (q : Fin n) :
    (run e f 1).accepted q=true := by
  apply accept_if_threshold _ _ 0
  apply honest_threshold _ _ budget
  intro p good
  rw [honest_echo_shared _ _ _ _ _ good]
  simp [run,step,emit,good,gotInit,goodOrigin,yes]

theorem silent_honest (e : Execution n V) (f : Nat) (budget : count (fun p => !(e.good p)) ≤ f)
    (goodOrigin : e.good e.tag.origin=true) (silent : e.initiated=false) (k : Nat) :
    ∀ p, e.good p=true → (run e f k).echoed p=false := by
  induction k with
  | zero => intro p _; rfl
  | succ k ih =>
    intro p good
    have low := cannot_bootstrap e.good ((run e f k).seen p) budget (fun u hu => by
      rw [honest_echo_shared _ _ _ _ _ hu,ih u hu])
    cases k with
    | zero => simp [run,step,emit,gotInit,goodOrigin,silent]
    | succ k =>
      change ((run e f (k+1)).echoed p || emit e f (k+1) (run e f (k+1)) p) = false
      simp [emit,good,ih p good,Nat.not_le_of_gt low]

theorem unforgeability (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !(e.good p)) ≤ f) (goodOrigin : e.good e.tag.origin=true)
    (silent : e.initiated=false) (k : Nat) (q : Fin n) : (run e f k).accepted q=false := by
  cases ack : (run e f k).accepted q with
  | false => rfl
  | true =>
    have high := accepted_threshold _ _ _ _ ack
    have low := cannot_bootstrap e.good ((run e f k).seen q) budget (fun p (hp : e.good p=true) => by
      rw [honest_echo_shared e f k q p hp,silent_honest e f budget goodOrigin silent k p hp])
    omega

theorem relay (e : Execution n V) (f k : Nat) (size : 3*f<n)
    (budget : count (fun p => !(e.good p)) ≤ f) (q : Fin n)
    (ack : (run e f k).accepted q=true) (other : Fin n) : (run e f (k+1)).accepted other=true := by
  cases k with
  | zero => simp [run] at ack
  | succ k =>
    have quorum := accepted_threshold _ _ _ _ ack
    apply accept_if_threshold
    apply honest_threshold _ _ budget
    intro p good
    rw [honest_echo_shared _ _ _ _ _ good]
    have threshold := relay_threshold e.good ((run e f (k+1)).seen q) ((run e f (k+1)).seen p)
      size budget quorum (by
        intro u gu
        rw [honest_echo_shared _ _ _ _ _ gu,honest_echo_shared _ _ _ _ _ gu]
        exact id)
    change ((run e f (k+1)).echoed p || emit e f (k+1) (run e f (k+1)) p)=true
    cases already : (run e f (k+1)).echoed p <;> simp [emit,already,good,threshold]

/-- Absolute boundary observation. No tag can be accepted before its start. -/
def acceptedBy (e : Execution n V) (f time : Nat) (q : Fin n) : Bool :=
  if e.tag.round ≤ time then (run e f (time-e.tag.round)).accepted q else false

theorem correctness_by (e : Execution n V) (f : Nat) (budget : count (fun p => !(e.good p)) ≤ f)
    (goodOrigin : e.good e.tag.origin=true) (yes : e.initiated=true) (q : Fin n) :
    acceptedBy e f (e.tag.round+1) q = true := by
  simpa [acceptedBy] using correctness e f budget goodOrigin yes q

theorem unforgeable_at (e : Execution n V) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !(e.good p)) ≤ f) (goodOrigin : e.good e.tag.origin=true)
    (silent : e.initiated=false) (time : Nat) (q : Fin n) : acceptedBy e f time q=false := by
  unfold acceptedBy
  split
  · exact unforgeability e f size budget goodOrigin silent _ q
  · rfl

theorem relay_by_next (e : Execution n V) (f time : Nat) (size : 3*f<n)
    (budget : count (fun p => !(e.good p)) ≤ f) (q : Fin n)
    (ack : acceptedBy e f time q=true) (other : Fin n) : acceptedBy e f (time+1) other=true := by
  unfold acceptedBy at ack ⊢
  split at ack
  · rename_i after
    have later : e.tag.round ≤ time+1 := by omega
    have delta : time+1-e.tag.round=(time-e.tag.round)+1 := by omega
    simp only [later,↓reduceIte,delta]
    exact relay e f _ size budget q ack other
  · contradiction

private theorem already_echoed (e : Execution n V) (f i j : Nat) (p : Fin n)
    (le : i ≤ j) (did : (run e f i).echoed p=true) : (run e f j).echoed p=true := by
  induction le with
  | refl => exact did
  | step _ ih => simp [run,step,ih]

theorem no_repeat_echo (e : Execution n V) (f i j : Nat) (p : Fin n) (lt : i<j)
    (did : emit e f i (run e f i) p=true) : emit e f j (run e f j) p=false := by
  have recorded : (run e f (i+1)).echoed p=true := by simp [run,step,did]
  simp [emit,already_echoed _ _ _ _ p lt recorded]

/-- One transition of the acceptance latch, indexed by the offset of its send phase. -/
def firstAccept (e : Execution n V) (f offset : Nat) (q : Fin n) : Bool :=
  !(run e f offset).accepted q && (run e f (offset+1)).accepted q

theorem first_accept_iff (e : Execution n V) (f k : Nat) (q : Fin n) :
    firstAccept e f k q = true ↔ (run e f k).accepted q=false ∧ n-f ≤ count ((run e f (k+1)).seen q) := by
  constructor
  · intro first
    have both : (run e f k).accepted q = false ∧ (run e f (k+1)).accepted q = true := by
      simpa [firstAccept] using first
    exact ⟨both.1,accepted_threshold e f (k+1) q both.2⟩
  · rintro ⟨old,threshold⟩
    simp [firstAccept,old,accept_if_threshold _ _ _ _ threshold]

theorem accepted_iff_first (e : Execution n V) (f k : Nat) (q : Fin n) :
    (run e f k).accepted q=true ↔ ∃ i < k, firstAccept e f i q=true := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    constructor
    · intro yes
      cases prev : (run e f k).accepted q with
      | false => exact ⟨k,by omega,by simp [firstAccept,prev,yes]⟩
      | true =>
        obtain ⟨i,lt,first⟩ := ih.mp prev
        exact ⟨i,by omega,first⟩
    · rintro ⟨i,lt,first⟩
      by_cases last : i=k
      · subst i
        exact (Bool.and_eq_true_iff.mp first).2
      · exact persists_accept e f k q (ih.mpr ⟨i,by omega,first⟩)

theorem first_accept_unique (e : Execution n V) (f i j : Nat) (q : Fin n)
    (lt : i<j) (first : firstAccept e f i q=true) : firstAccept e f j q=false := by
  have yes := (accepted_iff_first e f j q).mpr ⟨i,lt,first⟩
  simp [firstAccept,yes]
/-- A valid designated start is a positive absolute round. -/
def PositiveStart (e : Execution n V) : Prop := 0 < e.tag.round

/-- Projection of one tagged packet kind from one authenticated input port. -/
def project (packet : Packet n V) (inbox : List (Packet n V)) : Bool :=
  decide (packet ∈ inbox)

theorem init_port_projection (e : Execution n V) (q : Fin n) :
    gotInit e q = project (.init e.tag)
      (if e.good e.tag.origin then (if e.initiated then [.init e.tag] else [])
       else e.faulty e.tag.round e.tag.origin q) := by
  rfl

theorem echo_port_projection (e : Execution n V) (f offset : Nat)
    (s : State n) (p q : Fin n) :
    echoPort e f offset s p q = project (.echo e.tag)
      (if e.good p then (if emit e f offset s p then [.echo e.tag] else [])
       else e.faulty (e.tag.round+offset+1) p q) := by
  rfl

theorem project_append (packet : Packet n V) (a b : List (Packet n V)) :
    project packet (a ++ b) = (project packet a || project packet b) := by
  simp [project, List.mem_append]

theorem project_duplicate (packet : Packet n V) (a : List (Packet n V)) :
    project packet (a ++ a) = project packet a := by
  simp [project, List.mem_append]

theorem absolute_relative (e : Execution n V) (f k : Nat) (q : Fin n) :
    acceptedBy e f (e.tag.round + k) q = (run e f k).accepted q := by
  simp [acceptedBy]

/-- Physical copies emitted by a good origin in the designated INIT round. -/
def initCost (e : Execution n V) (time : Nat) : Nat :=
  if e.tag.round ≤ time ∧ e.good e.tag.origin = true ∧ e.initiated = true
  then n - 1 else 0

omit [DecidableEq V] in
theorem init_cost_bound (e : Execution n V) (time : Nat) : initCost e time ≤ n - 1 := by
  simp only [initCost]
  split <;> omega

omit [DecidableEq V] in
theorem init_cost_silent (e : Execution n V) (time : Nat)
    (h : e.initiated = false) : initCost e time = 0 := by
  simp [initCost, h]

/-- Number of physical copies corresponding to the honest senders recorded by
    the boundary. Each honest sender sends once and has n-1 nonself ports. -/
def echoCost (e : Execution n V) (f k : Nat) : Nat :=
  count (fun p => e.good p && (run e f k).echoed p) * (n - 1)

theorem echo_cost_bound (e : Execution n V) (f k : Nat) :
    echoCost e f k ≤ count e.good * (n - 1) := by
  apply Nat.mul_le_mul_right
  apply count_mono
  intro p h
  exact (Bool.and_eq_true_iff.mp h).1

/-- Number of ECHO send phases actually fired by one sender in the prefix. -/
def emissions (e : Execution n V) (f : Nat) (p : Fin n) : Nat → Nat
  | 0 => 0
  | k+1 => emissions e f p k + if emit e f k (run e f k) p then 1 else 0

theorem emissions_latch (e : Execution n V) (f k : Nat) (p : Fin n) :
    emissions e f p k = if (run e f k).echoed p then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have blocked : (run e f k).echoed p = true → emit e f k (run e f k) p = false := by
      intro h
      simp [emit, h]
    simp only [emissions, ih, run, step]
    by_cases h : (run e f k).echoed p = true
    · simp [h, blocked h]
    · have hf : (run e f k).echoed p = false := by cases hv : (run e f k).echoed p <;> simp_all
      simp [hf]

/-- Sum actual per-sender emissions, multiplied by the number of nonself ports. -/
def physicalEchoCost (e : Execution n V) (f k : Nat) : Nat :=
  ((List.finRange n).map (fun p => if e.good p then emissions e f p k else 0)).sum * (n-1)

theorem physical_echo_cost_eq (e : Execution n V) (f k : Nat) :
    physicalEchoCost e f k = echoCost e f k := by
  unfold physicalEchoCost echoCost count
  congr 1
  have aux (xs : List (Fin n)) :
      (xs.map (fun p => if e.good p then emissions e f p k else 0)).sum =
        xs.countP (fun p => e.good p && (run e f k).echoed p) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      rw [emissions_latch]
      cases e.good p <;> cases (run e f k).echoed p <;> simp [Nat.add_comm]
  exact aux _

theorem physical_echo_cost_bound (e : Execution n V) (f k : Nat) :
    physicalEchoCost e f k ≤ count e.good * (n-1) := by
  rw [physical_echo_cost_eq]
  exact echo_cost_bound e f k

/-- Every remembered identity has a matching packet at its own port in an
    eligible slot, and every such packet is remembered. -/
theorem seen_iff_packet (e : Execution n V) (f k : Nat) (q p : Fin n) :
    (run e f k).seen q p = true ↔
      ∃ i < k, echoPort e f i (run e f i) p q = true := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    change ((run e f k).seen q p || echoPort e f k (run e f k) p q) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨k, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases h : i = k
      · right; simpa [h] using hp
      · left; exact ⟨i, by omega, hp⟩

theorem good_count_eq (good : Fin n → Bool) :
    count good + count (fun p => !good p) = n := by
  have aux (xs : List (Fin n)) : xs.countP good + xs.countP (fun p => !good p) = xs.length := by
    induction xs with
    | nil => simp
    | cons p xs ih => cases h : good p <;> simp_all <;> omega
  simpa [count] using aux (List.finRange n)

theorem physical_echo_cost_by_faults (e : Execution n V) (f k m : Nat)
    (faults : count (fun p => !e.good p) = m) :
    physicalEchoCost e f k ≤ (n-m)*(n-1) := by
  have eq := good_count_eq e.good
  have hc : count e.good = n-m := by omega
  simpa [hc] using physical_echo_cost_bound e f k

/-- The three per-tag guarantees required of the broadcast primitive in
    Theorem 6.24. Time is measured in completed absolute rounds. -/
structure Guarantees (e : Execution n V) (f : Nat) : Prop where
  validity : e.good e.tag.origin=true → e.initiated=true →
    ∀ q, e.good q=true → acceptedBy e f (e.tag.round+1) q=true
  authenticity : e.good e.tag.origin=true → e.initiated=false →
    ∀ t q, e.good q=true → acceptedBy e f t q=false
  propagation : ∀ t q, e.good q=true → acceptedBy e f t q=true →
    ∀ p, e.good p=true → acceptedBy e f (t+1) p=true

theorem consistent_broadcast (e : Execution n V) (f : Nat) (_start : PositiveStart e)
    (size : 3*f<n) (budget : count (fun p => !e.good p) ≤ f) : Guarantees e f where
  validity hg yes q _ := correctness_by e f budget hg yes q
  authenticity hg silent t q _ := unforgeable_at e f size budget hg silent t q
  propagation t q _ h p _ := relay_by_next e f t size budget q h p

end DistributedAlgorithms.ConsistentBroadcast

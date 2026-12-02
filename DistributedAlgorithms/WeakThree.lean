import DistributedAlgorithms.WeakByzantine

/-!
# Three processes, one Byzantine fault, and weak validity

In each failure-free uniform run, take process 0's decision time. Two copies of
process 0, deep enough inside the two constant arcs of a larger cycle, see the
same respective states through those times. Each adjacent pair runs faithfully
inside a real three-process execution with one Byzantine sender.





For example, consider the edge between copies 1 and 2. The rows give the
source copy for each sender slot in the receiver's inbox.


| Receiver copy | Sender 0 | Sender 1 | Sender 2 |
| --- | --- | --- | --- |
| 1 | 0 | 1 (self) | 2 |
| 2 | 3 | 1 | 2 (self) |

Source: Nancy Lynch, MIT 6.852J, Fall 2009,
[Class 5, pp. 28–32](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/0d1d84b9fd1e74bf8e2f8ad916cfca0d_MIT6_852JF09_lec05.pdf).
-/

namespace DistributedAlgorithms.WeakThree

open ByzantineLower (Protocol Run state inbox observe faultCount state_succ inbox_good inbox_faulty)
open WeakByzantine (WeakCorrect WeakSolves)

universe u v
variable {S : Type u} {M : Type v}

def role (x : Int) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

private theorem role_eq (x : Int) (p : Fin 3) : role x = p ↔ x % 3 = (p.val : Int) := by
  rw [Fin.ext_iff]
  change (x % 3).toNat = p.val ↔ _
  omega

/-- Each receiver has one copy of each sender, including its own identity. -/
def neighbor (x : Int) (p : Fin 3) : Int :=
  if p = role x then x else if p = role (x+1) then x+1 else x-1

private theorem consecutive_ne (x : Int) : role x ≠ role (x+1) := by
  have h := (role_eq (x+1) (role (x+1))).mp rfl
  rw [Ne, role_eq]
  omega

theorem role_neighbor (x : Int) (p : Fin 3) : role (neighbor x p) = p := by
  unfold neighbor
  split
  · next h => exact h.symm
  · next h =>
    split
    · next h' => exact h'.symm
    · next h' =>
      have h₀ := mt (role_eq x p).mpr (Ne.symm h)
      have h₁ := mt (role_eq (x+1) p).mpr (Ne.symm h')
      apply (role_eq _ _).mpr
      have hp := p.isLt
      omega

private theorem neighbor_bounds (x : Int) (p : Fin 3) :
    x-1 ≤ neighbor x p ∧ neighbor x p ≤ x+1 := by
  unfold neighbor
  split <;> omega

def cycleInbox (P : Protocol 3 S M) (t : Nat) (s : Int → S) (x : Int) (p : Fin 3) : Option M :=
  P.send p (role x) t (s (neighbor x p))

def cycleState (P : Protocol 3 S M) (a : Int → Bool) : Nat → Int → S
  | 0, x => P.init (role x) (a x)
  | t+1, x => P.next (role x) t (cycleState P a t x) (cycleInbox P t (cycleState P a t) x)

def cycleObserve (P : Protocol 3 S M) (a : Int → Bool) (t : Nat) (x : Int) : Option Bool :=
  P.decide (role x) t (cycleState P a t x)

/-- The full state at boundary t depends only on the closed input interval of radius t. -/
theorem state_locality (P : Protocol 3 S M) (a b : Int → Bool) (t : Nat) (x : Int)
    (h : ∀ y, x - t ≤ y → y ≤ x + t → a y = b y) :
    cycleState P a t x = cycleState P b t x := by
  induction t generalizing x with
  | zero => simp [cycleState, h x (by omega) (by omega)]
  | succ t ih =>
    have around (z : Int) (lo : x-1 ≤ z) (hi : z ≤ x+1) :
        cycleState P a t z = cycleState P b t z :=
      ih z fun y hy hy' => h y (by omega) (by omega)
    simp only [cycleState]
    rw [around x (by omega) (by omega)]
    congr 1
    funext p
    unfold cycleInbox
    rw [around _ (neighbor_bounds x p).1 (neighbor_bounds x p).2]

/-- Two monochrome arcs of length 3k, unfolded with period 6k. -/
def ringInput (k : Nat) (x : Int) : Bool := decide (3*(k : Int) ≤ x % (6*k))

theorem ring_input_periodic (k : Nat) (x : Int) : ringInput k (x+6*k) = ringInput k x := by
  simp [ringInput]

theorem role_periodic (k : Nat) (x : Int) : role (x+6*k) = role x := by
  apply (role_eq _ _).mpr
  have h := (role_eq x (role x)).mp rfl
  omega

theorem neighbor_periodic (k : Nat) (x : Int) (p : Fin 3) :
    neighbor (x+6*k) p = neighbor x p + 6*k := by
  have shift : x+6*k+1 = x+1+6*k := by omega
  simp only [neighbor, shift, role_periodic]
  split <;> omega

theorem ring_state_periodic (P : Protocol 3 S M) (k t : Nat) (x : Int) :
    cycleState P (ringInput k) t (x+6*k) = cycleState P (ringInput k) t x := by
  induction t generalizing x with
  | zero => simp only [cycleState, role_periodic, ring_input_periodic]
  | succ t ih =>
    simp only [cycleState, role_periodic, ih]
    congr 1
    funext p
    simp only [cycleInbox, role_periodic, neighbor_periodic, ih]

def uniformRun (b : Bool) : Run 3 M where
  input _ := b
  good _ := true
  faultyWire _ _ _ := none

theorem uniform_faultCount (b : Bool) : faultCount (uniformRun (M := M) b) = 0 := rfl

theorem constant_state (P : Protocol 3 S M) (b : Bool) (t : Nat) (x : Int) :
    cycleState P (fun _ => b) t x = state P (uniformRun b) t (role x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [cycleState, state_succ, ih]
    congr 1
    funext p
    rw [inbox_good _ _ _ _ _ _ rfl]
    simp only [cycleInbox, ih, role_neighbor]

theorem uniform_state_of_ball (P : Protocol 3 S M) (a : Int → Bool) (t : Nat) (x : Int)
    (b : Bool) (h : ∀ y, x - t ≤ y → y ≤ x + t → a y = b) :
    cycleState P a t x = state P (uniformRun b) t (role x) :=
  (state_locality P a (fun _ => b) t x h).trans (constant_state P b t x)

/-- Within a receiver's three slots the nominal identity uniquely selects the copy. -/
theorem neighbor_of_adjacent (x z : Int) (lo : x-1 ≤ z) (hi : z ≤ x+1) :
    neighbor x (role z) = z := by
  have bounds := neighbor_bounds x (role z)
  have hn := (role_eq _ _).mp (role_neighbor x (role z))
  have hz := (role_eq z (role z)).mp rfl
  omega

/-- Run for the edge (x, x+1). First select the receiver copy, then select
the sender in that receiver's own neighborhood. Thus even two packets from
the same Byzantine identity in the same round can use different old states. -/
def pairRun (P : Protocol 3 S M) (a : Int → Bool) (x : Int) : Run 3 M where
  input p := a (neighbor x p)
  good p := decide (p = role x ∨ p = role (x+1))
  faultyWire t p q := P.send p q t (cycleState P a t (neighbor (neighbor x q) p))

theorem pair_faultCount (P : Protocol 3 S M) (a : Int → Bool) (x : Int) :
    faultCount (pairRun P a x) = 1 := by
  have count : ∀ l r : Fin 3, l ≠ r →
      (List.finRange 3).countP (fun p => !(decide (p = l ∨ p = r))) = 1 := by decide
  exact count _ _ (consecutive_ne x)

theorem pair_states (P : Protocol 3 S M) (a : Int → Bool) (x : Int) (t : Nat) :
    state P (pairRun P a x) t (role x) = cycleState P a t x ∧
    state P (pairRun P a x) t (role (x+1)) = cycleState P a t (x+1) := by
  suffices h : ∀ y : Int, y = x ∨ y = x+1 →
      state P (pairRun P a x) t (role y) = cycleState P a t y from
    ⟨h x (Or.inl rfl), h (x+1) (Or.inr rfl)⟩
  induction t with
  | zero =>
    intro y hy
    change P.init (role y) (a (neighbor x (role y))) = P.init (role y) (a y)
    rw [neighbor_of_adjacent x y (by omega) (by omega)]
  | succ t ih =>
    intro y hy
    rw [state_succ, cycleState, ih y hy]
    congr 1
    funext p
    unfold cycleInbox
    by_cases hp : p = role x ∨ p = role (x+1)
    · rw [inbox_good _ _ _ _ _ _ (by simpa [pairRun] using hp)]
      rcases hp with rfl | rfl
      · rw [ih x (Or.inl rfl), neighbor_of_adjacent y x (by omega) (by omega)]
      · rw [ih (x+1) (Or.inr rfl), neighbor_of_adjacent y (x+1) (by omega) (by omega)]
    · have ne : p ≠ role y := by
        rcases hy with rfl | rfl <;> simp_all
      rw [inbox_faulty _ _ _ _ _ _ ne (by simpa [pairRun] using hp)]
      change P.send p (role y) t (cycleState P a t (neighbor (neighbor x (role y)) p)) = _
      rw [neighbor_of_adjacent x y (by omega) (by omega)]

theorem pair_observations (P : Protocol 3 S M) (a : Int → Bool) (x : Int) (t : Nat) :
    observe P (pairRun P a x) t (role x) = cycleObserve P a t x ∧
    observe P (pairRun P a x) t (role (x+1)) = cycleObserve P a t (x+1) := by
  obtain ⟨left, right⟩ := pair_states P a x t
  simp only [observe, cycleObserve, left, right, and_self]

/-- Only the two uniform executions use validity. The time belongs to the
particular execution and the chosen nominal observer 0. -/
theorem uniform_decision (P : Protocol 3 S M) (solves : WeakSolves P 1) (b : Bool) :
    ∃ t, observe P (uniformRun b) t 0 = some b := by
  have correct := solves (uniformRun b) (by rw [uniform_faultCount]; decide)
  obtain ⟨t, v, seen⟩ := correct.termination 0 rfl
  have hv := correct.validity b (fun _ => rfl) (fun _ => rfl) 0 rfl t v seen
  exact ⟨t, hv ▸ seen⟩

/-- The two observations are embedded at their respective boundaries in this same pair run. -/
theorem adjacent_agreement (P : Protocol 3 S M) (a : Int → Bool) (x : Int)
    (correct : WeakCorrect P (pairRun P a x)) {t u : Nat} {v w : Bool}
    (left : cycleObserve P a t x = some v) (right : cycleObserve P a u (x+1) = some w) :
    v = w :=
  correct.agreement _ _ (by simp [pairRun]) (by simp [pairRun]) t u v w
    ((pair_observations P a x t).1.trans left) ((pair_observations P a x u).2.trans right)

/-- Carry an actual observed event across d edges. On each edge termination
supplies the outgoing witness in the very execution that compares the two events. -/
theorem propagate_event (P : Protocol 3 S M) (solves : WeakSolves P 1)
    (a : Int → Bool) (x : Int) (v : Bool) (start : ∃ t, cycleObserve P a t x = some v)
    (d : Nat) : ∃ t, cycleObserve P a t (x+d) = some v := by
  induction d with
  | zero => simpa using start
  | succ d ih =>
    let y := x + (d : Int)
    have correct := solves (pairRun P a y) (pair_faultCount P a y).le
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, w, hw⟩ := correct.termination (role (y+1)) (by simp [pairRun])
    rw [(pair_observations P a y u).2] at hw
    have eq := adjacent_agreement P a y correct ht hw
    subst w
    exact ⟨u, by simpa [y, Int.add_assoc] using hw⟩

/-- Geometry of the two witness intervals, including the complementary arc
used to compute the distance on the circle of circumference 12k. -/
structure CenterGeometry (t₀ t₁ k : Nat) : Prop where
  falseTime : t₀ < k
  trueTime : t₁ < k
  length_ge : 12 ≤ 12*k
  length_dvd : 3 ∣ 12*k
  falseRole : role (3*(k : Int)) = 0
  trueRole : role (9*(k : Int)) = 0
  falseArc : 0 ≤ 3*(k : Int) - t₀ ∧ 3*(k : Int) + t₀ < 6*k
  trueArc : 6*(k : Int) ≤ 9*(k : Int) - t₁ ∧ 9*(k : Int) + t₁ < 12*k
  distance : min (9*k - 3*k) (12*k - (9*k - 3*k)) = 6*k
  separated : t₀ + t₁ < 6*k

theorem sized_geometry (t₀ t₁ : Nat) : CenterGeometry t₀ t₁ (t₀+t₁+1) := by
  let k := t₀+t₁+1
  change CenterGeometry t₀ t₁ k
  constructor
  · omega
  · omega
  · omega
  · exact ⟨4*k, by omega⟩
  · apply (role_eq _ 0).mpr
    change (3*(k : Int)) % 3 = 0
    omega
  · apply (role_eq _ 0).mpr
    change (9*(k : Int)) % 3 = 0
    omega
  · dsimp [k]; omega
  · dsimp [k]; omega
  · omega
  · omega

/-- Failure-free, all-equal inputs force opposite decisions at the two centers.
The one-fault executions contribute only termination and cross-time agreement. -/
theorem no_three_process_weak_protocol (P : Protocol 3 S M) : ¬ WeakSolves P 1 := by
  intro solves
  obtain ⟨t₀, h₀⟩ := uniform_decision P solves false
  obtain ⟨t₁, h₁⟩ := uniform_decision P solves true
  let k := t₀+t₁+1
  let a := ringInput (2*k)
  have g : CenterGeometry t₀ t₁ k := sized_geometry t₀ t₁
  have inputAt (y : Int) (lo : 0 ≤ y) (hi : y < 12*k) : a y = decide (6*(k : Int) ≤ y) := by
    dsimp only [a, ringInput]
    rw [show 6*((2*k : Nat) : Int) = 12*k by omega, Int.emod_eq_of_lt lo hi]
    rw [show 3*((2*k : Nat) : Int) = 6*k by omega]
  have atCenter (b : Bool) (t : Nat) (x : Int) (hx : role x = 0)
      (ball : ∀ y, x-t ≤ y → y ≤ x+t → a y = b)
      (decision : observe P (uniformRun b) t 0 = some b) : cycleObserve P a t x = some b := by
    unfold cycleObserve
    rw [uniform_state_of_ball P a t x b ball, hx]
    exact decision
  have left : cycleObserve P a t₀ (3*k) = some false := by
    apply atCenter false t₀ _ g.falseRole _ h₀
    intro y lo hi
    have arc := g.falseArc
    rw [inputAt y (by omega) (by omega)]
    exact decide_eq_false (by omega)
  have right : cycleObserve P a t₁ (9*k) = some true := by
    apply atCenter true t₁ _ g.trueRole _ h₁
    intro y lo hi
    have arc := g.trueArc
    rw [inputAt y (by omega) (by omega)]
    exact decide_eq_true (by omega)
  obtain ⟨u, carried⟩ := propagate_event P solves a (3*k) false ⟨t₀, left⟩ (6*k)
  rw [show 3*(k : Int) + ((6*k : Nat) : Int) = 9*k by omega] at carried
  let z : Int := 9*k
  have correct := solves (pairRun P a z) (pair_faultCount P a z).le
  have good : (pairRun P a z).good (role z) = true := by simp [pairRun]
  exact Bool.false_ne_true (correct.agreement (role z) (role z) good good u t₁ false true
    ((pair_observations P a z u).1.trans carried) ((pair_observations P a z t₁).1.trans right))

end DistributedAlgorithms.WeakThree

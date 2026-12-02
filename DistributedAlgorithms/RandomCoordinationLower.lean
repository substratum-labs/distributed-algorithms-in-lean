import DistributedAlgorithms.NetworkCoordination
import DistributedAlgorithms.RandomCoordinationBounds

/-! Finite-uniform, fixed-horizon lower bounds for arbitrary local protocols. -/
namespace DistributedAlgorithms.RandomCoordinationLower
open DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission
open DistributedAlgorithms.NetworkCoordination

variable {n W : Nat} {S M : Type}

/-- The tape selects a deterministic protocol and a local terminal observation.
The private input remains the input argument of `Omission.run`. -/
structure Experiment (n W : Nat) (S M : Type) where
  protocol : Fin W → Protocol n Bool S M
  output : Fin W → Fin n → S → Bool
  horizon : Nat

def vote (e : Experiment n W S M) (input : Fin n → Bool) (mask : Mask n)
    (coin : Fin W) (v : Fin n) : Bool :=
  e.output coin v (Omission.run (e.protocol coin) input mask e.horizon v)

def voteCount (e : Experiment n W S M) (input : Fin n → Bool) (mask : Mask n)
    (v : Fin n) : Nat :=
  ((List.finRange W).filter (fun coin => vote e input mask coin v)).length

def bad (e : Experiment n W S M) (input : Fin n → Bool) (mask : Mask n)
    (coin : Fin W) : Bool :=
  decide (∃ a b, vote e input mask coin a ≠ vote e input mask coin b)

def badCount (e : Experiment n W S M) (input : Fin n → Bool)
    (mask : Mask n) : Nat :=
  ((List.finRange W).filter (bad e input mask)).length

/-- Indicator inclusion on one common list of tapes. -/
private theorem count_le_add {α : Type} (xs : List α) (f g d : α → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true ∨ d x = true) :
    (xs.filter f).length ≤ (xs.filter g).length + (xs.filter d).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (by intro y hy; exact h y (by simp [hy]))
    have head := h x (by simp)
    cases hf : f x <;> cases hg : g x <;> cases hd : d x <;>
      simp_all <;> omega

theorem marginal_le (e : Experiment n W S M) (input : Fin n → Bool) (mask : Mask n)
    (a b : Fin n) : voteCount e input mask a ≤ voteCount e input mask b + badCount e input mask := by
  classical
  apply count_le_add
  intro coin _ ha
  by_cases hb : vote e input mask coin b = true
  · exact Or.inl hb
  · right
    simp only [bad, decide_eq_true_eq]
    refine ⟨a,b,?_⟩
    rw [ha]
    exact Ne.symm (Bool.eq_false_iff.mpr hb ▸ Bool.false_ne_true)

theorem badCount_le (e : Experiment n W S M) (input : Fin n → Bool) (mask : Mask n) :
    badCount e input mask ≤ W := by
  simpa [badCount] using List.length_filter_le (bad e input mask) (List.finRange W)

def WeakValid (e : Experiment n W S M) : Prop :=
  ∀ mask coin v, vote e (fun _ => false) mask coin v = false

def Reliable (e : Experiment n W S M) : Prop :=
  ∀ coin v, vote e (fun _ => true) allOpen coin v = true

def Veto (e : Experiment n W S M) : Prop :=
  ∀ input mask coin v w, input w = false → vote e input mask coin v = false

private theorem voteCount_eq (e : Experiment n W S M) (x y : Fin n → Bool)
    (m k : Mask n) (v : Fin n) (h : ∀ c, vote e x m c v = vote e y k c v) :
    voteCount e x m v = voteCount e y k v := by
  simp only [voteCount]
  have heq : (fun c => vote e x m c v) = (fun c => vote e y k c v) := funext h
  rw [heq]

private theorem cut (e : Experiment n W S M) (h : Nat) (a b : Fin n) (hab : a ≠ b) :
    voteCount e (fun _ => true) (roundPrefix (h+1)) a ≤
      voteCount e (fun _ => true) (roundPrefix h) b +
        badCount e (fun _ => true) (midpoint h a) := by
  have h1 : voteCount e (fun _ => true) (roundPrefix (h+1)) a =
      voteCount e (fun _ => true) (midpoint h a) a := by
    apply voteCount_eq
    intro c
    simp only [vote, first_edit]
  have h2 : voteCount e (fun _ => true) (midpoint h a) b =
      voteCount e (fun _ => true) (roundPrefix h) b := by
    apply voteCount_eq
    intro c
    simp only [vote, second_edit _ _ _ _ _ hab]
  rw [h1, ← h2]
  exact marginal_le e _ _ _ _

private theorem other (hn : 2 ≤ n) (a : Fin n) : ∃ b : Fin n, a ≠ b := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  by_cases h : a = z
  · refine ⟨o, ?_⟩
    intro eq
    have := congrArg Fin.val (h.symm.trans eq)
    simp [z, o] at this
  · exact ⟨z, h⟩

private theorem blocked_eq : roundPrefix (n := n) 0 = allBlocked := by
  funext t u v
  simp [roundPrefix, allBlocked]

private theorem base_weak (e : Experiment n W S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (E : Nat) (bound : ∀ input mask, badCount e input mask ≤ E)
    (a : Fin n) : voteCount e (fun _ => true) (roundPrefix 0) a ≤ E := by
  classical
  obtain ⟨b, hab⟩ := other hn a
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have va : voteCount e (fun _ => true) allBlocked a = voteCount e mixed allBlocked a := by
    apply voteCount_eq
    intro c
    simp only [vote]
    rw [Coordination.blocked_locality (e.protocol c) (fun _ => true) mixed a (by simp [mixed])]
  have vb : voteCount e mixed allBlocked b = 0 := by
    have h : ∀ c, vote e mixed allBlocked c b = false := by
      intro c
      have loc := Coordination.blocked_locality (e.protocol c) mixed (fun _ => false) b
        (by simp [mixed, Ne.symm hab]) e.horizon
      unfold vote
      rw [loc]
      exact valid allBlocked c b
    simp [voteCount, h]
  rw [blocked_eq, va]
  have hm := marginal_le e mixed allBlocked a b
  rw [vb, Nat.zero_add] at hm
  exact Nat.le_trans hm (bound mixed allBlocked)

private theorem base_veto (e : Experiment n W S M) (hn : 2 ≤ n)
    (veto : Veto e) (a : Fin n) : voteCount e (fun _ => true) (roundPrefix 0) a = 0 := by
  classical
  obtain ⟨b, hab⟩ := other hn a
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have h : ∀ c, vote e (fun _ => true) allBlocked c a = false := by
    intro c
    have loc := Coordination.blocked_locality (e.protocol c) (fun _ => true) mixed a
      (by simp [mixed]) e.horizon
    unfold vote
    rw [loc]
    exact veto mixed allBlocked c a b (by simp [mixed, Ne.symm hab])
  simp [blocked_eq, voteCount, h]

private theorem descend (e : Experiment n W S M) (hn : 2 ≤ n) (E base : Nat)
    (bound : ∀ input mask, badCount e input mask ≤ E)
    (initial : ∀ a, voteCount e (fun _ => true) (roundPrefix 0) a ≤ base) :
    ∀ h a, voteCount e (fun _ => true) (roundPrefix h) a ≤ base + h * E := by
  intro h
  induction h with
  | zero => intro a; simpa using initial a
  | succ h ih =>
    intro a
    obtain ⟨b, hab⟩ := other hn a
    have hc := cut e h a b hab
    have hb := bound (fun _ => true) (midpoint h a)
    have hi := ih b
    simp only [Nat.succ_mul]
    omega

private theorem full_count (e : Experiment n W S M) (success : Reliable e) (a : Fin n) :
    voteCount e (fun _ => true) (roundPrefix e.horizon) a = W := by
  have eq : voteCount e (fun _ => true) (roundPrefix e.horizon) a =
      voteCount e (fun _ => true) allOpen a := by
    apply voteCount_eq
    intro c
    unfold vote
    rw [Coordination.mask_prefix (e.protocol c) (fun _ => true) (roundPrefix e.horizon) allOpen e.horizon
      (by intro t ht u v; simp [roundPrefix, allOpen, ht])]
  rw [eq]
  have hs : ∀ c, vote e (fun _ => true) allOpen c a = true := fun c => success c a
  simp [voteCount, hs, List.filter_eq_self.mpr]

/-- Any uniform bound on every fixed world's bad-tape count obeys the weak bound. -/
theorem weak_disagreement_lower (e : Experiment n W S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (success : Reliable e) (E : Nat)
    (bound : ∀ input mask, badCount e input mask ≤ E) : W ≤ (e.horizon + 1) * E := by
  let a : Fin n := ⟨0, by omega⟩
  have h := descend e hn E E bound (base_weak e hn valid E bound) e.horizon a
  rw [full_count e success a] at h
  simpa [Nat.add_mul, Nat.add_comm] using h

/-- A strong veto eliminates the extra mixed-world error term. -/
theorem veto_disagreement_lower (e : Experiment n W S M) (hn : 2 ≤ n)
    (veto : Veto e) (success : Reliable e) (E : Nat)
    (bound : ∀ input mask, badCount e input mask ≤ E) : W ≤ e.horizon * E := by
  let a : Fin n := ⟨0, by omega⟩
  have h := descend e hn E 0 bound (fun a => by simp [base_veto e hn veto a]) e.horizon a
  rw [full_count e success a] at h
  simpa using h

/-- Every bounded family of natural counts has an attained maximum, even when
its indexing type is infinite. -/
private theorem attained_max {α : Type} (f : α → Nat) (x : α) (N : Nat)
    (bound : ∀ y, f y ≤ N) : ∃ y, ∀ z, f z ≤ f y := by
  classical
  induction N with
  | zero =>
    refine ⟨x, ?_⟩
    intro z
    have := bound z
    omega
  | succ N ih =>
    by_cases h : ∃ y, f y = N+1
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun z => hy ▸ bound z⟩
    · apply ih
      intro z
      have hz := bound z
      have hne : f z ≠ N+1 := fun eq => h ⟨z, eq⟩
      omega

/-- A single input and mask, selected independently of the coin, witnesses the weak bound. -/
theorem weak_fixed_world (e : Experiment n W S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (success : Reliable e) :
    ∃ input mask, W ≤ (e.horizon + 1) * badCount e input mask := by
  let f : (Fin n → Bool) × Mask n → Nat := fun w => badCount e w.1 w.2
  obtain ⟨world, hw⟩ := attained_max f ((fun _ => false), allBlocked) W
    (fun w => badCount_le e w.1 w.2)
  exact ⟨world.1, world.2, weak_disagreement_lower e hn valid success (f world)
    (fun input mask => hw (input, mask))⟩

/-- A single fixed world witnesses the stronger bound under veto. -/
theorem veto_fixed_world (e : Experiment n W S M) (hn : 2 ≤ n)
    (veto : Veto e) (success : Reliable e) :
    ∃ input mask, W ≤ e.horizon * badCount e input mask := by
  let f : (Fin n → Bool) × Mask n → Nat := fun w => badCount e w.1 w.2
  obtain ⟨world, hw⟩ := attained_max f ((fun _ => false), allBlocked) W
    (fun w => badCount_le e w.1 w.2)
  exact ⟨world.1, world.2, veto_disagreement_lower e hn veto success (f world)
    (fun input mask => hw (input, mask))⟩

/-- The earlier threshold machine as an experiment on its actual `r` tapes. -/
def thresholdExperiment (r : Nat) : Experiment 2 r RandomCoordination.LocalState RandomCoordination.Packet where
  protocol := fun c => RandomCoordination.machine (c.val + 1)
  output := fun _ _ s => RandomCoordination.decision s
  horizon := r

theorem threshold_reliable (r : Nat) : Reliable (thresholdExperiment r) := by
  intro c v
  exact RandomCoordination.reliable_joint_success r c v

theorem threshold_veto (r : Nat) : Veto (thresholdExperiment r) := by
  intro input mask c v w hw
  have hv := RandomCoordination.zero_input_veto r input mask c v w hw
  simpa [RandomCoordination.observe, vote, thresholdExperiment] using hv

theorem threshold_badCount (r : Nat) (input : Fin 2 → Bool) (mask : Mask 2) :
    badCount (thresholdExperiment r) input mask = RandomCoordination.disagreementCount r input mask := by
  classical
  unfold badCount RandomCoordination.disagreementCount
  congr 1
  congr 1
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [bad, decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨a,b,h⟩
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp_all [vote, thresholdExperiment, ne_comm]
  · intro h
    exact ⟨0, 1, h⟩

/-- The threshold protocol has worst-case probability exactly `1/r`, while
any finite-uniform veto experiment with reliable all-one success has a fixed
world whose bad count satisfies the matching cross-multiplied lower bound. -/
theorem threshold_optimal (r : Nat) (hr : 0 < r) :
    (∀ {n W : Nat} {S M : Type} (e : Experiment n W S M),
      2 ≤ n → e.horizon = r → Veto e → Reliable e →
      ∃ input mask, W ≤ r * badCount e input mask) ∧
    (∀ input mask, RandomCoordination.disagreementProbability r hr input mask ≤ 1 / (r : Rat)) ∧
    RandomCoordination.disagreementProbability r hr (fun _ => true)
      (RandomCoordination.lastOneWay r) = 1 / (r : Rat) ∧
    Veto (thresholdExperiment r) ∧ Reliable (thresholdExperiment r) ∧
    (∀ input mask, badCount (thresholdExperiment r) input mask =
      RandomCoordination.disagreementCount r input mask) := by
  refine ⟨?_, RandomCoordination.disagreement_probability_le r hr,
    RandomCoordination.tight_disagreement_probability r hr, threshold_veto r, threshold_reliable r,
    threshold_badCount r⟩
  intro n W S M e hn he hv hs
  obtain ⟨input, mask, h⟩ := veto_fixed_world e hn hv hs
  exact ⟨input, mask, by simpa [he] using h⟩

end DistributedAlgorithms.RandomCoordinationLower

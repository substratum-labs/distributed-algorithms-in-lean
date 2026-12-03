import Std

/-!
Finite single-object histories for Chapter 13, Atomic Objects.
The model follows Herlihy–Wing (1990) and MIT 6.852, class 17.
A cut k lies after the first k events. Completed calls use cuts after
their invocation and before their response. Pending calls may use the
terminal cut. Witness list order breaks ties at shared cuts.
-/

namespace DistributedAlgorithms.SharedMemory.AtomicHistory

structure Key where
  process : Nat
  id : Nat
  deriving DecidableEq, Repr

inductive Event (Input Output : Type) where
  | invoke (key : Key) (input : Input)
  | respond (key : Key) (output : Output)
  deriving DecidableEq, Repr

def Event.key : Event Input Output → Key
  | .invoke k _ | .respond k _ => k

def Event.isInvocation : Event Input Output → Bool
  | .invoke .. => true
  | .respond .. => false

abbrev History (Input Output : Type) := List (Event Input Output)

variable {Input Output State : Type}

def ObservedResponse (h : History Input Output) (k : Key) (r : Fin h.length) : Prop :=
  (h.get r).key = k ∧ (h.get r).isInvocation = false

/-- IDs are local to each process. A process must finish its previous call
before issuing another. Each response matches an earlier invocation. -/
def WellFormed (h : History Input Output) : Prop :=
  (∀ i j : Fin h.length,
    (h.get i).key = (h.get j).key →
    (h.get i).isInvocation = (h.get j).isInvocation → i = j) ∧
  (∀ r : Fin h.length, (h.get r).isInvocation = false →
    ∃ i : Fin h.length, i < r ∧ (h.get i).key = (h.get r).key ∧
      (h.get i).isInvocation = true) ∧
  (∀ i j : Fin h.length, i < j ∧
    (h.get i).isInvocation = true ∧ (h.get j).isInvocation = true ∧
    (h.get i).key.process = (h.get j).key.process →
    ∃ r : Fin h.length, i < r ∧ r < j ∧ ObservedResponse h (h.get i).key r)

structure Chosen (h : History Input Output) where
  key : Key
  input : Input
  output : Output
  invocation : Fin h.length
  response : Option (Fin h.length)
  deriving DecidableEq

variable {h : History Input Output}

def Chosen.Valid (a : Chosen h) : Prop :=
  h.get a.invocation = .invoke a.key a.input ∧
  match a.response with
  | some r => a.invocation < r ∧ h.get r = .respond a.key a.output
  | none => ∀ r : Fin h.length, ¬ ObservedResponse h a.key r

/-- Every observed reply is accounted for. A pending call can supply a
synthesized reply in its chosen output field, or be absent from the list. -/
def Selection (h : History Input Output) (ops : List (Chosen h)) : Prop :=
  WellFormed h ∧
  (∀ a ∈ ops, a.Valid) ∧
  (ops.map Chosen.invocation).Nodup ∧
  (∀ r : Fin h.length, (h.get r).isInvocation = false →
    some r ∈ ops.map Chosen.response)

def RealTime (h : History Input Output) (a b : Chosen h) : Prop :=
  ∃ r : Fin h.length, ObservedResponse h a.key r ∧ r < b.invocation

/-- A possibly nondeterministic sequential specification. -/
def Replay (step : State → Input → Output → State → Prop) :
    State → List (Chosen h) → Prop
  | _, [] => True
  | state, a :: tail => ∃ next, step state a.input a.output next ∧ Replay step next tail

def Linearization
    (step : State → Input → Output → State → Prop) (initial : State)
    (h : History Input Output) (ops : List (Chosen h)) : Prop :=
  Selection h ops ∧ Replay step initial ops ∧
  ops.Pairwise (fun a b => ¬ RealTime h b a)

def Chosen.lower (a : Chosen h) : Nat := a.invocation.val + 1

def Chosen.upper (a : Chosen h) : Nat :=
  match a.response with
  | some r => r.val
  | none => h.length

abbrev Placed (h : History Input Output) := Chosen h × Nat

def InWindow (a : Placed h) : Prop :=
  a.1.lower ≤ a.2 ∧ a.2 ≤ a.1.upper

def Placement (points : List (Placed h)) : Prop :=
  (∀ a ∈ points, InWindow a) ∧ points.Pairwise (fun a b => a.2 ≤ b.2)

def IntervalWitness
    (step : State → Input → Output → State → Prop) (initial : State)
    (h : History Input Output) (points : List (Placed h)) : Prop :=
  Selection h (points.map Prod.fst) ∧ Replay step initial (points.map Prod.fst) ∧
  Placement points

theorem chosen_response_iff {a : Chosen h} (wf : WellFormed h) (valid : a.Valid) (r : Fin h.length) :
    ObservedResponse h a.key r ↔ a.response = some r := by
  obtain ⟨_, reply⟩ := valid
  cases hr : a.response with
  | none =>
    rw [hr] at reply
    constructor
    · intro observed
      exact (reply r observed).elim
    · intro eq
      cases eq
  | some s =>
    rw [hr] at reply
    have hs : ObservedResponse h a.key s := by
      unfold ObservedResponse
      rw [reply.2]
      exact ⟨rfl, rfl⟩
    constructor
    · intro observed
      have eq : s = r := wf.1 s r (hs.1.trans observed.1.symm)
        (hs.2.trans observed.2.symm)
      exact congrArg some eq
    · intro eq
      cases eq
      exact hs

theorem realTime_iff_upper_lt {a b : Chosen h}
    (wf : WellFormed h) (aValid : a.Valid) (bValid : b.Valid) :
    RealTime h a b ↔ a.upper < b.lower := by
  unfold RealTime
  simp only [chosen_response_iff wf aValid]
  cases hr : a.response with
  | none =>
    have terminal : b.lower ≤ h.length := b.invocation.isLt
    simp [Chosen.upper, hr, Nat.not_lt_of_ge terminal]
  | some r =>
    have observed := (chosen_response_iff wf aValid r).mpr hr
    have distinct : r.val ≠ b.invocation.val := by
      intro eq
      have indexEq : r = b.invocation := Fin.ext eq
      have replyKind := observed.2
      rw [indexEq, bValid.1] at replyKind
      exact Bool.noConfusion replyKind
    have align : r.val < b.lower ↔ r.val < b.invocation.val := by
      exact ⟨fun lt => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) distinct,
        Nat.lt_succ_of_lt⟩
    simp [Chosen.upper, hr, align, Fin.lt_def]

private theorem placement_respects_time
    (wf : WellFormed h) {points : List (Placed h)}
    (valid : ∀ a ∈ points, a.1.Valid) (placement : Placement points) :
    points.Pairwise (fun a b => ¬ RealTime h b.1 a.1) := by
  obtain ⟨windows, increasing⟩ := placement
  induction points with
  | nil => exact List.Pairwise.nil
  | cons a tail ih =>
    obtain ⟨orderedHead, orderedTail⟩ := List.pairwise_cons.mp increasing
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb reverseTime
      have aWindow := windows a (by simp)
      have bWindow := windows b (List.mem_cons_of_mem _ hb)
      have bValid := valid b (List.mem_cons_of_mem _ hb)
      have aValid := valid a (by simp)
      have earlier := (realTime_iff_upper_lt wf bValid aValid).mp reverseTime
      exact (Nat.not_lt_of_ge
        (Nat.le_trans aWindow.1 (Nat.le_trans (orderedHead b hb) bWindow.2))) earlier
    · exact ih (fun b hb => valid b (List.mem_cons_of_mem _ hb))
        (fun b hb => windows b (List.mem_cons_of_mem _ hb)) orderedTail

theorem interval_sound
    {step : State → Input → Output → State → Prop} {initial : State}
    {points : List (Placed h)} (witness : IntervalWitness step initial h points) :
    Linearization step initial h (points.map Prod.fst) := by
  obtain ⟨selection, replay, placement⟩ := witness
  refine ⟨selection, replay, List.pairwise_map.mpr ?_⟩
  exact placement_respects_time selection.1
    (fun a ha => selection.2.1 a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩)) placement

/-- Place each operation at the earliest cut allowed by the preceding point. -/
def placeFrom (floor : Nat) : List (Chosen h) → List (Placed h)
  | [] => []
  | a :: tail =>
    let point := max floor a.lower
    (a, point) :: placeFrom point tail

@[simp] theorem placeFrom_ops (floor : Nat) (ops : List (Chosen h)) :
    (placeFrom floor ops).map Prod.fst = ops := by
  induction ops generalizing floor with
  | nil => rfl
  | cons a tail ih => simp [placeFrom, ih]

private theorem greedy_placement (floor : Nat) (ops : List (Chosen h))
    (own : ∀ a ∈ ops, a.lower ≤ a.upper)
    (floorBound : ∀ a ∈ ops, floor ≤ a.upper)
    (cross : ops.Pairwise (fun a b => a.lower ≤ b.upper)) :
    (∀ p ∈ placeFrom floor ops, floor ≤ p.2 ∧ InWindow p) ∧
    (placeFrom floor ops).Pairwise (fun a b => a.2 ≤ b.2) := by
  induction ops generalizing floor with
  | nil => simp [placeFrom]
  | cons a tail ih =>
    obtain ⟨headBound, tailBound⟩ := List.pairwise_cons.mp cross
    let point := max floor a.lower
    have bound : ∀ b ∈ tail, point ≤ b.upper := fun b hb =>
      Nat.max_le.mpr ⟨floorBound b (List.mem_cons_of_mem _ hb), headBound b hb⟩
    obtain ⟨tailWindows, tailOrder⟩ := ih point
      (fun b hb => own b (List.mem_cons_of_mem _ hb)) bound tailBound
    change (∀ p ∈ (a, point) :: placeFrom point tail, floor ≤ p.2 ∧ InWindow p) ∧
      ((a, point) :: placeFrom point tail).Pairwise (fun a b => a.2 ≤ b.2)
    have floorLe : floor ≤ point := Nat.le_max_left _ _
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨floorLe, Nat.le_max_right _ _,
          Nat.max_le.mpr ⟨floorBound a (by simp), own a (by simp)⟩⟩
      · exact ⟨Nat.le_trans floorLe (tailWindows p hp).1, (tailWindows p hp).2⟩
    · exact List.pairwise_cons.mpr ⟨fun p hp => (tailWindows p hp).1, tailOrder⟩

/-- A valid sequence that respects real time admits nondecreasing cuts,
even when it selects only one object's operations from a larger history. -/
theorem placement_of_valid_order {ops : List (Chosen h)}
    (wf : WellFormed h) (valid : ∀ a ∈ ops, a.Valid)
    (order : ops.Pairwise (fun a b => ¬ RealTime h b a)) :
    Placement (placeFrom 0 ops) := by
  have own : ∀ a ∈ ops, a.lower ≤ a.upper := by
    intro a ha
    have reply := (valid a ha).2
    cases hr : a.response with
    | none =>
      rw [Chosen.upper, hr]
      exact a.invocation.isLt
    | some r =>
      rw [hr] at reply
      rw [Chosen.upper, hr]
      exact reply.1
  have cross : ops.Pairwise (fun a b => a.lower ≤ b.upper) := by
    induction ops with
    | nil => exact List.Pairwise.nil
    | cons a tail ih =>
      obtain ⟨headTime, tailTime⟩ := List.pairwise_cons.mp order
      apply List.pairwise_cons.mpr
      constructor
      · intro b hb
        apply Nat.le_of_not_gt
        intro before
        exact headTime b hb ((realTime_iff_upper_lt wf
          (valid b (List.mem_cons_of_mem _ hb)) (valid a (by simp))).mpr before)
      · exact ih (fun b hb => valid b (List.mem_cons_of_mem _ hb)) tailTime
          (fun b hb => own b (List.mem_cons_of_mem _ hb))
  obtain ⟨points, increasing⟩ := greedy_placement 0 ops own
    (fun _ _ => Nat.zero_le _) cross
  exact ⟨fun p hp => (points p hp).2, increasing⟩

theorem interval_complete
    {step : State → Input → Output → State → Prop} {initial : State}
    {ops : List (Chosen h)} (linear : Linearization step initial h ops) :
    IntervalWitness step initial h (placeFrom 0 ops) := by
  obtain ⟨selection, replay, order⟩ := linear
  exact ⟨by simpa using selection, by simpa using replay,
    placement_of_valid_order selection.1 selection.2.1 order⟩

theorem linearization_iff_interval
    {step : State → Input → Output → State → Prop} {initial : State}
    {ops : List (Chosen h)} :
    Linearization step initial h ops ↔
      ∃ points : List (Placed h),
        points.map Prod.fst = ops ∧ IntervalWitness step initial h points := by
  constructor
  · intro linear
    exact ⟨placeFrom 0 ops, placeFrom_ops 0 ops, interval_complete linear⟩
  · rintro ⟨points, rfl, witness⟩
    exact interval_sound witness

end DistributedAlgorithms.SharedMemory.AtomicHistory

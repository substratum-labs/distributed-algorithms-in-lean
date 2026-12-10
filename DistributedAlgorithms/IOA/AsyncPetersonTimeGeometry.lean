import DistributedAlgorithms.IOA.AsyncPetersonPhases
import Mathlib.Logic.Function.Iterate

namespace DistributedAlgorithms.AsyncPeterson

open DistributedAlgorithms.Ring
open Function

/-! Phase geometry for bounding backwards causal routes in Peterson election.
A lifted position is its backwards offset along repeated turns of the ring. -/

structure PhaseMarks (circumference : Nat) where
  active : Nat → Prop
  next : Nat → Nat
  before_next : ∀ p, p < next p
  next_active : ∀ p, active (next p)
  first_active : ∀ {p q}, p < q → active q → next p ≤ q
  next_within_turn : ∀ p, next p ≤ p+circumference

variable {n : Nat}

namespace PhaseMarks

theorem next_mono (phase : PhaseMarks n) : Monotone phase.next := by
  intro p q order
  exact phase.first_active (order.trans_lt (phase.before_next q)) (phase.next_active q)

def two (phase : PhaseMarks n) (p : Nat) : Nat :=
  phase.next (phase.next p)

def four (phase : PhaseMarks n) (p : Nat) : Nat :=
  phase.two (phase.two p)

theorem two_mono (phase : PhaseMarks n) : Monotone phase.two :=
  phase.next_mono.comp phase.next_mono

theorem four_mono (phase : PhaseMarks n) : Monotone phase.four :=
  phase.two_mono.comp phase.two_mono

theorem two_within_turns (phase : PhaseMarks n) (p : Nat) : phase.two p ≤ p+2*n := by
  have first := phase.next_within_turn p
  have second := phase.next_within_turn (phase.next p)
  unfold two
  omega

theorem four_within_turns (phase : PhaseMarks n) (p : Nat) : phase.four p ≤ p+4*n := by
  have first := phase.two_within_turns p
  have second := phase.two_within_turns (phase.two p)
  unfold four
  omega

/-- The next phase keeps a subset of the active vertices, never two
consecutive vertices of the old active cycle. -/
structure Separated (fine coarse : PhaseMarks n) : Prop where
  subset : ∀ p, coarse.active p → fine.active p
  not_adjacent : ∀ p, coarse.active p → ¬ coarse.active (fine.next p)

theorem two_fine_le_coarse {fine coarse : PhaseMarks n} (sep : fine.Separated coarse)
    {p : Nat} (here : coarse.active p) : fine.two p ≤ coarse.next p := by
  have arrival := coarse.next_active p
  have old := sep.subset _ arrival
  have bound := fine.first_active (coarse.before_next p) old
  have different : fine.next p ≠ coarse.next p := by
    intro equality
    exact sep.not_adjacent p here (equality ▸ arrival)
  apply fine.first_active _ old
  omega

theorem four_fine_le_two_coarse {fine coarse : PhaseMarks n} (sep : fine.Separated coarse)
    {p : Nat} (here : coarse.active p) : fine.four p ≤ coarse.two p :=
  (fine.two_mono (two_fine_le_coarse sep here)).trans
    (two_fine_le_coarse sep (coarse.next_active p))

end PhaseMarks

section PhysicalRing

variable [NeZero n]

private theorem previous_walk {i : Fin n} {d : Nat} (proper : d < n) :
    advance i (n-(d+1)) = advance (prev i) (n-d) := by
  unfold prev
  rw [advance_add,show n-1+(n-d) = (n-(d+1))+n by omega,← advance_add,advance_lap]

private theorem iterated_previous (i : Fin n) {d : Nat} (fits : d ≤ n) :
    (prev^[d]) i = advance i (n-d) := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply,ih _ (by omega)]
    exact (previous_walk (by omega)).symm

private theorem active_distance_bound {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) :
    activeDistance active nonempty i < n := by
  classical
  have found : ∃ d, d < n ∧ active (advance i (n-d)) ≠ none := by
    obtain ⟨a,present⟩ := nonempty
    by_cases same : a = i
    · subst a
      exact ⟨0,Nat.pos_of_ne_zero (NeZero.ne n),by simpa using present⟩
    · obtain ⟨d,pos,limit,meet⟩ := reaches_before_lap i a same
      exact ⟨n-d,by omega,by simpa [show n-(n-d) = d by omega,meet] using present⟩
  change Nat.find found < n
  exact (Nat.find_spec found).1

private theorem active_distance_min {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) {d : Nat}
    (legal : d < n) (present : active (advance i (n-d)) ≠ none) :
    activeDistance active nonempty i ≤ d := by
  classical
  unfold activeDistance
  exact Nat.find_min' _ ⟨legal,present⟩

theorem lifted_previous_at_distance {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) :
    (prev^[previousDistance active nonempty i]) i = previousActive active nonempty i := by
  let d := activeDistance active nonempty (prev i)
  have legal : d < n := active_distance_bound nonempty (prev i)
  change (prev^[d+1]) i = advance (prev i) (n-d)
  rw [Function.iterate_succ_apply,iterated_previous (prev i) legal.le]

private theorem preceding_positions_inactive {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) {d : Nat}
    (positive : 0 < d) (tooEarly : d < previousDistance active nonempty i) :
    active ((prev^[d]) i) = none := by
  let nearest := activeDistance active nonempty (prev i)
  have legal : nearest < n := active_distance_bound nonempty (prev i)
  change d < nearest+1 at tooEarly
  by_contra found
  have distance : d = (d-1)+1 := by omega
  rw [distance,Function.iterate_succ_apply,iterated_previous (prev i) (by omega)] at found
  have minimal := active_distance_min nonempty (prev i) (d := d-1) (by omega) found
  change nearest ≤ d-1 at minimal
  omega

def backwardsLift (origin : Fin n) (offset : Nat) : Fin n := (prev^[offset]) origin

private theorem backwards_lift_add (origin : Fin n) (base distance : Nat) :
    backwardsLift origin (base+distance) = (prev^[distance]) (backwardsLift origin base) := by
  unfold backwardsLift
  rw [Nat.add_comm,Function.iterate_add_apply]

/-- The active markers of the actual Peterson phase, lifted to offsets
that count whole laps as well as positions within a lap. -/
noncomputable def physicalMarks (origin : Fin n) (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) : PhaseMarks n where
  active offset := active (backwardsLift origin offset) ≠ none
  next p := p + previousDistance active nonempty (backwardsLift origin p)
  before_next p := by unfold previousDistance; omega
  next_active p := by
    rw [backwards_lift_add,lifted_previous_at_distance]
    exact previous_active nonempty _
  first_active {p q} earlier marked := by
    by_contra! shorter
    have offset : q = p+(q-p) := by omega
    rw [offset,backwards_lift_add] at marked
    exact marked (preceding_positions_inactive nonempty _ (by omega) (by omega))
  next_within_turn p := by
    unfold previousDistance
    have within := active_distance_bound nonempty (prev (backwardsLift origin p))
    omega

theorem physical_marks_next_node (origin : Fin n) (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) (p : Nat) :
    backwardsLift origin ((physicalMarks origin active nonempty).next p) =
      previousActive active nonempty (backwardsLift origin p) := by
  change backwardsLift origin (p+previousDistance active nonempty (backwardsLift origin p)) = _
  rw [backwards_lift_add,lifted_previous_at_distance]

private theorem survivor_inequalities {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i : Fin n}
    (survives : (layoutOfActive active nonempty).next i ≠ none) :
    active i ≠ none ∧
      (active i).getD 0 < (active (previousActive active nonempty i)).getD 0 ∧
      (active (previousActive active nonempty (previousActive active nonempty i))).getD 0 <
        (active (previousActive active nonempty i)).getD 0 := by
  have first : (layoutOfActive active nonempty).first (prev i) =
      (active (previousActive active nonempty i)).getD 0 := rfl
  have second : (layoutOfActive active nonempty).second (prev i) =
      (active (previousActive active nonempty (previousActive active nonempty i))).getD 0 := rfl
  have formula :
      (layoutOfActive active nonempty).next i =
      (active i).bind (fun own =>
        if max own ((layoutOfActive active nonempty).second (prev i)) <
            (layoutOfActive active nonempty).first (prev i)
        then some ((layoutOfActive active nonempty).first (prev i)) else none) := rfl
  rw [formula,first,second] at survives
  cases hi : active i with
  | none => simp [hi] at survives
  | some own =>
    simp only [hi,Option.bind_some] at survives
    split at survives
    next wins => exact ⟨by simp,(max_lt_iff.mp wins).1,(max_lt_iff.mp wins).2⟩
    next => contradiction

/-- The transition used by the real Peterson FIFO certificate preserves
the subset and spacing needed for the lifted route bound. -/
theorem physical_marks_separated (origin : Fin n) {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none)
    (more : ∃ i, (layoutOfActive active nonempty).next i ≠ none) :
    (physicalMarks origin active nonempty).Separated
      (physicalMarks origin (layoutOfActive active nonempty).next more) := by
  refine ⟨fun p kept => (survivor_inequalities nonempty kept).1,?_⟩
  intro p kept before
  change (layoutOfActive active nonempty).next
    (backwardsLift origin ((physicalMarks origin active nonempty).next p)) ≠ none at before
  rw [physical_marks_next_node] at before
  have far := (survivor_inequalities nonempty kept).2.2
  have near := (survivor_inequalities nonempty before).2.1
  exact (Nat.not_lt_of_ge far.le) near

end PhysicalRing

noncomputable def nextReached (phase : PhaseMarks n) (p : Nat) : Nat := by
  classical
  exact if phase.active p then p else phase.next p

theorem next_reached_le_next (phase : PhaseMarks n) (p : Nat) :
    nextReached phase p ≤ phase.next p := by
  classical
  unfold nextReached
  split
  · exact (phase.before_next _).le
  · rfl

theorem next_reached_one_step (phase : PhaseMarks n) (p : Nat) :
    nextReached phase (p+1) ≤ phase.next p := by
  classical
  unfold nextReached
  split
  · exact Nat.succ_le_of_lt (phase.before_next p)
  · rename_i blocked
    have strict : p+1 < phase.next p := by
      have bound := phase.before_next p
      by_contra! not
      have same : phase.next p = p+1 := by omega
      exact blocked (same ▸ phase.next_active p)
    exact phase.first_active strict (phase.next_active p)

/-- A ranked event on a backwards dependency path. The layer orders
the finitely many kinds of action at a fixed link and passage rank. -/
structure RankedEvent (layers : Nat) where
  offset : Nat
  passage : Nat
  layer : Fin layers

variable {layers : Nat}

def RankedEdge (start finish : RankedEvent layers) : Prop :=
  start.offset ≤ finish.offset ∧ finish.passage ≤ start.passage ∧
    (start.offset < finish.offset ∨ finish.passage < start.passage ∨ finish.layer < start.layer)

inductive RankedWalk : RankedEvent layers → RankedEvent layers → Nat → Prop where
  | empty (e : RankedEvent layers) : RankedWalk e e 0
  | step {a b c : RankedEvent layers} {steps : Nat} :
      RankedEdge a b → RankedWalk b c steps → RankedWalk a c (steps+1)

private def eventPotential (ceiling : Nat) (e : RankedEvent layers) : Nat :=
  layers*(e.offset+(ceiling-e.passage))+(layers-1-e.layer.val)

private theorem ranked_edge_increases {a b : RankedEvent layers} {ceiling : Nat}
    (edge : RankedEdge a b) (fits : a.passage ≤ ceiling) :
    eventPotential ceiling a < eventPotential ceiling b := by
  obtain ⟨space,rank,changes⟩ := edge
  have aLayer := a.layer.isLt
  have bLayer := b.layer.isLt
  unfold eventPotential
  by_cases advances : a.offset+(ceiling-a.passage) < b.offset+(ceiling-b.passage)
  · have jump := Nat.mul_le_mul_left layers (Nat.succ_le_of_lt advances)
    rw [Nat.mul_succ] at jump
    omega
  · have same : a.offset+(ceiling-a.passage) = b.offset+(ceiling-b.passage) := by omega
    have layer : b.layer.val < a.layer.val := by
      rcases changes with moves | drops | within
      · omega
      · omega
      · exact within
    rw [same]
    omega

private theorem ranked_walk_counts {a b : RankedEvent layers} {steps ceiling : Nat}
    (walk : RankedWalk a b steps) (fits : a.passage ≤ ceiling) :
    eventPotential ceiling a + steps ≤ eventPotential ceiling b := by
  induction walk with
  | empty => simp
  | step edge rest ih =>
    have positive := ranked_edge_increases edge fits
    have tail := ih (edge.2.1.trans fits)
    omega

/-- Rank decreases are charged globally, including those that occur
without a physical hop. A same-position FIFO chain may be long, yet
it cannot spend the same passage rank twice. -/
theorem dependency_steps_of_displacement {first last : RankedEvent layers} {steps : Nat}
    (walk : RankedWalk first last steps)
    (geometry : last.offset ≤ first.offset+4*n) :
    steps ≤ layers*(4*n+first.passage)+(layers-1) := by
  have count := ranked_walk_counts walk (ceiling := first.passage) le_rfl
  have lower : layers*first.offset ≤ eventPotential first.passage first := by
    simp only [eventPotential,Nat.sub_self,Nat.add_zero]
    omega
  have upper : eventPotential first.passage last ≤
      layers*(first.offset+(4*n+first.passage))+(layers-1) := by
    unfold eventPotential
    exact Nat.add_le_add
      (Nat.mul_le_mul_left layers (by omega)) (Nat.sub_le ..)
  rw [Nat.mul_add] at upper
  omega

end DistributedAlgorithms.AsyncPeterson

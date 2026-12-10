import DistributedAlgorithms.IOA.AsyncPetersonTimeGeometry
import DistributedAlgorithms.IOA.AsyncPetersonTimedRanks

namespace DistributedAlgorithms.AsyncPeterson

open DistributedAlgorithms.IOA
open scoped NNReal

/-- Events are indexed by phase and by the backwards offset of their process.
A delivery is indexed by the sender of its physical channel. -/
inductive TimingKind
  | sendFirst | deliverFirst | readFirst | sendSecond | deliverSecond | readSecond | finish
  deriving DecidableEq

structure TimingEvent where
  phase : Nat
  offset : Nat
  kind : TimingKind
  deriving DecidableEq

variable {n : Nat}

abbrev TimingMarks (n : Nat) := Nat → PhaseMarks n

/-- Each edge points from an occurrence to one required occurrence. At
a relay, the phase's final control occurrence is its second read. -/
inductive TimingDependency (marks : TimingMarks n) : TimingEvent → TimingEvent → Prop where
  | firstSendFIFO (k x : Nat) :
      TimingDependency marks ⟨k+1,x,.sendFirst⟩ ⟨k,x,.sendSecond⟩
  | activeStart (k x : Nat) : (marks (k+1)).active x →
      TimingDependency marks ⟨k+1,x,.sendFirst⟩ ⟨k,x,.finish⟩
  | forwardFirst (k x : Nat) : ¬ (marks k).active x →
      TimingDependency marks ⟨k,x,.sendFirst⟩ ⟨k,x,.readFirst⟩
  | firstDeliverySend (k x : Nat) :
      TimingDependency marks ⟨k,x,.deliverFirst⟩ ⟨k,x,.sendFirst⟩
  | firstDeliveryFIFO (k x : Nat) :
      TimingDependency marks ⟨k+1,x,.deliverFirst⟩ ⟨k,x,.deliverSecond⟩
  | firstReadControl (k x : Nat) :
      TimingDependency marks ⟨k+1,x,.readFirst⟩ ⟨k,x,.finish⟩
  | firstReadInput (k x : Nat) :
      TimingDependency marks ⟨k,x,.readFirst⟩ ⟨k,x+1,.deliverFirst⟩
  | secondSendFIFO (k x : Nat) :
      TimingDependency marks ⟨k,x,.sendSecond⟩ ⟨k,x,.sendFirst⟩
  | activeSecond (k x : Nat) : (marks k).active x →
      TimingDependency marks ⟨k,x,.sendSecond⟩ ⟨k,x,.readFirst⟩
  | forwardSecond (k x : Nat) : ¬ (marks k).active x →
      TimingDependency marks ⟨k,x,.sendSecond⟩ ⟨k,x,.readSecond⟩
  | secondDeliverySend (k x : Nat) :
      TimingDependency marks ⟨k,x,.deliverSecond⟩ ⟨k,x,.sendSecond⟩
  | secondDeliveryFIFO (k x : Nat) :
      TimingDependency marks ⟨k,x,.deliverSecond⟩ ⟨k,x,.deliverFirst⟩
  | secondReadControl (k x : Nat) :
      TimingDependency marks ⟨k,x,.readSecond⟩ ⟨k,x,.readFirst⟩
  | secondReadInput (k x : Nat) :
      TimingDependency marks ⟨k,x,.readSecond⟩ ⟨k,x+1,.deliverSecond⟩
  | finishControl (k x : Nat) :
      TimingDependency marks ⟨k,x,.finish⟩ ⟨k,x,.readSecond⟩

  | finishInput (k x : Nat) :
      TimingDependency marks ⟨k,x,.finish⟩ ⟨k,x+1,.deliverSecond⟩

namespace TimingEvent

def passage (event : TimingEvent) : Nat :=
  2*event.phase + match event.kind with
    | .sendFirst | .deliverFirst | .readFirst => 0
    | .sendSecond | .deliverSecond | .readSecond | .finish => 1

def layer (kind : TimingKind) : Fin 4 :=
  match kind with
  | .deliverFirst | .deliverSecond => 3
  | .sendFirst | .sendSecond => 2
  | .finish => 1
  | .readFirst | .readSecond => 0

def ranked (event : TimingEvent) : RankedEvent 4 :=
  ⟨event.offset,event.passage,layer event.kind⟩

noncomputable def frontier (marks : TimingMarks n) (event : TimingEvent) : Nat :=
  let phase := marks event.phase
  let x := event.offset
  match event.kind with
  | .sendFirst | .deliverFirst => nextReached phase x
  | .readFirst => phase.next x
  | .sendSecond | .deliverSecond => phase.next (nextReached phase x)
  | .readSecond | .finish => phase.two x

noncomputable def envelope (marks : TimingMarks n) (event : TimingEvent) : Nat :=
  (marks event.phase).two (event.frontier marks)

private theorem reached_active (phase : PhaseMarks n) (x : Nat) :
    phase.active (nextReached phase x) := by
  classical
  unfold nextReached
  split
  · assumption
  · exact phase.next_active _

private theorem offset_le_reached (phase : PhaseMarks n) (x : Nat) :
    x ≤ nextReached phase x := by
  classical
  unfold nextReached
  split
  · rfl
  · exact (phase.before_next _).le

private theorem reached_le_frontier (marks : TimingMarks n) (event : TimingEvent) :
    nextReached (marks event.phase) event.offset ≤ event.frontier marks := by
  obtain ⟨k,x,kind⟩ := event
  cases kind
  all_goals first
    | exact le_rfl
    | exact next_reached_le_next (marks k) x
    | exact ((marks k).before_next _).le
    | exact (next_reached_le_next (marks k) x).trans ((marks k).before_next _).le

private theorem frontier_le_two (marks : TimingMarks n) (event : TimingEvent) :
    event.frontier marks ≤ (marks event.phase).two event.offset := by
  obtain ⟨k,x,kind⟩ := event
  cases kind
  all_goals first
    | exact le_rfl
    | exact ((marks k).before_next _).le
    | exact (next_reached_le_next (marks k) x).trans ((marks k).before_next _).le
    | exact (marks k).next_mono (next_reached_le_next (marks k) x)

theorem offset_le_envelope (marks : TimingMarks n) (event : TimingEvent) :
    event.offset ≤ event.envelope marks := by
  let phase := marks event.phase
  change event.offset ≤ phase.next (phase.next (event.frontier marks))
  exact (offset_le_reached phase event.offset).trans ((reached_le_frontier marks event).trans
    ((phase.before_next _).le.trans (phase.before_next _).le))

theorem envelope_le_four (marks : TimingMarks n) (event : TimingEvent) :
    event.envelope marks ≤ (marks event.phase).four event.offset :=
  (marks event.phase).two_mono (frontier_le_two marks event)

end TimingEvent

namespace TimingDependency

variable {marks : TimingMarks n} {a b : TimingEvent}

theorem phase_le (edge : TimingDependency marks a b) : b.phase ≤ a.phase := by
  cases edge <;> simp

theorem ranked (edge : TimingDependency marks a b) : RankedEdge a.ranked b.ranked := by
  cases edge <;> simp [RankedEdge,TimingEvent.ranked,TimingEvent.passage,TimingEvent.layer] <;> omega

private theorem previous_envelope {k : Nat}
    (sep : (marks k).Separated (marks (k+1))) (x : Nat) (source target : TimingKind) :
    (TimingEvent.mk k x target).envelope marks ≤ (TimingEvent.mk (k+1) x source).envelope marks := by
  let fine := marks k
  let coarse := marks (k+1)
  exact (TimingEvent.envelope_le_four marks _).trans
    ((fine.four_mono (TimingEvent.offset_le_reached coarse x)).trans
      ((PhaseMarks.four_fine_le_two_coarse sep (TimingEvent.reached_active coarse x)).trans
        (coarse.two_mono (TimingEvent.reached_le_frontier marks ⟨k+1,x,source⟩))))

theorem envelope_le (separated : ∀ k, k+1 ≤ a.phase → (marks k).Separated (marks (k+1)))
    (edge : TimingDependency marks a b) : b.envelope marks ≤ a.envelope marks := by
  classical
  cases edge with
  | firstSendFIFO k x | activeStart k x _ | firstDeliveryFIFO k x | firstReadControl k x =>
    exact previous_envelope (separated k le_rfl) x _ _
  | firstDeliverySend | secondDeliverySend | finishControl => exact le_rfl
  | forwardFirst k x passive =>
    apply (marks k).two_mono
    simp [TimingEvent.frontier,nextReached,passive]
  | firstReadInput k x =>
    exact (marks k).two_mono (next_reached_one_step (marks k) x)
  | secondSendFIFO k x | secondDeliveryFIFO k x =>
    exact (marks k).two_mono ((marks k).before_next _).le
  | activeSecond k x active =>
    apply (marks k).two_mono
    simp [TimingEvent.frontier,nextReached,active]
  | forwardSecond k x passive =>
    apply (marks k).two_mono
    simp [TimingEvent.frontier,nextReached,passive,PhaseMarks.two]
  | secondReadControl k x =>
    exact (marks k).two_mono ((marks k).before_next _).le
  | secondReadInput k x | finishInput k x =>
    exact (marks k).two_mono ((marks k).next_mono (next_reached_one_step (marks k) x))

end TimingDependency

/-- A path may stop at any dependency, including in the middle of a phase. -/
inductive TimingWalk (marks : TimingMarks n) : TimingEvent → TimingEvent → Nat → Prop where
  | empty (a : TimingEvent) : TimingWalk marks a a 0
  | step {a b c : TimingEvent} {length : Nat} :
      TimingDependency marks a b → TimingWalk marks b c length →
      TimingWalk marks a c (length+1)

namespace TimingWalk

variable {marks : TimingMarks n} {a b : TimingEvent} {length : Nat}

theorem ranked (walk : TimingWalk marks a b length) : RankedWalk a.ranked b.ranked length := by
  induction walk with
  | empty => exact .empty _
  | step edge _ rest => exact .step edge.ranked rest

theorem envelope_le (walk : TimingWalk marks a b length)
    (separated : ∀ k, k+1 ≤ a.phase → (marks k).Separated (marks (k+1))) :
    b.envelope marks ≤ a.envelope marks := by
  induction walk with
  | empty => rfl
  | step edge _ rest =>
    exact (rest (fun k fits => separated k (fits.trans edge.phase_le))).trans
      (edge.envelope_le separated)

theorem length_le (walk : TimingWalk marks a b length)
    (separated : ∀ k, k+1 ≤ a.phase → (marks k).Separated (marks (k+1))) :
    length ≤ 4*(4*n+a.passage)+3 := by
  have position := (b.offset_le_envelope marks).trans ((walk.envelope_le separated).trans
    ((a.envelope_le_four marks).trans ((marks a.phase).four_within_turns a.offset)))
  exact dependency_steps_of_displacement (n := n) walk.ranked position

end TimingWalk

/-- Charge one service bound to each event on the longest prerequisite
path. Validity can restrict the graph to a finite prefix of phases. -/
theorem timing_deadline_of_service {marks : TimingMarks n} {valid : TimingEvent → Prop}
    {ready : TimingEvent → ℝ≥0 → Prop} (cost : ℝ≥0)
    (inherits : ∀ {a b}, TimingDependency marks a b → valid a → valid b)
    (service : ∀ a, valid a → ∀ t,
      (∀ b, TimingDependency marks a b → ready b t) → ready a (t+cost))
    {event : TimingEvent} (legal : valid event)
    (separated : ∀ k, k+1 ≤ event.phase → (marks k).Separated (marks (k+1))) :
    ready event ((↑(4*(4*n+event.passage)+3+1) : ℝ≥0)*cost) := by
  suffices bounded : ∀ d a, valid a →
      (∀ b length, TimingWalk marks a b length → length ≤ d) →
      ready a ((↑(d+1) : ℝ≥0)*cost) from
    bounded _ event legal (fun _ _ walk => walk.length_le separated)
  intro d
  induction d with
  | zero =>
    intro a validA bound
    simpa using service a validA 0 (fun b edge =>
      False.elim (by have := bound b 1 (.step edge (.empty b)); omega))
  | succ d ih =>
    intro a validA bound
    have done := service a validA (↑(d+1)*cost) (fun b edge =>
      ih b (inherits edge validA) (fun c length walk =>
        Nat.le_of_succ_le_succ (bound c (length+1) (.step edge walk))))
    simpa [Nat.cast_add,add_mul] using done

end DistributedAlgorithms.AsyncPeterson

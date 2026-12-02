import DistributedAlgorithms.IOA.FairExtensionPrefix

/-! Lynch, *Distributed Algorithms*, Example 8.3.2 (printed pp. 213–214). -/
namespace DistributedAlgorithms.IOA.ClockRequestFairness

inductive Action where
  | request | tick | clock (time : Nat)
  deriving DecidableEq

abbrev State := Nat × Bool

/-- A request sets the flag even if a previous request is still pending. -/
def system : Automaton State Action where
  role
    | .request => .input
    | .tick => .internal
    | .clock _ => .output
  initial s := s = (0, false)
  step s a t := match a with
    | .request => t = (s.1, true)
    | .tick => t = (s.1 + 1, s.2)
    | .clock v => s.2 = true ∧ v = s.1 ∧ t = (s.1, false)
  initialized := ⟨_, rfl⟩
  step_labeled := by intro s a t _; cases a <;> intro absent <;> cases absent
  input_enabled := by
    intro s a input
    cases a with
    | request => exact ⟨_, rfl⟩
    | tick | clock => contradiction

inductive Task where
  | ticks | replies

instance : Countable Task :=
  Function.Injective.countable (f := fun t : Task => match t with
    | .ticks => false | .replies => true) (by intro a b h; cases a <;> cases b <;> trivial)

/-- The value carried by a clock output has no bearing on its task membership. -/
def tasks : TaskPartition system where
  Task := Task
  member c a := match a with
    | .request => False
    | .tick => c = .ticks
    | .clock _ => c = .replies
  nonempty c := by
    cases c with
    | ticks => exact ⟨.tick, rfl⟩
    | replies => exact ⟨.clock 0, rfl⟩
  covers := by
    intro a
    cases a <;> simp [LocallyControlled, system]
  disjoint := by
    intro c d a hc hd
    cases a <;> first | contradiction | exact hc.trans hd.symm

theorem tick_enabled (s : State) : tasks.Enabled .ticks s :=
  ⟨.tick, (s.1 + 1, s.2), rfl, rfl⟩

theorem reply_enabled_iff (s : State) : tasks.Enabled .replies s ↔ s.2 = true := by
  constructor
  · rintro ⟨a, t, member, step⟩
    cases a <;> first | contradiction | exact step.1
  · intro pending
    exact ⟨.clock s.1, (s.1, false), rfl, pending, rfl, rfl⟩

/-- Ticking from any boundary preserves its flag throughout the infinite suffix. -/
def ticking (s : State) : Path State Action :=
  ⟨s, Word.ofStream fun n => (.tick, (s.1 + n + 1, s.2))⟩

theorem ticking_state (s : State) (n : Nat) : (ticking s).stateAt n = (s.1 + n, s.2) := by
  cases n <;> rfl

theorem ticking_legal (s : State) : (ticking s).Legal system := by
  intro n a t hit
  cases hit
  rw [ticking_state]
  rfl

theorem ticking_fair (v : Nat) : (ticking (v, false)).Fair tasks := by
  intro c
  cases c with
  | ticks => exact Or.inl fun n => ⟨n, le_rfl, .tick, _, rfl, rfl⟩
  | replies =>
    right
    intro n
    exact ⟨n, le_rfl, by simp [reply_enabled_iff, ticking_state]⟩

/-- (a) From the initial state every event is an internal tick. -/
theorem ticks_forever_fair : (ticking (0, false)).IsFairExecution tasks :=
  ⟨⟨rfl, ticking_legal _⟩, ticking_fair 0⟩

/-- Finite fairness would disable the tick task at the terminal boundary. -/
theorem finite_unfair {r : Path State Action} {xs} (finite : r.events = Word.ofList xs) :
    ¬ r.Fair tasks :=
  fun fair => (r.fair_iff_of_finite tasks finite).1 fair .ticks (tick_enabled _)

def threeTicks : Path State Action :=
  Path.ofList (0, false) [(.tick, (1, false)), (.tick, (2, false)), (.tick, (3, false))]

/-- (b) The finite path may stop, but its terminal state admits another tick. -/
theorem three_ticks_unfair : threeTicks.IsExecution system ∧ ¬ threeTicks.Fair tasks := by
  refine ⟨⟨rfl, ?_⟩, finite_unfair rfl⟩
  intro n a t hit
  rcases n with _ | _ | _ | n <;> cases hit <;> rfl

/-- The common prefix ends just after the request, while the counter still reads two. -/
def requestPrefix : List (Action × State) :=
  [(.tick, (1, false)), (.tick, (2, false)), (.request, (2, true))]

def replyPrefix : List (Action × State) :=
  requestPrefix ++ [(.tick, (3, true)), (.tick, (4, true)), (.clock 4, (4, false))]

def answered : Path State Action :=
  (Path.ofList (0, false) replyPrefix).join replyPrefix (ticking (4, false))

/-- (c) Check the reply guard on the sixth event, then use the fair suffix. -/
theorem answered_fair : answered.IsFairExecution tasks := by
  have legal : (Path.ofList (0, false) replyPrefix).Legal system := by
    intro n a t hit
    rcases n with _ | _ | _ | _ | _ | _ | n <;> cases hit <;> repeat constructor
  exact ⟨⟨rfl, Path.join_legal legal rfl rfl (ticking_legal _)⟩,
    Path.join_fair tasks rfl rfl (ticking_fair 4)⟩

def unanswered : Path State Action :=
  (Path.ofList (0, false) requestPrefix).join requestPrefix (ticking (2, true))

theorem unanswered_execution : unanswered.IsExecution system := by
  have legal : (Path.ofList (0, false) requestPrefix).Legal system := by
    intro n a t hit
    rcases n with _ | _ | _ | n <;> cases hit <;> rfl
  exact ⟨rfl, Path.join_legal legal rfl rfl (ticking_legal _)⟩

/-- At successive boundaries the enabled reply carries 2, 3, 4, and so on. -/
theorem unanswered_suffix (n : Nat) :
    unanswered.stateAt (3 + n) = (2 + n, true) ∧
    unanswered.events.get? (3 + n) = some (.tick, (2 + n + 1, true)) := by
  exact ⟨(Path.join_state_add _ _ (xs := requestPrefix) rfl rfl n).trans
    (ticking_state (2, true) n), Word.prepend_get?_add requestPrefix _ n⟩

/-- (d) Past the request each event is a tick and each boundary enables the reply task. -/
theorem unanswered_unfair : ¬ unanswered.Fair tasks := by
  intro fair
  rcases fair .replies with occurs | disabled
  · obtain ⟨m, hm, a, t, hit, member⟩ := occurs 3
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [(unanswered_suffix n).2] at hit
    cases hit
    contradiction
  · obtain ⟨m, hm, off⟩ := disabled 3
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact off ((reply_enabled_iff _).2 (by rw [(unanswered_suffix n).1]))

/-- The four clauses use the same automaton, partition and path fairness predicate. -/
theorem clock_executions :
    (ticking (0, false)).IsFairExecution tasks ∧
    (threeTicks.IsExecution system ∧ ¬ threeTicks.Fair tasks) ∧
    answered.IsFairExecution tasks ∧ (unanswered.IsExecution system ∧ ¬ unanswered.Fair tasks) :=
  ⟨ticks_forever_fair, three_ticks_unfair, answered_fair, unanswered_execution, unanswered_unfair⟩

end DistributedAlgorithms.IOA.ClockRequestFairness

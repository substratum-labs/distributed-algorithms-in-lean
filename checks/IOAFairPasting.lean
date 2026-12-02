import DistributedAlgorithms.IOA.FairPasting

open DistributedAlgorithms.IOA

namespace IOAFairPastingChecks

inductive Node where
  | sender | clock
  deriving DecidableEq

instance : Countable Node :=
  ⟨⟨fun | .sender => 0 | .clock => 1, by intro i j eq; cases i <;> cases j <;> simp_all⟩⟩

inductive Label where
  | startClock | finish | tick
  deriving DecidableEq

open Label

/-- Either output spends the sender's single opportunity to act. -/
def sender : Automaton Bool Label where
  role | tick => .absent | _ => .output
  initial s := s = true
  step s a t := s = true ∧ a ≠ tick ∧ t = false
  initialized := ⟨true, rfl⟩
  step_labeled := by rintro _ a _ ⟨_, ha, _⟩; cases a <;> simp_all
  input_enabled := by intro _ a ha; cases a <;> contradiction

/-- The clock accepts every start. At a positive reading, a private tick can
increase its reading by any positive amount. -/
def clock : Automaton Nat Label where
  role | startClock => .input | finish => .absent | tick => .internal
  initial s := s = 0
  step s a t := match a with
    | startClock => s < t
    | finish => False
    | tick => 0 < s ∧ s < t
  initialized := ⟨0, rfl⟩
  step_labeled := by intro _ a _ st; cases a <;> simp_all
  input_enabled := by
    intro s a ha
    cases a <;> first | contradiction | exact ⟨s+1, Nat.lt_succ_self _⟩

abbrev State : Node → Type | .sender => Bool | .clock => Nat
abbrev Global := (i : Node) → State i

def component : (i : Node) → Automaton (State i) Label | .sender => sender | .clock => clock

theorem compatible : FamilyCompatible component where
  pairwise := by
    intro i j ne a
    cases i <;> cases j <;> cases a <;> simp_all [component, sender, clock]
  finite_participation := by
    intro a
    exact ⟨[Node.sender, .clock].filter (fun i => signature (component i) a), by
      intro i; cases i <;> simp [signature]⟩

def tasks (i : Node) : TaskPartition (component i) where
  Task := Unit
  member _ a := LocallyControlled (component i) a
  nonempty _ := by
    cases i with
    | sender => exact ⟨finish, Or.inl rfl⟩
    | clock => exact ⟨tick, Or.inr rfl⟩
  covers _ := by simp
  disjoint := by intros; rfl

noncomputable abbrev network := familyProduct component compatible
abbrev networkTasks := familyTaskPartition compatible tasks

def sendOnce (a : Label) := Path.ofList true [(a, false)]

private theorem sendOnce_fair {a : Label} (ha : a ≠ tick) :
    (sendOnce a).IsFairExecution (tasks .sender) := by
  refine ⟨⟨rfl, ?_⟩, ((sendOnce a).fair_iff_of_finite _ (xs := [(a, false)]) rfl).2 ?_⟩
  · intro n b t he
    cases n with
    | zero => cases Option.some.inj he; exact ⟨rfl, ha, rfl⟩
    | succ n => contradiction
  · rintro _ ⟨_, _, _, on, _⟩
    contradiction

def ticking : Path Nat Label :=
  ⟨0, Word.cons (startClock, 3) (Word.ofStream (fun n => (tick, 2*n+5)))⟩

private theorem ticking_fair : ticking.IsFairExecution (tasks .clock) := by
  refine ⟨⟨rfl, ?_⟩, fun _ => Or.inl (fun n =>
    ⟨n+1, Nat.le_succ n, tick, 2*n+5, rfl, Or.inr rfl⟩)⟩
  intro n a t he
  match n with
  | 0 => cases Option.some.inj he; exact (by decide : 0 < 3)
  | 1 => cases Option.some.inj he; exact (by decide : 0 < 3 ∧ 3 < 5)
  | n+2 =>
    cases Option.some.inj he
    change 0 < 2*n+5 ∧ 2*n+5 < 2*(n+1)+5
    omega

def supplied : (i : Node) → Path (State i) Label
  | .sender => sendOnce startClock
  | .clock => ticking

private theorem supplied_fair (i : Node) : (supplied i).IsFairExecution (tasks i) := by
  cases i with
  | sender => exact sendOnce_fair (by decide)
  | clock => exact ticking_fair

private theorem start_over : (Word.ofList [startClock]).Over (external network) := by
  intro n a he
  have mem := List.mem_of_getElem? (show [startClock][n]? = some a from he)
  obtain rfl : a = startClock := by simpa using mem
  have output : network.role startClock = .output :=
    familyRole_of_participant component compatible .sender startClock
  simp [external, output]

private theorem supplied_agree (i : Node) : (supplied i).observable (component i) =
    (Word.ofList [startClock]).filter (signature (component i)) := by
  cases i with
  | sender =>
    rw [Path.observable_of_finite _ _ (xs := [(startClock, false)]) rfl, Word.filter_ofList]
    rfl
  | clock =>
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap, Word.filterMap_ofList]
    let keep (e : Label × Nat) := Option.guard (external clock) e.1
    change (Word.cons _ (Word.ofStream _)).filterMap keep = _
    have tail : (Word.ofStream (fun n : Nat => (tick, 2*n+5))).filterMap keep = Word.ofList [] :=
      Word.filterMap_eq_nil _ _ (fun _ => rfl)
    rw [Word.filterMap_cons, tail]
    exact (Word.ofList_cons startClock []).symm

/-- The sender ends in false. The clock receives the same start at reading 3
and then visits 5, 7, … on private ticks. Only the shared start is observable. -/
theorem mixed_execution : ∃ p : Path Global Label, p.IsFairExecution networkTasks ∧
    p.observable network = Word.ofList [startClock] ∧
    p.project sender (fun s => s .sender) = sendOnce startClock ∧
    p.project clock (fun s => s .clock) = ticking := by
  obtain ⟨p, hp, obs, proj⟩ := family_fair_execution_pasting compatible tasks start_over
    supplied supplied_fair supplied_agree
  exact ⟨p, hp, obs, proj .sender, proj .clock⟩

theorem mixed_trace : IsFairTrace networkTasks (Word.ofList [startClock]) :=
  family_fair_trace_pasting compatible tasks start_over
    (fun i => ⟨supplied i, supplied_fair i, supplied_agree i⟩)

def config (ready : Bool) : Global | .sender => ready | .clock => 0

def justFinish := Path.ofList (config true) [(finish, config false)]

private theorem finish_sender : justFinish.project sender (fun s => s .sender) = sendOnce finish := by
  apply (Path.mk.injEq ..).mpr
  exact ⟨rfl, Word.filterMap_ofList ..⟩

theorem finish_clock : justFinish.project clock (fun s => s .clock) = Path.ofList 0 [] := by
  apply (Path.mk.injEq ..).mpr
  exact ⟨rfl, Word.filterMap_ofList ..⟩

/-- The one-event product and its zero-event clock projection have padded
tails. The clock stays at zero with its tick task disabled. -/
theorem finite_execution : justFinish.IsFairExecution networkTasks := by
  have legal : justFinish.Legal network := by
    intro n a t he
    cases n with
    | zero =>
      cases Option.some.inj he
      have output : network.role finish = .output :=
        familyRole_of_participant component compatible .sender finish
      refine ⟨by change network.role finish ≠ _; rw [output]; decide, ?_⟩
      intro i
      cases i with
      | sender => exact ⟨rfl, by decide, rfl⟩
      | clock => rfl
    | succ n => contradiction
  refine ⟨⟨fun i => by cases i <;> rfl, legal⟩, family_fair_of_fair_projections compatible tasks
    justFinish legal ?_⟩
  intro i
  cases i with
  | sender =>
    change (justFinish.project sender (fun s => s .sender)).Fair (tasks .sender)
    rw [finish_sender]
    exact (sendOnce_fair (by decide)).2
  | clock =>
    change (justFinish.project clock (fun s => s .clock)).Fair (tasks .clock)
    rw [finish_clock]
    apply (Path.fair_iff_of_finite _ _ (xs := []) rfl).2
    rintro _ ⟨a, t, member, st⟩
    cases a <;> simp_all [tasks, LocallyControlled, component, clock, Path.stateAt, Path.ofList]

/-- Every initialized fair sender emits one of its outputs. In particular,
an empty observation rules out every fair witness, even with private clock ticks. -/
private theorem sender_empty_not_fair : ¬ IsFairTrace (tasks .sender) (Word.ofList []) := by
  rintro ⟨q, fair, empty⟩
  cases he : q.events.get? 0 with
  | none =>
    have noEvents : q.events = Word.ofList [] :=
      Word.ext (funext fun n => q.events.none_of_le he (Nat.zero_le n))
    have off := (q.fair_iff_of_finite _ noEvents).1 fair.2 ()
    exact off ⟨finish, false, Or.inl rfl, fair.1.1, by decide, rfl⟩
  | some e =>
    obtain ⟨a, t⟩ := e
    have ha : a ≠ tick := (fair.1.2 0 a t he).2.1
    have visible : external (component .sender) a = true := by cases a <;> first | rfl | contradiction
    have first : q.actions.get? 0 = some a := by simp [Path.actions_get?, he]
    have obs := Word.filterMap_at_count q.actions (Option.guard (external (component .sender)))
      (by simp [first, Option.guard, visible] :
        (q.actions.get? 0).bind (Option.guard (external (component .sender))) = some a)
    change (q.observable (component .sender)).get? _ = some a at obs
    rw [empty] at obs
    contradiction

/-- Stopping immediately is legal. No fair product execution can have the
same word, since its projection would be a fair sender with empty observation. -/
theorem empty_trace_without_fair_witness :
    IsTrace network (Word.ofList []) ∧ ¬ IsFairTrace networkTasks (Word.ofList []) := by
  constructor
  · let p := Path.ofList (config true) ([] : List (Label × Global))
    exact ⟨p, ⟨fun i => by cases i <;> rfl, fun _ _ _ he => by contradiction⟩,
      Path.observable_of_finite _ _ (xs := []) rfl⟩
  · intro fair
    have proj := family_fair_trace_projection compatible tasks fair .sender
    exact sender_empty_not_fair (by simpa [Word.filter_ofList] using proj)

#print axioms DistributedAlgorithms.IOA.family_fair_of_fair_projections
#print axioms DistributedAlgorithms.IOA.family_fair_execution_pasting
#print axioms DistributedAlgorithms.IOA.family_fair_trace_pasting
#print axioms mixed_execution
#print axioms mixed_trace
#print axioms finish_clock
#print axioms finite_execution
#print axioms empty_trace_without_fair_witness

end IOAFairPastingChecks

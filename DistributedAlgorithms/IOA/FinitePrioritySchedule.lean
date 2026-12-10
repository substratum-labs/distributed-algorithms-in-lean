import DistributedAlgorithms.IOA.FairExtension
import DistributedAlgorithms.IOA.Simulation

namespace DistributedAlgorithms.IOA

variable {S Act : Type} {A : Automaton S Act}

/-- The delayed class can act only when there is no other enabled class.
Every selected action is locally controlled. -/
def PreferredStep (P : TaskPartition A) (delayed : P.Task) (s : S) (a : Act) : Prop :=
  (∃ c, P.member c a) ∧ (P.member delayed a → ∀ c, c ≠ delayed → ¬ P.Enabled c s)

/-- A finite schedule at this priority stops only when all classes are disabled. -/
inductive PreferredSuffix (P : TaskPartition A) (delayed : P.Task) :
    S → List (Act × S) → S → Prop where
  | done {s} : (∀ c, ¬ P.Enabled c s) → PreferredSuffix P delayed s [] s
  | step {s t u a rest} : PreferredStep P delayed s a → A.step s a t →
      PreferredSuffix P delayed t rest u → PreferredSuffix P delayed s ((a,t)::rest) u

private theorem preferred_enabled (P : TaskPartition A) (delayed : P.Task) (s : S)
    (something : ∃ c, P.Enabled c s) : ∃ a t, PreferredStep P delayed s a ∧ A.step s a t := by
  classical
  by_cases other : ∃ c, c ≠ delayed ∧ P.Enabled c s
  · obtain ⟨c,distinct,a,t,member,move⟩ := other
    exact ⟨a,t,⟨⟨c,member⟩,fun low => (distinct (P.disjoint member low)).elim⟩,move⟩
  · obtain ⟨c,a,t,member,move⟩ := something
    exact ⟨a,t,⟨⟨c,member⟩,fun _ d different enabled => other ⟨d,different,enabled⟩⟩,move⟩

private theorem append_controlled {s t u : S} {as : List Act} {a : Act}
    (initialRun : Execution A s as t) (controlled : ∀ b ∈ as, LocallyControlled A b)
    (move : A.step t a u) (localAction : LocallyControlled A a) :
    Execution A s (as++[a]) u ∧ ∀ b ∈ as++[a], LocallyControlled A b := by
  refine ⟨initialRun.snoc move,?_⟩
  intro b member
  rcases List.mem_append.mp member with former | added
  · exact controlled b former
  · exact (List.mem_singleton.mp added).symm ▸ localAction

/-- A uniform length bound on controlled executions guarantees a checked
finite preferred continuation from any initialized controlled prefix. -/
theorem preferred_continuation (P : TaskPartition A) (delayed : P.Task) (cap : Nat)
    (bound : ∀ {s t as}, A.initial s → Execution A s as t →
      (∀ a ∈ as, LocallyControlled A a) → as.length ≤ cap)
    {s t : S} {labels : List Act} (initial : A.initial s)
    (initialRun : Execution A s labels t) (controlled : ∀ a ∈ labels, LocallyControlled A a) :
    ∃ events u, PreferredSuffix P delayed t events u := by
  classical
  have extend (fuel : Nat) : ∀ {u as}, Execution A s as u →
      (∀ a ∈ as, LocallyControlled A a) → as.length+fuel=cap →
      ∃ events endState, PreferredSuffix P delayed u events endState := by
    induction fuel with
    | zero =>
      intro u as run clean full
      refine ⟨[],u,.done ?_⟩
      intro c active
      obtain ⟨a,v,member,move⟩ := active
      obtain ⟨next,safe⟩ := append_controlled run clean move (P.controlled member)
      have still := bound initial next safe
      rw [List.length_append,List.length_singleton] at still
      omega
    | succ fuel ih =>
      intro u as run clean room
      by_cases enabled : ∃ c, P.Enabled c u
      · obtain ⟨a,v,preferred,move⟩ := preferred_enabled P delayed u enabled
        have ctl : LocallyControlled A a := (P.covers a).mpr preferred.1
        obtain ⟨next,safe⟩ := append_controlled run clean move ctl
        have eq : (as++[a]).length+fuel=cap := by simp only [List.length_append,List.length_singleton]; omega
        obtain ⟨tail,endState,suffix⟩ := ih next safe eq
        exact ⟨(a,v)::tail,endState,.step preferred move suffix⟩
      · exact ⟨[],u,.done (fun c on => enabled ⟨c,on⟩)⟩
  exact extend (cap-labels.length) initialRun controlled (by have h := bound initial initialRun controlled; omega)

namespace PreferredSuffix
variable {P : TaskPartition A} {delayed : P.Task} {s t : S} {events : List (Act × S)}

theorem legal (run : PreferredSuffix P delayed s events t) : (Path.ofList s events).Legal A := by
  induction run with
  | done _ =>
    intro j a u hit
    simp [Path.ofList,Word.ofList] at hit
  | @step s u _ a events _ move _ legalTail =>
    let first := Path.ofList s [(a,u)]
    have legalHead : first.Legal A := by
      intro j b v hit
      cases j with
      | zero => cases Option.some.inj hit; exact move
      | succ j => simp [first,Path.ofList,Word.ofList] at hit
    have joined : first.join [(a,u)] (Path.ofList u events) = Path.ofList s ((a,u)::events) :=
      congrArg (Path.mk s) (Word.ofList_cons ..).symm
    rw [← joined]
    exact Path.join_legal legalHead rfl rfl legalTail

theorem terminal (run : PreferredSuffix P delayed s events t) :
    (Path.ofList s events).stateAt events.length = t ∧ ∀ c, ¬ P.Enabled c t := by
  induction run with
  | done disabled => exact ⟨rfl,disabled⟩
  | @step s u _ a events _ _ _ ih =>
    let first := Path.ofList s [(a,u)]
    have joined : first.join [(a,u)] (Path.ofList u events) = Path.ofList s ((a,u)::events) :=
      congrArg (Path.mk s) (Word.ofList_cons ..).symm
    refine ⟨?_,ih.2⟩
    rw [← joined]
    simpa [Nat.add_comm] using (Path.join_state_add first (Path.ofList u events) (xs := [(a,u)]) rfl rfl events.length).trans ih.1

theorem transit_members (run : PreferredSuffix P delayed s events t) :
    ∀ i a u, (Path.ofList s events).events.get? i = some (a,u) →
      PreferredStep P delayed ((Path.ofList s events).stateAt i) a := by
  induction run with
  | done _ =>
    intro i a u hit
    simp [Path.ofList,Word.ofList] at hit
  | @step s u _ a events prefer _ _ ih =>
    intro j b v hit
    cases j with
    | zero =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact prefer
    | succ j =>
      let first := Path.ofList s [(a,u)]
      have joined : first.join [(a,u)] (Path.ofList u events) = Path.ofList s ((a,u)::events) :=
        congrArg (Path.mk s) (Word.ofList_cons ..).symm
      have state : (Path.ofList s ((a,u)::events)).stateAt (j+1) = (Path.ofList u events).stateAt j := by
        rw [← joined]
        simpa [Nat.add_comm] using Path.join_state_add first (Path.ofList u events) (xs := [(a,u)]) rfl rfl j
      rw [state]
      exact ih j b v hit

end PreferredSuffix

end DistributedAlgorithms.IOA

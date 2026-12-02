import DistributedAlgorithms.IOA.FairProjection
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! # Randomized transitions and fair patterns (Lynch §8.8)

A transition specifies one action and a mathlib `PMF` on successor states.
Its masses sum to one and its nonzero support is at most countable, even
when the state type is uncountable. The pattern fixes an initial state and
chooses a transition from the finite history before each sample. A stop ends
the path at the last sampled state (at the initial state for an empty path).
Fairness tests every supported path against the tasks of N(A).

A finite path is fair exactly when no task is enabled in its final state.
An infinite path is tested against the task fairness condition along the
path. The scheduler may choose a transition from the finite history, but
it cannot choose the sampled successor of that transition.

-/

namespace DistributedAlgorithms.IOA

structure ProbAutomaton (S Act : Type) where
  role : Act → Role
  initial : S → Prop
  transition : S → Act → PMF S → Prop
  initialized : ∃ s, initial s
  labeled : ∀ {s a μ}, transition s a μ → role a ≠ .absent
  input_enabled : ∀ s a, role a = .input → ∃ μ, transition s a μ

namespace ProbAutomaton

/-- N(A) preserves roles and initial states and admits exactly the supported steps. -/
def ordinary (A : ProbAutomaton S Act) : Automaton S Act where
  role := A.role
  initial := A.initial
  step s a t := ∃ μ, A.transition s a μ ∧ t ∈ μ.support
  initialized := A.initialized
  step_labeled := fun ⟨_, h, _⟩ => A.labeled h
  input_enabled s a ha := by
    obtain ⟨μ, hμ⟩ := A.input_enabled s a ha
    obtain ⟨t, ht⟩ := μ.support_nonempty
    exact ⟨t, μ, hμ, ht⟩

/-- Replace each ordinary edge by a point mass at its destination. -/
noncomputable def pointMass (B : Automaton S Act) : ProbAutomaton S Act where
  role := B.role
  initial := B.initial
  transition s a μ := ∃ t, B.step s a t ∧ μ = PMF.pure t
  initialized := B.initialized
  labeled := fun ⟨_, h, _⟩ => B.step_labeled h
  input_enabled s a ha := by
    obtain ⟨t, ht⟩ := B.input_enabled s a ha
    exact ⟨PMF.pure t, t, ht, rfl⟩

@[simp] theorem pointMass_step (B : Automaton S Act) (s : S) (a : Act) (t : S) :
    (pointMass B).ordinary.step s a t ↔ B.step s a t := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, ht⟩
    exact (PMF.mem_support_pure_iff _ _ |>.mp ht) ▸ hu
  · intro ht
    exact ⟨_, ⟨t, ht, rfl⟩, (PMF.mem_support_pure_iff _ _).2 rfl⟩

/-- A finite observed history, extended on the right by a sampled event. -/
inductive History (S Act : Type) where
  | start (s : S)
  | snoc (past : History S Act) (action : Act) (state : S)

def History.last : History S Act → S
  | .start s | .snoc _ _ s => s

/-- The scheduler sees precisely the events strictly before the boundary.
Once a finite path ends, its history stays fixed. -/
def history (r : Path S Act) : Nat → History S Act
  | 0 => .start r.start
  | n + 1 => match r.events.get? n with
    | some (a, t) => .snoc (history r n) a t
    | none => history r n

theorem history_last (r : Path S Act) (n : Nat) : (history r n).last = r.stateAt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases he : r.events.get? n with
    | none => simpa only [history, Path.stateAt, he] using ih
    | some e => cases e; simp [history, Path.stateAt, he, History.last]

/-- A transition available at the history's actual endpoint. -/
structure Choice (A : ProbAutomaton S Act) (s : S) where
  action : Act
  law : PMF S
  allowed : A.transition s action law

/-- A pattern fixes an initial state and either stops or chooses an available
transition before the next outcome is sampled. Stopping is a scheduling choice.
Ordinary finite fairness separately tests for disabled tasks at that endpoint. -/
structure Scheduler (A : ProbAutomaton S Act) where
  start : S
  initial : A.initial start
  choose : (h : History S Act) → Option (Choice A h.last)

namespace Scheduler

variable {A : ProbAutomaton S Act}

/-- A stop has no event. A selected transition has its chosen label and one
of its supported poststates. -/
inductive Outcome {s : S} : Option (Choice A s) → Option (Act × S) → Prop where
  | stop : Outcome none none
  | sample (c : Choice A s) {t} (ht : t ∈ c.law.support) : Outcome (some c) (some (c.action, t))

theorem Outcome.step {s : S} {k : Option (Choice A s)} {a t} (h : Outcome k (some (a,t))) :
    A.ordinary.step s a t := by
  cases h with
  | sample c ht => exact ⟨c.law, c.allowed, ht⟩

/-- Match the same pattern at every boundary, including the terminal boundary. -/
structure Resolves (σ : Scheduler A) (r : Path S Act) : Prop where
  start_eq : r.start = σ.start
  stage : ∀ n, Outcome (σ.choose (history r n)) (r.events.get? n)

theorem Resolves.isExecution {σ : Scheduler A} {r : Path S Act} (hr : σ.Resolves r) :
    r.IsExecution A.ordinary := by
  refine ⟨hr.start_eq ▸ σ.initial, ?_⟩
  intro n a t he
  have stage := hr.stage n
  rw [he] at stage
  rw [← history_last]
  exact stage.step

/-- Forgetting the sampled states of a finite resolution leaves an initialized
ordinary execution whose endpoint is the state after its last real event. -/
theorem Resolves.finiteExecution {σ : Scheduler A} {r : Path S Act} (hr : σ.Resolves r)
    {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    InitialExecution A.ordinary r.start (xs.map Prod.fst) (r.stateAt xs.length) :=
  ⟨hr.isExecution.1, Path.toExecution hr.isExecution.2 finite⟩

/-- Every pattern has a resolution. Choose a support witness at each selected
transition and retain the same history on stopping. -/
theorem exists_resolution (σ : Scheduler A) : ∃ r, σ.Resolves r := by
  let event (h : History S Act) := (σ.choose h).map fun c =>
    (c.action, c.law.support_nonempty.choose)
  let advance (h : History S Act) := match event h with
    | none => h
    | some (a,t) => h.snoc a t
  let past : Nat → History S Act := Nat.rec (.start σ.start) (fun _ => advance)
  have frozen {i j : Nat} (hi : event (past i) = none) (le : i ≤ j) : past j = past i := by
    induction le with
    | refl => rfl
    | @step m _ ih =>
      change advance (past m) = past i
      rw [ih]
      simp only [advance, hi]
  let r : Path S Act := ⟨σ.start, ⟨fun i => event (past i), by
    intro i j lt hj
    cases hi : event (past i) with
    | some _ => rfl
    | none => simp [frozen hi lt.le, hi] at hj⟩⟩
  have histories (n : Nat) : history r n = past n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (match event (past n) with
        | some (a,t) => (history r n).snoc a t
        | none => history r n) = advance (past n)
      rw [ih]
      cases he : event (past n) <;> simp [advance, he]
  refine ⟨r, rfl, fun n => ?_⟩
  rw [histories]
  change Outcome (σ.choose (past n)) (event (past n))
  unfold event
  cases σ.choose (past n) with
  | none => exact .stop
  | some c => exact .sample c c.law.support_nonempty.choose_spec

/-- Every supported resolution of this one pattern must satisfy task fairness. -/
def Fair (σ : Scheduler A) (P : TaskPartition A.ordinary) : Prop :=
  ∀ r, σ.Resolves r → r.Fair P

theorem fair_iff (σ : Scheduler A) (P : TaskPartition A.ordinary) :
    σ.Fair P ↔ ∀ r, σ.Resolves r → r.IsFairExecution P :=
  ⟨fun fair r hr => ⟨hr.isExecution, fair r hr⟩, fun fair r hr => (fair r hr).2⟩

end Scheduler
end ProbAutomaton
end DistributedAlgorithms.IOA

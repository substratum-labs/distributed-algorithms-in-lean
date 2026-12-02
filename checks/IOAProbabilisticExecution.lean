import DistributedAlgorithms.IOA.ProbabilisticExecution
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open DistributedAlgorithms.IOA DistributedAlgorithms.IOA.ProbAutomaton

namespace IOAProbabilisticExecutionChecks

inductive Label where
  | toss | tick
  deriving DecidableEq

/-- Both Boolean outcomes have mass 1/2. -/
noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 1 / 2) (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)

example (b : Bool) : coin b = 1 / 2 := rfl

theorem coin_support (b : Bool) : b ∈ coin.support := by
  change (1 / 2 : ENNReal) ≠ 0
  simp

inductive Transition : Bool → Label → PMF Bool → Prop where
  | toss : Transition false .toss coin
  | tick (s : Bool) : Transition s .tick (PMF.pure s)

def machine : ProbAutomaton Bool Label where
  role | .toss => .output | .tick => .input
  initial s := s = false
  transition := Transition
  initialized := ⟨false, rfl⟩
  labeled := by rintro _ _ _ h; cases h <;> decide
  input_enabled := by
    intro s a ha
    cases a with
    | toss => contradiction
    | tick => exact ⟨_, .tick s⟩

/-- The deterministic input has exactly one ordinary successor. -/
theorem tick_step (s t : Bool) : machine.ordinary.step s .tick t ↔ t = s := by
  constructor
  · rintro ⟨μ, h, ht⟩
    cases h
    exact (PMF.mem_support_pure_iff _ _).1 ht
  · intro he
    subst t
    exact ⟨_, .tick s, (PMF.mem_support_pure_iff _ _).2 rfl⟩

example (t : Bool) : machine.ordinary.step false .toss t :=
  ⟨coin, .toss, coin_support t⟩

def tasks : TaskPartition machine.ordinary where
  Task := Unit
  member _ a := a = .toss
  nonempty _ := ⟨.toss, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, ordinary, machine]
  disjoint := by intros; rfl

theorem toss_enabled (s : Bool) : tasks.Enabled () s ↔ s = false := by
  constructor
  · rintro ⟨_, _, rfl, _, h, _⟩
    cases h
    rfl
  · rintro rfl
    exact ⟨.toss, true, rfl, coin, .toss, coin_support true⟩

/-- At the empty history toss. After a false sample the same state now
gets a tick. A true sample ends the run. -/
noncomputable def policy : Scheduler machine where
  start := false
  initial := rfl
  choose
    | .start false => some ⟨.toss, coin, .toss⟩
    | .snoc _ _ false => some ⟨.tick, PMF.pure false, .tick false⟩
    | .start true | .snoc _ _ true => none

/-- The empty prefix already starts legally, but the policy selected a toss. -/
example : ¬ policy.Resolves (Path.ofList false []) := by
  intro hr
  nomatch hr.stage 0

def heads := Path.ofList false [(Label.toss, true)]

def tailsEvent : Nat → Label × Bool
  | 0 => (.toss, false)
  | _ + 1 => (.tick, false)

def tails : Path Bool Label := ⟨false, Word.ofStream tailsEvent⟩

theorem heads_resolves : policy.Resolves heads := by
  have settled (n : Nat) : history heads (n+1) = .snoc (.start false) .toss true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : heads.events.get? (n+1) = none := by simp [heads, Path.ofList, Word.ofList]
      simpa only [history, he] using ih
  refine ⟨rfl, ?_⟩
  intro n
  cases n with
  | zero => exact .sample _ (coin_support true)
  | succ n =>
    rw [settled]
    have he : heads.events.get? (n+1) = none := by simp [heads, Path.ofList, Word.ofList]
    rw [he]
    exact .stop

theorem tails_resolves : policy.Resolves tails := by
  refine ⟨rfl, ?_⟩
  intro n
  cases n with
  | zero => exact .sample _ (coin_support false)
  | succ n =>
    cases n with
    | zero => exact .sample _ ((PMF.mem_support_pure_iff _ _).2 rfl)
    | succ n => exact .sample _ ((PMF.mem_support_pure_iff _ _).2 rfl)

theorem heads_endpoint : InitialExecution machine.ordinary false [.toss] true :=
  heads_resolves.finiteExecution (xs := [(.toss,true)]) rfl

theorem heads_fair : heads.IsFairExecution tasks := by
  refine ⟨heads_resolves.isExecution, (heads.fair_iff_of_finite tasks (xs := [(.toss,true)]) rfl).2 ?_⟩
  rintro ⟨⟩
  exact fun h => Bool.noConfusion ((toss_enabled _).1 h : true = false)

theorem tails_unfair : ¬ tails.Fair tasks := by
  intro fair
  rcases (tails.fair_iff_of_infinite tasks (v := tailsEvent) rfl).1 fair () with occurs | disabled
  · obtain ⟨m, hm, member⟩ := occurs 1
    cases m with
    | zero => omega
    | succ m => exact Label.noConfusion (member : Label.tick = .toss)
  · obtain ⟨m, _, off⟩ := disabled 0
    apply off
    apply (toss_enabled _).2
    cases m with
    | zero => rfl
    | succ m => cases m <;> rfl

/-- The fair sample and the counterexample both resolve the very same policy. -/
theorem one_fair_sample :
    (policy.Resolves heads ∧ heads.IsFairExecution tasks) ∧
    (policy.Resolves tails ∧ tails.IsExecution machine.ordinary ∧ ¬ tails.Fair tasks) ∧
    ¬ policy.Fair tasks :=
  ⟨⟨heads_resolves, heads_fair⟩, ⟨tails_resolves, tails_resolves.isExecution, tails_unfair⟩,
    fun fair => tails_unfair (fair tails tails_resolves)⟩

#print axioms coin_support
#print axioms tick_step
#print axioms toss_enabled
#print axioms heads_resolves
#print axioms tails_resolves
#print axioms heads_endpoint
#print axioms heads_fair
#print axioms tails_unfair
#print axioms one_fair_sample
#print axioms pointMass_step
#print axioms Scheduler.Resolves.isExecution
#print axioms Scheduler.Resolves.finiteExecution
#print axioms Scheduler.exists_resolution
#print axioms Scheduler.fair_iff

end IOAProbabilisticExecutionChecks

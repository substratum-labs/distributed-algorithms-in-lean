import DistributedAlgorithms.IOA.GeneralTimed
import DistributedAlgorithms.IOA.MMTRace

/-! Inductive timed invariants for general timed automata and MMT automata,
following Lynch, *Distributed Algorithms*, §23.3. -/

namespace DistributedAlgorithms.IOA.GeneralTimed

/-- An inductive timed invariant certificate for a general timed automaton:
preserved by initial states, discrete transitions, and positive-duration delays. -/
structure InductiveInvariant {State Action : Type}
    (A : Automaton State Action) (Inv : State → Prop) : Prop where
  initial : ∀ {s : State}, A.initial s → Inv s
  discrete : ∀ {s : State} {a : Action} {t : State}, Inv s → A.discrete s a t → Inv t
  delay : ∀ {s : State} {d : Real} {t : State}, Inv s → 0 < d → A.delay s d t → Inv t

/-- Preservation across a single discrete or delay step. -/
theorem InductiveInvariant.step {State Action : Type}
    {A : Automaton State Action} {Inv : State → Prop}
    (hinv : InductiveInvariant A Inv)
    {s t : State} {event : Event Action}
    (hs : Inv s) (hstep : Step A s event t) : Inv t := by
  cases event with
  | act a =>
    exact hinv.discrete hs hstep
  | wait d =>
    have hdelay : A.delay s d t := hstep
    exact hinv.delay hs (A.delay_pos hdelay) hdelay

/-- Preservation along any finite execution starting from a state satisfying `Inv`. -/
theorem InductiveInvariant.execution {State Action : Type}
    {A : Automaton State Action} {Inv : State → Prop}
    (hinv : InductiveInvariant A Inv)
    {s t : State} {events : List (Event Action)}
    (hs : Inv s) (hexec : Execution A s events t) : Inv t := by
  revert hs
  induction hexec with
  | nil _ =>
    intro hs
    exact hs
  | cons hstep _ ih =>
    intro hs
    exact ih (hinv.step hs hstep)

/-- Preservation at the ending state of any finite run from an initial state. -/
theorem InductiveInvariant.finiteRun {State Action : Type}
    {A : Automaton State Action} {Inv : State → Prop}
    (hinv : InductiveInvariant A Inv)
    {s t : State} {events : List (Event Action)}
    (hrun : FiniteRun A s events t) : Inv t :=
  hinv.execution (hinv.initial hrun.1) hrun.2

/-- Preservation at every index of an infinite run (including admissible runs). -/
theorem InductiveInvariant.infiniteRun {State Action : Type}
    {A : Automaton State Action} {Inv : State → Prop}
    (hinv : InductiveInvariant A Inv)
    (r : InfiniteRun A) (k : Nat) : Inv (r.state k) := by
  induction k with
  | zero => exact hinv.initial r.initial
  | succ k ih => exact hinv.step ih (r.step k)

end DistributedAlgorithms.IOA.GeneralTimed

namespace DistributedAlgorithms.IOA.MMT

/-- An inductive timed invariant certificate for configurations of an MMT automaton. -/
structure InductiveInvariant {State Action : Type} {n : Nat}
    (M : Automaton State Action n) (Inv : Config State n → Prop) : Prop where
  initial : ∀ {cfg : Config State n}, Initial M cfg → Inv cfg
  step : ∀ {cfg cfg' : Config State n} {e : TimedAction Action},
    Inv cfg → Step M cfg e cfg' → Inv cfg'

/-- Preservation along any finite timed execution starting from a configuration satisfying `Inv`. -/
theorem InductiveInvariant.execution {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {Inv : Config State n → Prop}
    (hinv : InductiveInvariant M Inv)
    {cfg cfg' : Config State n} {es : List (TimedAction Action)}
    (hcfg : Inv cfg) (hexec : TimedExecution M cfg es cfg') : Inv cfg' := by
  revert hcfg
  induction hexec with
  | nil _ =>
    intro hcfg
    exact hcfg
  | cons hstep _ ih =>
    intro hcfg
    exact ih (hinv.step hcfg hstep)

/-- Preservation at the ending configuration of any finite MMT run. -/
theorem InductiveInvariant.finiteRun {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {Inv : Config State n → Prop}
    (hinv : InductiveInvariant M Inv)
    {cfg cfg' : Config State n} {es : List (TimedAction Action)}
    (hrun : FiniteRun M cfg es cfg') : Inv cfg' :=
  hinv.execution (hinv.initial hrun.1) hrun.2

/-- Preservation at every index of an infinite MMT run (including admissible runs),
via its finite prefix run. -/
theorem InductiveInvariant.infiniteRun {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {Inv : Config State n → Prop}
    (hinv : InductiveInvariant M Inv)
    (r : InfiniteRun M) (k : Nat) : Inv (r.cfg k) :=
  hinv.finiteRun (r.prefix_finiteRun k)

end DistributedAlgorithms.IOA.MMT

namespace DistributedAlgorithms.IOA.MMTRace

open DistributedAlgorithms.IOA.MMT

/-- Inductive invariant certificate for the Race prefix invariant. -/
theorem prefixInductiveInvariant (p : Params) :
    InductiveInvariant (raceAutomaton p) (PrefixInv p) where
  initial := initial_prefixInv p
  step := step_prefixInv p

/-- Any `report` step from the ending configuration of a finite Race run occurs by
`reportDeadline p`, proved via generic MMT finite-run induction. -/
theorem inductiveRaceReportBound (p : Params)
    {cfg₀ cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    {e : TimedAction Action}
    (hrun : FiniteRun (raceAutomaton p) cfg₀ es cfg)
    (hstep : Step (raceAutomaton p) cfg e cfg')
    (hact : e.action = .report) :
    e.time ≤ reportDeadline p :=
  step_report_time_le_deadline p
    ((prefixInductiveInvariant p).finiteRun hrun)
    hstep hact

end DistributedAlgorithms.IOA.MMTRace

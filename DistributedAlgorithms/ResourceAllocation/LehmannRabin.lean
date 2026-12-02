import DistributedAlgorithms.ResourceAllocation.RightLeftDP
import DistributedAlgorithms.IOA.ProbabilisticExecution
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Lynch, *Distributed Algorithms*, §11.4, pp. 354–358.
The Lehmann–Rabin machine uses one Boolean cell per fork and symmetric local
rules. Logical ownership is recovered from local phases and fork choices.
The closed probabilistic automaton separates the scheduler's choice of step
from the fair binary draw and recovers exactly the ordinary supported steps. -/

namespace DistributedAlgorithms.ResourceAllocation.LehmannRabin

open IOA
open SharedMemory.LocalReplay hiding closed
open MutualExclusion (Region Request Reply ports Label Machine Collection Config
  regionAt interaction closed processOp Owned Active Enabled locallyReady
  enabled_iff_local Reachable At Emits ProcessTasks)
open RightLeftDP (closed_initial_iff closed_step_port_input_iff closed_step_port_output_iff
  closed_step_internal_iff closed_step_access_iff closed_step_user_iff
  closed_step_proc_ne closed_step_user_ne closed_step_region_ne
  invariant_of_reachable_generic ringPred ringSucc_ringPred ringPred_ringSucc
  ringPred_ne_self mem_dpNeeds_users_iff incident_user_eq_or)

set_option allowUnsafeReducibility true in
attribute [local reducible] MutualExclusion.ports RestrictedSignature.toSignature

/-! ### 1. Fork Orientation and Ring Geometry (`n ≥ 3`) -/

/-- Opposite relative fork direction (`right ↔ left`). -/
def oppSide : ForkSide → ForkSide
  | .right => .left
  | .left => .right

@[simp] theorem oppSide_oppSide (s : ForkSide) : oppSide (oppSide s) = s := by
  cases s <;> rfl

theorem oppSide_ne_self (s : ForkSide) : oppSide s ≠ s := by
  cases s <;> decide

theorem oppSide_eq_iff {s₁ s₂ : ForkSide} : oppSide s₁ = s₂ ↔ s₁ = oppSide s₂ := by
  cases s₁ <;> cases s₂ <;> simp [oppSide]

/-- Philosopher `i`'s fork on side `s`: `rightFork i = i`, `leftFork i = ringSucc i`. -/
@[reducible] def sideFork {n : Nat} (i : Fin n) : ForkSide → Fin n
  | .right => rightFork i
  | .left => leftFork i

/-- Cyclic neighbor of philosopher `i` sharing `sideFork i s`:
the right neighbor (`ringPred i`) shares `rightFork i`, and the left neighbor
(`ringSucc i`) shares `leftFork i`. -/
def sideNeighbor {n : Nat} (i : Fin n) : ForkSide → Fin n
  | .right => ringPred i
  | .left => ringSucc i

theorem sideFork_neighbor {n : Nat} (i : Fin n) (s : ForkSide) :
    sideFork (sideNeighbor i s) (oppSide s) = sideFork i s := by
  cases s with
  | right => exact ringSucc_ringPred i
  | left => rfl

theorem sideNeighbor_oppSide {n : Nat} (i : Fin n) (s : ForkSide) :
    sideNeighbor (sideNeighbor i s) (oppSide s) = i := by
  cases s with
  | right => exact ringSucc_ringPred i
  | left => exact ringPred_ringSucc i

theorem sideFork_mem_dpNeeds {n : Nat} (i : Fin n) (s : ForkSide) :
    sideFork i s ∈ dpNeeds n i := by
  cases s <;> simp [sideFork, dpNeeds]

theorem mem_dpNeeds_iff_side {n : Nat} (i f : Fin n) :
    f ∈ dpNeeds n i ↔ f = rightFork i ∨ f = leftFork i := by
  simp [dpNeeds]

theorem sideFork_ne_oppSide {n : Nat} (hn : 2 ≤ n) (i : Fin n) (s : ForkSide) :
    sideFork i s ≠ sideFork i (oppSide s) := by
  cases s with
  | right => exact (ringSucc_ne_self hn i).symm
  | left => exact ringSucc_ne_self hn i

theorem sideFork_inj {n : Nat} (hn : 2 ≤ n) (i : Fin n) {s₁ s₂ : ForkSide}
    (h : sideFork i s₁ = sideFork i s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂
  · rfl
  · exact ((ringSucc_ne_self hn i).symm h).elim
  · exact (ringSucc_ne_self hn i h).elim
  · rfl

theorem sideNeighbor_ne_self {n : Nat} (hn : 2 ≤ n) (i : Fin n) (s : ForkSide) :
    sideNeighbor i s ≠ i := by
  cases s with
  | right => exact ringPred_ne_self hn i
  | left => exact ringSucc_ne_self hn i

theorem sideNeighbor_overlap {n : Nat} (hn : 2 ≤ n) (i : Fin n) (s : ForkSide) :
    Overlap (dpNeeds n) i (sideNeighbor i s) := by
  refine ⟨(sideNeighbor_ne_self hn i s).symm, sideFork i s, sideFork_mem_dpNeeds i s, ?_⟩
  rw [← sideFork_neighbor i s]
  exact sideFork_mem_dpNeeds (sideNeighbor i s) (oppSide s)

theorem other_incident_eq_sideNeighbor {n : Nat} {i j : Fin n} {s : ForkSide}
    (hj : sideFork i s ∈ dpNeeds n j) (hne : j ≠ i) :
    j = sideNeighbor i s := by
  rw [mem_dpNeeds_users_iff] at hj
  cases s with
  | right =>
    rcases hj with h | h
    · exact (hne h).elim
    · exact h
  | left =>
    rcases hj with h | h
    · exact h
    · change j = ringPred (ringSucc i) at h
      rw [ringPred_ringSucc] at h
      exact (hne h).elim

/-- On a ring of size `n ≥ 3`, every philosopher has two distinct cyclic neighbors. -/
theorem ringSucc_ne_ringPred {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    ringSucc i ≠ ringPred i := by
  intro h
  have h2 : ringSucc (ringSucc i) = i := by
    rw [h, ringSucc_ringPred]
  have hval : (((i.val + 1) % n) + 1) % n = i.val := congrArg Fin.val h2
  have hi : i.val < n := i.isLt
  by_cases hlt2 : i.val + 2 < n
  · have hlt1 : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < n)] at hval
    omega
  · by_cases hlt1 : i.val + 1 < n
    · have heq2 : i.val + 1 + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hlt1, heq2, Nat.mod_self] at hval
      omega
    · have heq1 : i.val + 1 = n := by omega
      rw [heq1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
      omega

theorem sideNeighbor_ne_oppSide {n : Nat} (hn : 3 ≤ n) (i : Fin n) (s : ForkSide) :
    sideNeighbor i s ≠ sideNeighbor i (oppSide s) := by
  cases s with
  | right => exact (ringSucc_ne_ringPred hn i).symm
  | left => exact ringSucc_ne_ringPred hn i

/-- On a ring of size `n ≥ 3`, philosopher `i` and its `s`-neighbor share
uniquely `sideFork i s`. -/
theorem shared_fork_unique_of_three {n : Nat} (hn : 3 ≤ n) {i : Fin n} {s : ForkSide}
    {f : Fin n} (hfi : f ∈ dpNeeds n i) (hfj : f ∈ dpNeeds n (sideNeighbor i s)) :
    f = sideFork i s := by
  have h2 : 2 ≤ n := by omega
  have hcases : f = sideFork i s ∨ f = sideFork i (oppSide s) := by
    cases s <;> simpa [sideFork, oppSide, dpNeeds, or_comm] using hfi
  rcases hcases with rfl | rfl
  · rfl
  · have heq := other_incident_eq_sideNeighbor hfj (sideNeighbor_ne_self h2 i s)
    exact (sideNeighbor_ne_oppSide hn i s heq).elim

/-! ### 2. States, Logical Ownership API, Transitions, and Machine -/

/-- Local program counter of each philosopher in `LehmannRabin` (Lynch §11.4, pp. 354–358). -/
inductive PC where
  | rem
  | flip
  | wait
  | second
  | drop
  | leaveTry
  | crit
  | resetRight
  | resetLeft
  | leaveExit
  deriving DecidableEq

/-- Full local state of a philosopher: program counter and selected `first` direction. -/
structure ProcState where
  pc : PC
  first : ForkSide

/-- Internal local action: fresh fair binary coin draw choosing `first`. -/
inductive LocalOp where
  | flip
  deriving DecidableEq

/-- Atomic read-modify-write operations on an incident Boolean fork. -/
inductive ForkOp where
  | pollFirst
  | checkSecond
  | dropFirst
  | reset
  deriving DecidableEq

/-- Typed access witness tying a fork operation to relative side `side` and
shared variable `x = sideFork i side`. -/
structure ForkAccess (n : Nat) (i x : Fin n) where
  side : ForkSide
  atSide : x = sideFork i side
  op : ForkOp

/-! #### Expected User Region and Logical Ownership Predicates -/

/-- Expected Chapter 10/11 user region corresponding to a program counter. -/
def expectedRegion : PC → Region
  | .rem => .remainder
  | .flip | .wait | .second | .drop | .leaveTry => .trying
  | .crit => .critical
  | .resetRight | .resetLeft | .leaveExit => .exit

/-- Active program counters (those belonging to `trying` or `exit`). -/
def activePC (pc : PC) : Prop :=
  pc ≠ .rem ∧ pc ≠ .crit

/-- Whether a local state is in the trying region. -/
def isTrying (p : ProcState) : Prop :=
  p.pc = .flip ∨ p.pc = .wait ∨ p.pc = .second ∨ p.pc = .drop ∨ p.pc = .leaveTry

/-- Whether a local state is in the exit region. -/
def isExiting (p : ProcState) : Prop :=
  p.pc = .resetRight ∨ p.pc = .resetLeft ∨ p.pc = .leaveExit

theorem active_iff_trying_or_exit (r : Region) :
    Active r ↔ r = .trying ∨ r = .exit := by
  cases r <;> simp [Active]

theorem active_expectedRegion_iff (pc : PC) :
    Active (expectedRegion pc) ↔ activePC pc := by
  cases pc <;> simp [expectedRegion, activePC, active_iff_trying_or_exit]

theorem expectedRegion_eq_remainder_iff (pc : PC) :
    expectedRegion pc = .remainder ↔ pc = .rem := by
  cases pc <;> simp [expectedRegion]

theorem expectedRegion_eq_critical_iff (pc : PC) :
    expectedRegion pc = .critical ↔ pc = .crit := by
  cases pc <;> simp [expectedRegion]

theorem expectedRegion_eq_trying_iff (p : ProcState) :
    expectedRegion p.pc = .trying ↔ isTrying p := by
  cases h : p.pc <;> simp [expectedRegion, isTrying, h]

theorem expectedRegion_eq_exit_iff (p : ProcState) :
    expectedRegion p.pc = .exit ↔ isExiting p := by
  cases h : p.pc <;> simp [expectedRegion, isExiting, h]

theorem activePC_of_isTrying {p : ProcState} (h : isTrying p) : activePC p.pc := by
  rcases h with h | h | h | h | h <;> rw [h] <;> simp [activePC]

theorem activePC_of_isExiting {p : ProcState} (h : isExiting p) : activePC p.pc := by
  rcases h with h | h | h <;> rw [h] <;> simp [activePC]

/-- Logical ownership of relative fork `s`, derived purely from `(pc, first)`. -/
def holdsSide (p : ProcState) (s : ForkSide) : Prop :=
  match p.pc with
  | .rem | .flip | .wait | .leaveExit => False
  | .second | .drop => p.first = s
  | .leaveTry | .crit | .resetRight => True
  | .resetLeft => s = .left

/-- Logical ownership of physical fork `f` by philosopher `i` in state `p`. -/
def holdsFork {n : Nat} (i : Fin n) (p : ProcState) (f : Fin n) : Prop :=
  (holdsSide p .right ∧ f = rightFork i) ∨ (holdsSide p .left ∧ f = leftFork i)

/-- Attempted first fork side of a local state. -/
def firstSide (p : ProcState) : ForkSide := p.first

/-- Opposite (second) fork side of a local state. -/
def secondSide (p : ProcState) : ForkSide := oppSide p.first

/-- Physical fork targeted in `wait` / `drop`. -/
def attemptedFirstFork {n : Nat} (i : Fin n) (p : ProcState) : Fin n :=
  sideFork i p.first

/-- Physical fork targeted in `second`. -/
def attemptedSecondFork {n : Nat} (i : Fin n) (p : ProcState) : Fin n :=
  sideFork i (oppSide p.first)

/-- Whether a philosopher is currently polling its selected `first` fork. -/
def isWaiting (p : ProcState) : Prop := p.pc = .wait

/-- Whether a philosopher is polling its `s`-side fork. -/
def isWaitingOn (p : ProcState) (s : ForkSide) : Prop :=
  p.pc = .wait ∧ p.first = s

/-- Philosopher logically holds neither incident fork. -/
def holdsNone (p : ProcState) : Prop :=
  ¬ holdsSide p .right ∧ ¬ holdsSide p .left

/-- Philosopher logically holds `s` and not `oppSide s`. -/
def holdsOnlySide (p : ProcState) (s : ForkSide) : Prop :=
  holdsSide p s ∧ ¬ holdsSide p (oppSide s)

/-- Philosopher logically holds exactly one incident fork. -/
def holdsOne (p : ProcState) : Prop :=
  holdsOnlySide p .right ∨ holdsOnlySide p .left

/-- Philosopher logically holds both incident forks. -/
def holdsBoth (p : ProcState) : Prop :=
  holdsSide p .right ∧ holdsSide p .left

theorem holdsFork_mem_dpNeeds {n : Nat} {i f : Fin n} {p : ProcState}
    (h : holdsFork i p f) : f ∈ dpNeeds n i := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [dpNeeds, rightFork]

theorem holdsFork_sideFork {n : Nat} (hn : 2 ≤ n) (i : Fin n) (p : ProcState) (s : ForkSide) :
    holdsFork i p (sideFork i s) ↔ holdsSide p s := by
  cases s with
  | right =>
    simp only [holdsFork, sideFork]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, hne⟩)
      · exact h
      · exact (ringSucc_ne_self hn i hne.symm).elim
    · intro h; exact .inl ⟨h, trivial⟩
  | left =>
    simp only [holdsFork, sideFork]
    constructor
    · rintro (⟨_, hne⟩ | ⟨h, _⟩)
      · exact (ringSucc_ne_self hn i hne).elim
      · exact h
    · intro h; exact .inr ⟨h, trivial⟩

theorem holdsFork_of_ne_sideFork {n : Nat} {i f : Fin n} {p : ProcState} {s : ForkSide}
    (hne : f ≠ sideFork i s) :
    holdsFork i p f ↔ holdsSide p (oppSide s) ∧ f = sideFork i (oppSide s) := by
  cases s with
  | right =>
    simp only [holdsFork, sideFork, oppSide] at hne ⊢
    constructor
    · rintro (⟨_, h⟩ | h)
      · exact (hne h).elim
      · exact h
    · intro h; exact .inr h
  | left =>
    simp only [holdsFork, sideFork, oppSide] at hne ⊢
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact (hne h).elim
    · intro h; exact .inl h

theorem holdsNone_iff (p : ProcState) :
    holdsNone p ↔ p.pc = .rem ∨ p.pc = .flip ∨ p.pc = .wait ∨ p.pc = .leaveExit := by
  rcases p with ⟨pc, dir⟩
  cases pc <;> cases dir <;> simp [holdsNone, holdsSide]

theorem holdsOne_iff (p : ProcState) :
    holdsOne p ↔ p.pc = .second ∨ p.pc = .drop ∨ p.pc = .resetLeft := by
  rcases p with ⟨pc, dir⟩
  cases pc <;> cases dir <;> simp [holdsOne, holdsOnlySide, holdsSide, oppSide]

theorem holdsBoth_iff (p : ProcState) :
    holdsBoth p ↔ p.pc = .leaveTry ∨ p.pc = .crit ∨ p.pc = .resetRight := by
  rcases p with ⟨pc, dir⟩
  cases pc <;> cases dir <;> simp [holdsBoth, holdsSide]

theorem holds_trichotomy (p : ProcState) :
    holdsNone p ∨ holdsOne p ∨ holdsBoth p := by
  rcases p with ⟨pc, dir⟩
  cases pc <;> cases dir <;> simp [holdsNone, holdsOne, holdsOnlySide, holdsBoth, holdsSide, oppSide]

theorem holdsOnlySide_of_second_or_drop {p : ProcState}
    (h : p.pc = .second ∨ p.pc = .drop) : holdsOnlySide p p.first := by
  rcases p with ⟨pc, dir⟩
  rcases h with rfl | rfl <;> cases dir <;> simp [holdsOnlySide, holdsSide, oppSide]

theorem holdsOnlySide_of_resetLeft {p : ProcState}
    (h : p.pc = .resetLeft) : holdsOnlySide p .left := by
  rcases p with ⟨pc, dir⟩
  cases h
  simp [holdsOnlySide, holdsSide, oppSide]

theorem holdsBoth_iff_all_dpNeeds {n : Nat} (hn : 2 ≤ n) (i : Fin n) (p : ProcState) :
    holdsBoth p ↔ ∀ f ∈ dpNeeds n i, holdsFork i p f := by
  constructor
  · rintro ⟨hr, hl⟩ f hf
    rcases (mem_dpNeeds_iff_side i f).mp hf with rfl | rfl
    · exact .inl ⟨hr, rfl⟩
    · exact .inr ⟨hl, rfl⟩
  · intro hall
    exact ⟨(holdsFork_sideFork hn i p .right).mp (hall _ (sideFork_mem_dpNeeds i .right)),
      (holdsFork_sideFork hn i p .left).mp (hall _ (sideFork_mem_dpNeeds i .left))⟩

/-! #### Open Transition Relations and Restricted Shared-Memory Machine -/

/-- Input/output port transitions of `LehmannRabin`.
Open inputs are input-enabled and update only `pc` when in the matching region
(`rem → flip` on `tryEntry`, `crit → resetRight` on `release`), stuttering otherwise. -/
def portStep : {d : Direction} →
    (match d with | .input => Request | .output => Reply) →
    ProcState → ProcState → Prop
  | .input, .tryEntry, p, q =>
    if p.pc = .rem then q = { p with pc := .flip } else q = p
  | .input, .release, p, q =>
    if p.pc = .crit then q = { p with pc := .resetRight } else q = p
  | .output, .grant, p, q =>
    p.pc = .leaveTry ∧ q = { p with pc := .crit }
  | .output, .done, p, q =>
    p.pc = .leaveExit ∧ q = { p with pc := .rem }

/-- Supported internal `flip` step: chooses either `right` or `left` and enters `wait`. -/
def flipStep : LocalOp → ProcState → ProcState → Prop
  | .flip, p, q => p.pc = .flip ∧ (q = ⟨.wait, .right⟩ ∨ q = ⟨.wait, .left⟩)

/-- Readiness predicate for atomic Boolean fork operations. -/
def readyOp (s : ForkSide) (op : ForkOp) (p : ProcState) : Prop :=
  match op with
  | .pollFirst => p.pc = .wait ∧ p.first = s
  | .checkSecond => p.pc = .second ∧ oppSide p.first = s
  | .dropFirst => p.pc = .drop ∧ p.first = s
  | .reset => match s with
    | .right => p.pc = .resetRight
    | .left => p.pc = .resetLeft

/-- Atomic read-modify-write outcomes for Boolean fork operations. -/
def outcomeOp (s : ForkSide) (op : ForkOp) (p : ProcState) (v : Bool)
    (q : ProcState) (w : Bool) : Prop :=
  match op with
  | .pollFirst =>
    p.pc = .wait ∧ p.first = s ∧
      (if v = false then q = { p with pc := .second } ∧ w = true
       else q = p ∧ w = true)
  | .checkSecond =>
    p.pc = .second ∧ oppSide p.first = s ∧
      (if v = false then q = { p with pc := .leaveTry } ∧ w = true
       else q = { p with pc := .drop } ∧ w = true)
  | .dropFirst =>
    p.pc = .drop ∧ p.first = s ∧ q = { p with pc := .flip } ∧ w = false
  | .reset =>
    match s with
    | .right => p.pc = .resetRight ∧ q = { p with pc := .resetLeft } ∧ w = false
    | .left => p.pc = .resetLeft ∧ q = { p with pc := .leaveExit } ∧ w = false

theorem portStep_tryEntry_iff (p q : ProcState) :
    portStep (d := .input) .tryEntry p q ↔
      (if p.pc = .rem then q = { p with pc := .flip } else q = p) :=
  Iff.rfl

theorem portStep_release_iff (p q : ProcState) :
    portStep (d := .input) .release p q ↔
      (if p.pc = .crit then q = { p with pc := .resetRight } else q = p) :=
  Iff.rfl

theorem portStep_grant_iff (p q : ProcState) :
    portStep (d := .output) .grant p q ↔
      p.pc = .leaveTry ∧ q = { p with pc := .crit } :=
  Iff.rfl

theorem portStep_done_iff (p q : ProcState) :
    portStep (d := .output) .done p q ↔
      p.pc = .leaveExit ∧ q = { p with pc := .rem } :=
  Iff.rfl

theorem portStep_input_total (b : Request) (p : ProcState) :
    ∃ q, portStep (d := .input) b p q := by
  cases b with
  | tryEntry =>
    by_cases h : p.pc = .rem
    · exact ⟨{ p with pc := .flip }, by simp [portStep, h]⟩
    · exact ⟨p, by simp [portStep, h]⟩
  | release =>
    by_cases h : p.pc = .crit
    · exact ⟨{ p with pc := .resetRight }, by simp [portStep, h]⟩
    · exact ⟨p, by simp [portStep, h]⟩

theorem flipStep_iff_pc (p q : ProcState) :
    flipStep .flip p q ↔ p.pc = .flip ∧ q.pc = .wait := by
  rcases q with ⟨qpc, qdir⟩
  cases qdir <;> simp [flipStep]

theorem outcomeOp_implies_ready {s : ForkSide} {op : ForkOp} {p : ProcState} {v : Bool}
    {q : ProcState} {w : Bool} (h : outcomeOp s op p v q w) :
    readyOp s op p := by
  cases op with
  | pollFirst => exact ⟨h.1, h.2.1⟩
  | checkSecond => exact ⟨h.1, h.2.1⟩
  | dropFirst => exact ⟨h.1, h.2.1⟩
  | reset =>
    cases s with
    | right => exact h.1
    | left => exact h.1

theorem outcomeOp_total (s : ForkSide) (op : ForkOp) (p : ProcState)
    (hready : readyOp s op p) (v : Bool) :
    ∃ q w, outcomeOp s op p v q w := by
  cases op with
  | pollFirst =>
    rcases hready with ⟨hpc, hfirst⟩
    cases v
    · exact ⟨{ p with pc := .second }, true, hpc, hfirst, rfl, rfl⟩
    · exact ⟨p, true, hpc, hfirst, rfl, rfl⟩
  | checkSecond =>
    rcases hready with ⟨hpc, hfirst⟩
    cases v
    · exact ⟨{ p with pc := .leaveTry }, true, hpc, hfirst, rfl, rfl⟩
    · exact ⟨{ p with pc := .drop }, true, hpc, hfirst, rfl, rfl⟩
  | dropFirst =>
    rcases hready with ⟨hpc, hfirst⟩
    exact ⟨{ p with pc := .flip }, false, hpc, hfirst, rfl, rfl⟩
  | reset =>
    cases s with
    | right => exact ⟨{ p with pc := .resetLeft }, false, hready, rfl, rfl⟩
    | left => exact ⟨{ p with pc := .leaveExit }, false, hready, rfl, rfl⟩

theorem outcomeOp_unique {s : ForkSide} {op : ForkOp} {p : ProcState} {v : Bool}
    {q₁ q₂ : ProcState} {w₁ w₂ : Bool}
    (h₁ : outcomeOp s op p v q₁ w₁) (h₂ : outcomeOp s op p v q₂ w₂) :
    q₁ = q₂ ∧ w₁ = w₂ := by
  cases op with
  | pollFirst =>
    cases v
    · exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
    · exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
  | checkSecond =>
    cases v
    · exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
    · exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
  | dropFirst =>
    exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
  | reset =>
    cases s with
    | right => exact ⟨h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
    | left => exact ⟨h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩

/-- Restricted §11.1.4 shared-memory signature for `LehmannRabin`: one Boolean
variable per fork in `Fin n`, with accesses statically restricted to `dpNeeds n`. -/
@[reducible] def restrictedSig (n : Nat) : RestrictedSignature (dpNeeds n) where
  finiteResources := inferInstance
  Value _ := Bool
  Proc _ := ProcState
  User _ := PUnit
  Local _ := LocalOp
  Access i x _ := ForkAccess n i x
  Private _ := PEmpty

/-- Chapter 9/10 signature of `LehmannRabin`. -/
abbrev sig (n : Nat) : Signature n :=
  (restrictedSig n).toSignature

/-- Construct an access operation for philosopher `i` on relative side `s`. -/
@[reducible] def mkAccess {n : Nat} (i : Fin n) (s : ForkSide) (op : ForkOp) :
    (sig n).Access i (sideFork i s) :=
  ⟨sideFork_mem_dpNeeds i s, ⟨s, rfl, op⟩⟩

/-- Supported-step Chapter 10 machine for `LehmannRabin`.
Each philosopher starts in `rem` with arbitrary `first` direction; all Boolean
forks start `false`. -/
@[reducible] def machine (n : Nat) : Machine (sig n) where
  procStart _ p := p.pc = .rem
  varStart _ v := v = false
  userStart _ _ := True
  userInit _ := ⟨PUnit.unit, trivial⟩
  userPort _ _ _ := True
  privateStep a := PEmpty.elim a
  userInput _ _ := ⟨PUnit.unit, trivial⟩
  procInit _ := ⟨⟨.rem, .right⟩, rfl⟩
  varInit _ := ⟨false, rfl⟩
  port := fun {_ d} b p q => portStep (d := d) b p q
  localStep := fun {_} a p q => flipStep a p q
  procInput := fun {_} b p => portStep_input_total b p
  ready := fun {_ _} a p => readyOp a.op.side a.op.op p
  outcome := fun {_ _} a p v q w => outcomeOp a.op.side a.op.op p v q w
  accessTotal := fun {_ _} a p hready v => outcomeOp_total a.op.side a.op.op p hready v

/-- Operational restricted-access certificate for `LehmannRabin`. -/
def restrictedAccess (n : Nat) : RestrictedAccess (dpNeeds n) (machine n) :=
  (restrictedSig n).restrictedAccess (machine n)

/-! #### Configuration Predicates -/

/-- Whether philosopher `i` logically holds physical fork `f` in configuration `s`. -/
def HoldsFork {n : Nat} {U : Collection (sig n)} (s : Config U) (i f : Fin n) : Prop :=
  holdsFork i (s.1.proc i) f

/-- Whether philosopher `i` logically holds relative side `side` in configuration `s`. -/
def HoldsSide {n : Nat} {U : Collection (sig n)} (s : Config U) (i : Fin n)
    (side : ForkSide) : Prop :=
  holdsSide (s.1.proc i) side

/-- Whether philosopher `i` holds neither fork in configuration `s`. -/
def HoldsNone {n : Nat} {U : Collection (sig n)} (s : Config U) (i : Fin n) : Prop :=
  holdsNone (s.1.proc i)

/-- Whether philosopher `i` holds exactly one fork in configuration `s`. -/
def HoldsOne {n : Nat} {U : Collection (sig n)} (s : Config U) (i : Fin n) : Prop :=
  holdsOne (s.1.proc i)

/-- Whether philosopher `i` holds both forks in configuration `s`. -/
def HoldsBoth {n : Nat} {U : Collection (sig n)} (s : Config U) (i : Fin n) : Prop :=
  holdsBoth (s.1.proc i)

/-- Whether philosopher `i` is polling relative side `side` in configuration `s`. -/
def WaitingOn {n : Nat} {U : Collection (sig n)} (s : Config U) (i : Fin n)
    (side : ForkSide) : Prop :=
  isWaitingOn (s.1.proc i) side

/-- Currently selected first direction of philosopher `i` in configuration `s`. -/
def AttemptedDir {n : Nat} {U : Collection (sig n)} (s : Config U) (i : Fin n) : ForkSide :=
  (s.1.proc i).first

/-- Whether `op` is controlled by process `i` (output, internal, or shared-memory access). -/
def IsControlledOp {n : Nat} {i : Fin n} : Op (ports (sig n)) i → Prop
  | .port .output _ => True
  | .internal _ => True
  | .access _ _ => True
  | .port .input _ => False
  | .user _ => False

/-! ### 3. Probabilistic Semantics for the Fresh Binary Draw -/

private theorem inv_two_add_inv_two_ennreal :
    (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ = 1 := by
  rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-! #### Constructive Closed `ProbAutomaton` Embedding -/

theorem config_ext {n : Nat} {U : Collection (sig n)} {s t : Config U}
    (hp : s.1.proc = t.1.proc) (hh : s.1.heap = t.1.heap) (hu : s.2 = t.2) :
    s = t := by
  obtain ⟨⟨sp, sh⟩, su⟩ := s
  obtain ⟨⟨tp, th⟩, tu⟩ := t
  simp only at hp hh hu
  subst hp hh hu
  rfl

/-- Update only process `i`'s local state in a closed configuration. -/
def updateProc {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) (q : ProcState) : Config U :=
  ({ s.1 with proc := fun j => if j = i then q else s.1.proc j }, s.2)

theorem updateProc_proc_self {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) (q : ProcState) :
    (updateProc s i q).1.proc i = q := by
  simp [updateProc]

theorem updateProc_proc_ne {n : Nat} {U : Collection (sig n)}
    (s : Config U) {i j : Fin n} (q : ProcState) (hne : j ≠ i) :
    (updateProc s i q).1.proc j = s.1.proc j := by
  simp [updateProc, hne]

theorem updateProc_inj {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) {q₁ q₂ : ProcState}
    (h : updateProc s i q₁ = updateProc s i q₂) : q₁ = q₂ := by
  have hproc := congrArg (fun c : Config U => c.1.proc i) h
  rw [updateProc_proc_self, updateProc_proc_self] at hproc
  exact hproc

theorem config_eq_updateProc {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} {q : ProcState}
    (hpi : t.1.proc i = q)
    (hpne : ∀ j, j ≠ i → t.1.proc j = s.1.proc j)
    (hheap : t.1.heap = s.1.heap)
    (hui : t.2 i = s.2 i)
    (hune : ∀ j, j ≠ i → t.2 j = s.2 j) :
    t = updateProc s i q := by
  apply config_ext
  · funext j
    by_cases hj : j = i
    · subst hj; simpa [updateProc] using hpi
    · simpa [updateProc, hj] using hpne j hj
  · exact hheap
  · funext j
    by_cases hj : j = i
    · subst hj; exact hui
    · exact hune j hj

/-- Configuration-level mass function for a fair coin flip by process `i`. -/
noncomputable def flipConfigFun {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) (t : Config U) : ENNReal :=
  letI := Classical.decEq (Config U)
  (if t = updateProc s i ⟨.wait, .right⟩ then (2 : ENNReal)⁻¹ else 0) +
  (if t = updateProc s i ⟨.wait, .left⟩ then (2 : ENNReal)⁻¹ else 0)

private theorem hasSum_flipConfigFun {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) : HasSum (flipConfigFun s i) 1 := by
  classical
  have h1 : HasSum
      (fun t : Config U => if t = updateProc s i ⟨.wait, .right⟩ then (2 : ENNReal)⁻¹ else 0)
      (2 : ENNReal)⁻¹ :=
    hasSum_ite_eq (updateProc s i ⟨.wait, .right⟩) (2 : ENNReal)⁻¹
  have h2 : HasSum
      (fun t : Config U => if t = updateProc s i ⟨.wait, .left⟩ then (2 : ENNReal)⁻¹ else 0)
      (2 : ENNReal)⁻¹ :=
    hasSum_ite_eq (updateProc s i ⟨.wait, .left⟩) (2 : ENNReal)⁻¹
  have h12 := h1.add h2
  rw [inv_two_add_inv_two_ennreal] at h12
  have heq : (fun t : Config U =>
      (if t = updateProc s i ⟨.wait, .right⟩ then (2 : ENNReal)⁻¹ else 0) +
      (if t = updateProc s i ⟨.wait, .left⟩ then (2 : ENNReal)⁻¹ else 0)) =
      flipConfigFun s i := by
    funext t
    simp only [flipConfigFun]
    by_cases hr : t = updateProc s i ⟨.wait, .right⟩ <;>
    by_cases hl : t = updateProc s i ⟨.wait, .left⟩ <;>
    simp [hr, hl]
  rwa [heq] at h12

/-- Fair binary coin-flip PMF lifted to closed system configurations. -/
noncomputable def flipConfigPMF {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) : PMF (Config U) :=
  ⟨flipConfigFun s i, hasSum_flipConfigFun s i⟩

theorem updateProc_wait_right_ne_left {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) :
    updateProc s i ⟨.wait, .right⟩ ≠ updateProc s i ⟨.wait, .left⟩ := by
  intro h
  have hq := updateProc_inj s i h
  cases hq

theorem flipConfigPMF_right {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) :
    flipConfigPMF s i (updateProc s i ⟨.wait, .right⟩) = (2 : ENNReal)⁻¹ := by
  change flipConfigFun s i (updateProc s i ⟨.wait, .right⟩) = (2 : ENNReal)⁻¹
  simp [flipConfigFun, updateProc_wait_right_ne_left s i]

theorem flipConfigPMF_left {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) :
    flipConfigPMF s i (updateProc s i ⟨.wait, .left⟩) = (2 : ENNReal)⁻¹ := by
  change flipConfigFun s i (updateProc s i ⟨.wait, .left⟩) = (2 : ENNReal)⁻¹
  simp [flipConfigFun, (updateProc_wait_right_ne_left s i).symm]

theorem mem_support_flipConfigPMF {n : Nat} {U : Collection (sig n)}
    (s : Config U) (i : Fin n) (t : Config U) :
    t ∈ (flipConfigPMF s i).support ↔
      t = updateProc s i ⟨.wait, .right⟩ ∨ t = updateProc s i ⟨.wait, .left⟩ := by
  rw [PMF.mem_support_iff]
  change flipConfigFun s i t ≠ 0 ↔ _
  unfold flipConfigFun
  by_cases hr : t = updateProc s i ⟨.wait, .right⟩
  · subst hr
    simp [updateProc_wait_right_ne_left s i]
  · by_cases hl : t = updateProc s i ⟨.wait, .left⟩
    · subst hl
      simp [(updateProc_wait_right_ne_left s i).symm]
    · simp [hr, hl]

/-- Closed probabilistic transition relation: `flip` uses `flipConfigPMF`; all
other closed transitions use point masses `PMF.pure`. -/
def closedProbTransition {n : Nat} (U : Collection (sig n))
    (s : Config U) (a : Label (sig n)) (μ : PMF (Config U)) : Prop :=
  match a with
  | ⟨i, .internal .flip⟩ =>
    (s.1.proc i).pc = .flip ∧ μ = flipConfigPMF s i
  | _ =>
    ∃ t, (closed (machine n) U).step s a t ∧ μ = PMF.pure t

/-- Closed `ProbAutomaton` for `LehmannRabin` with cyclic user collection `U`. -/
noncomputable def closedProb (n : Nat) (U : Collection (sig n)) :
    ProbAutomaton (Config U) (Label (sig n)) where
  role := (closed (machine n) U).role
  initial := (closed (machine n) U).initial
  transition := closedProbTransition U
  initialized := (closed (machine n) U).initialized
  labeled := by
    intro s a μ htr
    rcases a with ⟨i, op⟩
    cases op with
    | internal lop =>
      cases lop
      rcases htr with ⟨hpc, _⟩
      have hstep : (closed (machine n) U).step s ⟨i, .internal .flip⟩
          (updateProc s i ⟨.wait, .right⟩) := by
        rw [closed_step_internal_iff]
        refine ⟨⟨hpc, .inl (by simp [updateProc])⟩, rfl, ?_, rfl, fun _ _ => rfl⟩
        intro j hj
        simp [updateProc, hj]
      exact (closed (machine n) U).step_labeled hstep
    | port d b =>
      rcases htr with ⟨t, hstep, _⟩
      exact (closed (machine n) U).step_labeled hstep
    | access x acc =>
      rcases htr with ⟨t, hstep, _⟩
      exact (closed (machine n) U).step_labeled hstep
    | user u =>
      rcases htr with ⟨t, hstep, _⟩
      exact (closed (machine n) U).step_labeled hstep
  input_enabled := by
    intro s a ha
    obtain ⟨t, hstep⟩ := (closed (machine n) U).input_enabled s a ha
    rcases a with ⟨i, op⟩
    cases op with
    | internal lop =>
      cases lop
      have hpc := (closed_step_internal_iff.mp hstep).1.1
      exact ⟨flipConfigPMF s i, hpc, rfl⟩
    | port d b => exact ⟨PMF.pure t, t, hstep, rfl⟩
    | access x acc => exact ⟨PMF.pure t, t, hstep, rfl⟩
    | user u => exact ⟨PMF.pure t, t, hstep, rfl⟩

theorem closedProb_ordinary_initial_iff {n : Nat} (U : Collection (sig n)) (s : Config U) :
    (closedProb n U).ordinary.initial s ↔ (closed (machine n) U).initial s :=
  Iff.rfl

/-- Exact supported-step equivalence between the closed `ProbAutomaton` and the
ordinary closed shared-memory automaton. -/
theorem closedProb_ordinary_step_iff {n : Nat} (U : Collection (sig n))
    (s : Config U) (a : Label (sig n)) (t : Config U) :
    (closedProb n U).ordinary.step s a t ↔ (closed (machine n) U).step s a t := by
  rcases a with ⟨i, op⟩
  cases op with
  | internal lop =>
    cases lop
    constructor
    · rintro ⟨μ, ⟨hpc, rfl⟩, hmem⟩
      rcases (mem_support_flipConfigPMF s i t).mp hmem with rfl | rfl
      · rw [closed_step_internal_iff]
        exact ⟨⟨hpc, .inl (by simp [updateProc])⟩, rfl,
          fun j hj => by simp [updateProc, hj], rfl, fun _ _ => rfl⟩
      · rw [closed_step_internal_iff]
        exact ⟨⟨hpc, .inr (by simp [updateProc])⟩, rfl,
          fun j hj => by simp [updateProc, hj], rfl, fun _ _ => rfl⟩
    · intro hstep
      rcases closed_step_internal_iff.mp hstep with ⟨⟨hpc, hdir⟩, hheap, hpne, hui, hune⟩
      refine ⟨flipConfigPMF s i, ⟨hpc, rfl⟩, (mem_support_flipConfigPMF s i t).mpr ?_⟩
      rcases hdir with hdir | hdir
      · exact .inl (config_eq_updateProc hdir hpne hheap hui hune)
      · exact .inr (config_eq_updateProc hdir hpne hheap hui hune)
  | port d b =>
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hmem⟩
      exact (PMF.mem_support_pure_iff _ _).mp hmem ▸ hu
    · intro hstep
      exact ⟨PMF.pure t, ⟨t, hstep, rfl⟩, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  | access x acc =>
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hmem⟩
      exact (PMF.mem_support_pure_iff _ _).mp hmem ▸ hu
    · intro hstep
      exact ⟨PMF.pure t, ⟨t, hstep, rfl⟩, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  | user u =>
    constructor
    · rintro ⟨_, ⟨u', hu', rfl⟩, hmem⟩
      exact (PMF.mem_support_pure_iff _ _).mp hmem ▸ hu'
    · intro hstep
      exact ⟨PMF.pure t, ⟨t, hstep, rfl⟩, (PMF.mem_support_pure_iff _ _).mpr rfl⟩

/-- Fresh-draw separation in the closed `ProbAutomaton`: scheduling `⟨i, .internal .flip⟩`
uniquely produces `flipConfigPMF s i` with probability `1/2` for each direction. -/
theorem closedProb_flip_unique {n : Nat} (U : Collection (sig n))
    (s : Config U) (i : Fin n) (μ : PMF (Config U)) :
    (closedProb n U).transition s ⟨i, .internal .flip⟩ μ ↔
      (s.1.proc i).pc = .flip ∧ μ = flipConfigPMF s i :=
  Iff.rfl

/-! ### 4. Step Characterizations, Failed Polling, and Inactive Quiescence -/

section StepLemmas

variable {n : Nat} {U : Collection (sig n)}

/-- Failed first-fork polling in `wait` is always an enabled stuttering step. -/
theorem pollFirst_enabled_when_busy {s : Config U} {i : Fin n}
    (hpc : (s.1.proc i).pc = .wait)
    (hbusy : s.1.heap (sideFork i (s.1.proc i).first) = true) :
    (closed (machine n) U).step s
      ⟨i, .access (sideFork i (s.1.proc i).first)
        (mkAccess i (s.1.proc i).first .pollFirst)⟩ s := by
  rw [closed_step_access_iff]
  refine ⟨⟨hpc, rfl⟩, ?_, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  exact ⟨hpc, rfl, by simp [hbusy]⟩

/-- An inactive process (`rem` or `crit`) has no enabled controlled step. -/
theorem no_controlled_step_of_inactive {s t : Config U} {i : Fin n}
    {op : Op (ports (sig n)) i}
    (hinact : (s.1.proc i).pc = .rem ∨ (s.1.proc i).pc = .crit)
    (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) : False := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant =>
        have hlt : (s.1.proc i).pc = .leaveTry := hport.1
        rcases hinact with h | h <;> rw [h] at hlt <;> cases hlt
      | done =>
        have hle : (s.1.proc i).pc = .leaveExit := hport.1
        rcases hinact with h | h <;> rw [h] at hle <;> cases hle
  | internal lop =>
    cases lop
    have hfl : (s.1.proc i).pc = .flip := (closed_step_internal_iff.mp hstep).1.1
    rcases hinact with h | h <;> rw [h] at hfl <;> cases hfl
  | access x acc =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases acc with ⟨_, ⟨side, _, fop⟩⟩
    cases fop with
    | pollFirst =>
      change _ ∧ _ at hready
      rcases hinact with h | h <;> simp [h] at hready
    | checkSecond =>
      change _ ∧ _ at hready
      rcases hinact with h | h <;> simp [h] at hready
    | dropFirst =>
      change _ ∧ _ at hready
      rcases hinact with h | h <;> simp [h] at hready
    | reset =>
      cases side with
      | right =>
        change (s.1.proc i).pc = .resetRight at hready
        rcases hinact with h | h <;> rw [h] at hready <;> cases hready
      | left =>
        change (s.1.proc i).pc = .resetLeft at hready
        rcases hinact with h | h <;> rw [h] at hready <;> cases hready
  | user _ => exact hctrl

/-- Any step that is not a controlled step of an active process `i` leaves `i`'s
local state completely unchanged (even input transitions stutter when `pc ≠ rem, crit`). -/
theorem proc_eq_of_non_controlled_step {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hact : activePC (s.1.proc i).pc)
    (hstep : (closed (machine n) U).step s a t)
    (hnot : ¬ (a.1 = i ∧ IsControlledOp a.2)) :
    t.1.proc i = s.1.proc i := by
  rcases a with ⟨j, op⟩
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hport := (closed_step_port_input_iff.mp hstep).1
        cases b with
        | tryEntry => simpa [machine, portStep, hact.1] using hport
        | release => simpa [machine, portStep, hact.2] using hport
      | output => exact (hnot ⟨rfl, trivial⟩).elim
    | internal _ => exact (hnot ⟨rfl, trivial⟩).elim
    | access _ _ => exact (hnot ⟨rfl, trivial⟩).elim
    | user _ => exact (closed_step_user_iff.mp hstep).1
  · exact closed_step_proc_ne hstep (Ne.symm hji)

/-- A process in `rem` can leave `rem` only via its own `.tryEntry` input. -/
theorem rem_preserved_unless_tryEntry {s t : Config U} {a : Label (sig n)} {i : Fin n}
    (hrem : (s.1.proc i).pc = .rem)
    (hstep : (closed (machine n) U).step s a t)
    (hnot : a ≠ ⟨i, .port .input .tryEntry⟩) :
    (t.1.proc i).pc = .rem := by
  rcases a with ⟨j, op⟩
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        cases b with
        | tryEntry => exact (hnot rfl).elim
        | release =>
          have hport := (closed_step_port_input_iff.mp hstep).1
          have hne : (s.1.proc j).pc ≠ .crit := by rw [hrem]; decide
          have heq : t.1.proc j = s.1.proc j := by simpa [machine, portStep, hne] using hport
          rw [heq, hrem]
      | output => exact (no_controlled_step_of_inactive (.inl hrem) (by trivial) hstep).elim
    | internal _ => exact (no_controlled_step_of_inactive (.inl hrem) (by trivial) hstep).elim
    | access _ _ => exact (no_controlled_step_of_inactive (.inl hrem) (by trivial) hstep).elim
    | user _ =>
      rw [(closed_step_user_iff.mp hstep).1, hrem]
  · rw [closed_step_proc_ne hstep (Ne.symm hji), hrem]

end StepLemmas

/-! ### 5. Reachability Invariants: Exact Occupancy and Exclusive Logical Holders -/

/-- Core safety and ownership invariant of `LehmannRabin`:
1. Exact occupancy: a physical Boolean fork bit is `true` iff some philosopher
   logically holds that fork.
2. Exclusive logical holders: at most one philosopher logically holds any fork. -/
structure MachineInvariant {n : Nat} {U : Collection (sig n)} (s : Config U) : Prop where
  occupancy : ∀ f : Fin n, s.1.heap f = true ↔ ∃ i : Fin n, HoldsFork s i f
  exclusive : ∀ f i j : Fin n, HoldsFork s i f → HoldsFork s j f → i = j

section InvariantProof

variable {n : Nat} {U : Collection (sig n)}

private theorem machineInvariant_preserve {s t : Config U}
    (hinv : MachineInvariant s)
    (hheap : t.1.heap = s.1.heap)
    (hhold : ∀ j f, HoldsFork t j f ↔ HoldsFork s j f) :
    MachineInvariant t where
  occupancy f := by
    rw [hheap, hinv.occupancy f]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, (hhold j f).mpr hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j, (hhold j f).mp hj⟩
  exclusive f j k hj hk :=
    hinv.exclusive f j k ((hhold j f).mp hj) ((hhold k f).mp hk)

private theorem machineInvariant_acquire {s t : Config U} {i x : Fin n}
    (hinv : MachineInvariant s)
    (hfree : s.1.heap x = false)
    (htrue : t.1.heap x = true)
    (hheap_ne : ∀ y, y ≠ x → t.1.heap y = s.1.heap y)
    (hproc_ne : ∀ j, j ≠ i → t.1.proc j = s.1.proc j)
    (hhold_ix : HoldsFork t i x)
    (hhold_i_ne : ∀ f, f ≠ x → (HoldsFork t i f ↔ HoldsFork s i f)) :
    MachineInvariant t := by
  have hno_sx : ∀ k, ¬ HoldsFork s k x := by
    intro k hk
    have hst : s.1.heap x = true := (hinv.occupancy x).mpr ⟨k, hk⟩
    rw [hfree] at hst
    cases hst
  refine ⟨?_, ?_⟩
  · intro f
    by_cases hfx : f = x
    · subst hfx
      exact ⟨fun _ => ⟨i, hhold_ix⟩, fun _ => htrue⟩
    · rw [hheap_ne f hfx, hinv.occupancy f]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hki : k = i
        · subst hki; exact ⟨k, (hhold_i_ne f hfx).mpr hk⟩
        · exact ⟨k, by unfold HoldsFork; rw [hproc_ne k hki]; exact hk⟩
      · rintro ⟨k, hk⟩
        by_cases hki : k = i
        · subst hki; exact ⟨k, (hhold_i_ne f hfx).mp hk⟩
        · exact ⟨k, by unfold HoldsFork at hk ⊢; rw [← hproc_ne k hki]; exact hk⟩
  · intro f j k hj hk
    by_cases hfx : f = x
    · subst hfx
      have hji : j = i := by
        by_contra hne
        have : HoldsFork s j f := by
          unfold HoldsFork at hj ⊢
          rw [← hproc_ne j hne]; exact hj
        exact hno_sx j this
      have hki : k = i := by
        by_contra hne
        have : HoldsFork s k f := by
          unfold HoldsFork at hk ⊢
          rw [← hproc_ne k hne]; exact hk
        exact hno_sx k this
      exact hji.trans hki.symm
    · have hsj : HoldsFork s j f := by
        by_cases hji : j = i
        · subst hji; exact (hhold_i_ne f hfx).mp hj
        · unfold HoldsFork at hj ⊢; rw [← hproc_ne j hji]; exact hj
      have hsk : HoldsFork s k f := by
        by_cases hki : k = i
        · subst hki; exact (hhold_i_ne f hfx).mp hk
        · unfold HoldsFork at hk ⊢; rw [← hproc_ne k hki]; exact hk
      exact hinv.exclusive f j k hsj hsk

private theorem machineInvariant_release {s t : Config U} {i x : Fin n}
    (hinv : MachineInvariant s)
    (hhold_sx : HoldsFork s i x)
    (hfalse : t.1.heap x = false)
    (hheap_ne : ∀ y, y ≠ x → t.1.heap y = s.1.heap y)
    (hproc_ne : ∀ j, j ≠ i → t.1.proc j = s.1.proc j)
    (hnot_tx : ¬ HoldsFork t i x)
    (hhold_i_ne : ∀ f, f ≠ x → (HoldsFork t i f ↔ HoldsFork s i f)) :
    MachineInvariant t := by
  have hno_tx : ∀ k, ¬ HoldsFork t k x := by
    intro k hk
    by_cases hki : k = i
    · subst hki; exact hnot_tx hk
    · have hsk : HoldsFork s k x := by
        unfold HoldsFork at hk ⊢
        rw [← hproc_ne k hki]; exact hk
      exact hki (hinv.exclusive x k i hsk hhold_sx)
  refine ⟨?_, ?_⟩
  · intro f
    by_cases hfx : f = x
    · subst hfx
      rw [hfalse]
      constructor
      · intro h; cases h
      · rintro ⟨k, hk⟩; exact (hno_tx k hk).elim
    · rw [hheap_ne f hfx, hinv.occupancy f]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hki : k = i
        · subst hki; exact ⟨k, (hhold_i_ne f hfx).mpr hk⟩
        · exact ⟨k, by unfold HoldsFork; rw [hproc_ne k hki]; exact hk⟩
      · rintro ⟨k, hk⟩
        by_cases hki : k = i
        · subst hki; exact ⟨k, (hhold_i_ne f hfx).mp hk⟩
        · exact ⟨k, by unfold HoldsFork at hk ⊢; rw [← hproc_ne k hki]; exact hk⟩
  · intro f j k hj hk
    by_cases hfx : f = x
    · subst hfx
      exact (hno_tx j hj).elim
    · have hsj : HoldsFork s j f := by
        by_cases hji : j = i
        · subst hji; exact (hhold_i_ne f hfx).mp hj
        · unfold HoldsFork at hj ⊢; rw [← hproc_ne j hji]; exact hj
      have hsk : HoldsFork s k f := by
        by_cases hki : k = i
        · subst hki; exact (hhold_i_ne f hfx).mp hk
        · unfold HoldsFork at hk ⊢; rw [← hproc_ne k hki]; exact hk
      exact hinv.exclusive f j k hsj hsk

private theorem holdsFork_iff_of_holdsSide_iff {i f : Fin n} {p q : ProcState}
    (hside : ∀ side, holdsSide q side ↔ holdsSide p side) :
    holdsFork i q f ↔ holdsFork i p f := by
  unfold holdsFork
  rw [hside .right, hside .left]

theorem machineInvariant_init {s : Config U}
    (hinit : (closed (machine n) U).initial s) :
    MachineInvariant s := by
  rcases (closed_initial_iff.mp hinit).1 with ⟨hproc, hheap⟩
  have hno : ∀ i f, ¬ HoldsFork s i f := by
    intro i f hf
    have hpc : (s.1.proc i).pc = .rem := hproc i
    rcases hf with ⟨hr, _⟩ | ⟨hl, _⟩
    · simp [holdsSide, hpc] at hr
    · simp [holdsSide, hpc] at hl
  refine ⟨?_, ?_⟩
  · intro f
    have hf : s.1.heap f = false := hheap f
    rw [hf]
    constructor
    · intro h; cases h
    · rintro ⟨i, hi⟩; exact (hno i f hi).elim
  · intro f i _ hi _
    exact (hno i f hi).elim

theorem machineInvariant_step (hn : 2 ≤ n) {s t : Config U} {a : Label (sig n)}
    (hinv : MachineInvariant s)
    (hstep : (closed (machine n) U).step s a t) :
    MachineInvariant t := by
  rcases a with ⟨i, op⟩
  cases op with
  | port d b =>
    cases d with
    | input =>
      rcases closed_step_port_input_iff.mp hstep with ⟨hport, hheap, hpne, _, _⟩
      apply machineInvariant_preserve hinv hheap
      intro j f
      by_cases hji : j = i
      · subst hji
        apply holdsFork_iff_of_holdsSide_iff
        intro side
        cases b with
        | tryEntry =>
          by_cases hpc : (s.1.proc j).pc = .rem
          · have hq : t.1.proc j = { s.1.proc j with pc := .flip } := by
              simpa [machine, portStep, hpc] using hport
            simp [holdsSide, hq, hpc]
          · have hq : t.1.proc j = s.1.proc j := by simpa [machine, portStep, hpc] using hport
            rw [hq]
        | release =>
          by_cases hpc : (s.1.proc j).pc = .crit
          · have hq : t.1.proc j = { s.1.proc j with pc := .resetRight } := by
              simpa [machine, portStep, hpc] using hport
            simp [holdsSide, hq, hpc]
          · have hq : t.1.proc j = s.1.proc j := by simpa [machine, portStep, hpc] using hport
            rw [hq]
      · unfold HoldsFork; rw [hpne j hji]
    | output =>
      rcases closed_step_port_output_iff.mp hstep with ⟨hport, hheap, hpne, _, _⟩
      apply machineInvariant_preserve hinv hheap
      intro j f
      by_cases hji : j = i
      · subst hji
        apply holdsFork_iff_of_holdsSide_iff
        intro side
        cases b with
        | grant =>
          rcases hport with ⟨hpc, hq⟩
          simp [holdsSide, hq, hpc]
        | done =>
          rcases hport with ⟨hpc, hq⟩
          simp [holdsSide, hq, hpc]
      · unfold HoldsFork; rw [hpne j hji]
  | internal lop =>
    cases lop
    rcases closed_step_internal_iff.mp hstep with ⟨⟨hpc, hdir⟩, hheap, hpne, _, _⟩
    apply machineInvariant_preserve hinv hheap
    intro j f
    by_cases hji : j = i
    · subst hji
      apply holdsFork_iff_of_holdsSide_iff
      intro side
      rcases hdir with hq | hq <;> simp [holdsSide, hq, hpc]
    · unfold HoldsFork; rw [hpne j hji]
  | user _ =>
    rcases closed_step_user_iff.mp hstep with ⟨hpi, hheap, hpne, _, _⟩
    apply machineInvariant_preserve hinv hheap
    intro j f
    by_cases hji : j = i
    · subst hji; unfold HoldsFork; rw [hpi]
    · unfold HoldsFork; rw [hpne j hji]
  | access x acc =>
    rcases acc with ⟨_, ⟨side, hx, fop⟩⟩
    subst hx
    rcases closed_step_access_iff.mp hstep with ⟨_, hout, hheap_ne, hpne, _, _⟩
    cases fop with
    | pollFirst =>
      rcases hout with ⟨hpc, hfirst, hbranch⟩
      cases hv : s.1.heap (sideFork i side) with
      | false =>
        have hqw : t.1.proc i = { s.1.proc i with pc := .second } ∧
            t.1.heap (sideFork i side) = true := by
          simpa [hv] using hbranch
        apply machineInvariant_acquire hinv hv hqw.2 hheap_ne hpne
        · unfold HoldsFork
          rw [holdsFork_sideFork hn i (t.1.proc i) side]
          simp [holdsSide, hqw.1, hfirst]
        · intro f hf
          unfold HoldsFork
          rw [holdsFork_of_ne_sideFork hf, holdsFork_of_ne_sideFork hf]
          have hne_side : side ≠ oppSide side := (oppSide_ne_self side).symm
          simp [holdsSide, hqw.1, hpc, hfirst, hne_side]
      | true =>
        have hqw : t.1.proc i = s.1.proc i ∧ t.1.heap (sideFork i side) = true := by
          simpa [hv] using hbranch
        have hheap : t.1.heap = s.1.heap := by
          funext y
          by_cases hy : y = sideFork i side
          · subst hy; rw [hqw.2, hv]
          · exact hheap_ne y hy
        apply machineInvariant_preserve hinv hheap
        intro j f
        by_cases hji : j = i
        · subst hji; unfold HoldsFork; rw [hqw.1]
        · unfold HoldsFork; rw [hpne j hji]
    | checkSecond =>
      rcases hout with ⟨hpc, hfirst, hbranch⟩
      have hpf : (s.1.proc i).first = oppSide side := oppSide_eq_iff.mp hfirst
      cases hv : s.1.heap (sideFork i side) with
      | false =>
        have hqw : t.1.proc i = { s.1.proc i with pc := .leaveTry } ∧
            t.1.heap (sideFork i side) = true := by
          simpa [hv] using hbranch
        apply machineInvariant_acquire hinv hv hqw.2 hheap_ne hpne
        · unfold HoldsFork
          rw [holdsFork_sideFork hn i (t.1.proc i) side]
          simp [holdsSide, hqw.1]
        · intro f hf
          unfold HoldsFork
          rw [holdsFork_of_ne_sideFork hf, holdsFork_of_ne_sideFork hf]
          simp [holdsSide, hqw.1, hpc, hpf]
      | true =>
        have hqw : t.1.proc i = { s.1.proc i with pc := .drop } ∧
            t.1.heap (sideFork i side) = true := by
          simpa [hv] using hbranch
        have hheap : t.1.heap = s.1.heap := by
          funext y
          by_cases hy : y = sideFork i side
          · subst hy; rw [hqw.2, hv]
          · exact hheap_ne y hy
        apply machineInvariant_preserve hinv hheap
        intro j f
        by_cases hji : j = i
        · subst hji
          apply holdsFork_iff_of_holdsSide_iff
          intro sd
          simp [holdsSide, hqw.1, hpc]
        · unfold HoldsFork; rw [hpne j hji]
    | dropFirst =>
      rcases hout with ⟨hpc, hfirst, hq, hw⟩
      apply machineInvariant_release hinv _ hw hheap_ne hpne
      · unfold HoldsFork
        rw [holdsFork_sideFork hn i (t.1.proc i) side]
        simp [holdsSide, hq]
      · intro f hf
        unfold HoldsFork
        rw [holdsFork_of_ne_sideFork hf, holdsFork_of_ne_sideFork hf]
        have hne_side : side ≠ oppSide side := (oppSide_ne_self side).symm
        simp [holdsSide, hq, hpc, hfirst, hne_side]
      · unfold HoldsFork
        rw [holdsFork_sideFork hn i (s.1.proc i) side]
        simp [holdsSide, hpc, hfirst]
    | reset =>
      cases side with
      | right =>
        rcases hout with ⟨hpc, hq, hw⟩
        apply machineInvariant_release hinv _ hw hheap_ne hpne
        · unfold HoldsFork
          rw [holdsFork_sideFork hn i (t.1.proc i) .right]
          simp [holdsSide, hq]
        · intro f hf
          unfold HoldsFork
          rw [holdsFork_of_ne_sideFork hf, holdsFork_of_ne_sideFork hf]
          simp [holdsSide, hq, hpc, oppSide]
        · unfold HoldsFork
          rw [holdsFork_sideFork hn i (s.1.proc i) .right]
          simp [holdsSide, hpc]
      | left =>
        rcases hout with ⟨hpc, hq, hw⟩
        apply machineInvariant_release hinv _ hw hheap_ne hpne
        · unfold HoldsFork
          rw [holdsFork_sideFork hn i (t.1.proc i) .left]
          simp [holdsSide, hq]
        · intro f hf
          unfold HoldsFork
          rw [holdsFork_of_ne_sideFork hf, holdsFork_of_ne_sideFork hf]
          simp [holdsSide, hq, hpc, oppSide]
        · unfold HoldsFork
          rw [holdsFork_sideFork hn i (s.1.proc i) .left]
          simp [holdsSide, hpc]

/-- Every reachable state of `LehmannRabin` (`n ≥ 3`) satisfies exact Boolean
occupancy and exclusive logical fork ownership. -/
theorem machineInvariant_of_reachable (hn : 3 ≤ n) {s : Config U}
    (hr : Reachable (machine n) U s) : MachineInvariant s :=
  invariant_of_reachable_generic MachineInvariant
    (fun _ h => machineInvariant_init h)
    (fun _ _ _ hinv hstep => machineInvariant_step (by omega) hinv hstep)
    hr

end InvariantProof

namespace MachineInvariant

variable {n : Nat} {U : Collection (sig n)} {s : Config U}

theorem heap_eq_true_of_holdsFork (hinv : MachineInvariant s) {i f : Fin n}
    (h : HoldsFork s i f) : s.1.heap f = true :=
  (hinv.occupancy f).mpr ⟨i, h⟩

theorem heap_eq_false_iff_no_holder (hinv : MachineInvariant s) (f : Fin n) :
    s.1.heap f = false ↔ ∀ i, ¬ HoldsFork s i f := by
  constructor
  · intro hf i hi
    have ht := hinv.heap_eq_true_of_holdsFork hi
    rw [hf] at ht
    cases ht
  · intro hno
    cases hv : s.1.heap f with
    | false => rfl
    | true =>
      obtain ⟨i, hi⟩ := (hinv.occupancy f).mp hv
      exact (hno i hi).elim

theorem no_overlap_holdsBoth (hn : 2 ≤ n) (hinv : MachineInvariant s) {i j : Fin n}
    (hi : HoldsBoth s i) (hj : HoldsBoth s j) :
    ¬ Overlap (dpNeeds n) i j := by
  rintro ⟨hne, f, hfi, hfj⟩
  have h1 : HoldsFork s i f := (holdsBoth_iff_all_dpNeeds hn i (s.1.proc i)).mp hi f hfi
  have h2 : HoldsFork s j f := (holdsBoth_iff_all_dpNeeds hn j (s.1.proc j)).mp hj f hfj
  exact hne (hinv.exclusive f i j h1 h2)

theorem no_overlap_crit_pc (hn : 2 ≤ n) (hinv : MachineInvariant s) {i j : Fin n}
    (hi : (s.1.proc i).pc = .crit) (hj : (s.1.proc j).pc = .crit) :
    ¬ Overlap (dpNeeds n) i j :=
  hinv.no_overlap_holdsBoth hn
    ((holdsBoth_iff _).mpr (.inr (.inl hi)))
    ((holdsBoth_iff _).mpr (.inr (.inl hj)))

theorem neighbor_not_holds_shared (hn : 2 ≤ n) (hinv : MachineInvariant s)
    {i : Fin n} {side : ForkSide} (hi : HoldsSide s i side) :
    ¬ HoldsSide s (sideNeighbor i side) (oppSide side) := by
  intro hj
  have h1 : HoldsFork s i (sideFork i side) :=
    (holdsFork_sideFork hn i (s.1.proc i) side).mpr hi
  have h2 : HoldsFork s (sideNeighbor i side) (sideFork i side) := by
    rw [← sideFork_neighbor i side]
    exact (holdsFork_sideFork hn (sideNeighbor i side) _ (oppSide side)).mpr hj
  exact (sideNeighbor_ne_self hn i side).symm (hinv.exclusive _ _ _ h1 h2)

theorem heap_free_iff_neither_incident_holds (hn : 2 ≤ n) (hinv : MachineInvariant s)
    (i : Fin n) (side : ForkSide) :
    s.1.heap (sideFork i side) = false ↔
      ¬ HoldsSide s i side ∧ ¬ HoldsSide s (sideNeighbor i side) (oppSide side) := by
  rw [hinv.heap_eq_false_iff_no_holder]
  constructor
  · intro hno
    refine ⟨fun hi => hno i ((holdsFork_sideFork hn i _ side).mpr hi), fun hj => ?_⟩
    apply hno (sideNeighbor i side)
    rw [← sideFork_neighbor i side]
    exact (holdsFork_sideFork hn (sideNeighbor i side) _ (oppSide side)).mpr hj
  · rintro ⟨hni, hnj⟩ k hk
    by_cases hki : k = i
    · subst hki
      exact hni ((holdsFork_sideFork hn k _ side).mp hk)
    · have hkn : k = sideNeighbor i side :=
        other_incident_eq_sideNeighbor (holdsFork_mem_dpNeeds hk) hki
      subst hkn
      rw [← sideFork_neighbor i side] at hk
      exact hnj ((holdsFork_sideFork hn (sideNeighbor i side) _ (oppSide side)).mp hk)

theorem heap_free_of_side_unheld_and_neighbor_rem (hn : 2 ≤ n) (hinv : MachineInvariant s)
    {i : Fin n} {side : ForkSide}
    (hni : ¬ HoldsSide s i side)
    (hrem : (s.1.proc (sideNeighbor i side)).pc = .rem) :
    s.1.heap (sideFork i side) = false := by
  rw [hinv.heap_free_iff_neither_incident_holds hn i side]
  exact ⟨hni, by simp [HoldsSide, holdsSide, hrem]⟩

end MachineInvariant

/-- Effects of a successful second-fork acquisition:
acquiring the opposite fork from `second` atomically sets that fork bit to `true`,
transitions `pc` to `leaveTry` preserving `first`, establishes `HoldsBoth`, keeps
both incident forks `true` and unheld by cyclic neighbors, and preserves
`MachineInvariant`. -/
theorem checkSecond_free_effects {n : Nat} (hn : 2 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {i x : Fin n} {a : (sig n).Access i x}
    (hinv : MachineInvariant s)
    (hstep : (closed (machine n) U).step s ⟨i, .access x a⟩ t)
    (hop : a.op.op = .checkSecond)
    (hfree : s.1.heap x = false) :
    x = sideFork i (oppSide (s.1.proc i).first) ∧
    (s.1.proc i).pc = .second ∧
    t.1.proc i = { s.1.proc i with pc := .leaveTry } ∧
    HoldsBoth t i ∧
    t.1.heap (rightFork i) = true ∧
    t.1.heap (leftFork i) = true ∧
    (∀ y, y ≠ x → t.1.heap y = s.1.heap y) ∧
    (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
    (∀ side, ¬ HoldsSide t (sideNeighbor i side) (oppSide side)) ∧
    MachineInvariant t := by
  rcases a with ⟨_, ⟨side, hx, fop⟩⟩
  simp only at hop
  subst hop hx
  have hinv_t : MachineInvariant t := machineInvariant_step hn hinv hstep
  rcases closed_step_access_iff.mp hstep with ⟨_, ⟨hpc, hside, hbranch⟩, hheap_ne, hpne, _, _⟩
  have hqw : t.1.proc i = { s.1.proc i with pc := .leaveTry } ∧
      t.1.heap (sideFork i side) = true := by
    simpa [hfree] using hbranch
  have hboth : HoldsBoth t i := (holdsBoth_iff (t.1.proc i)).mpr (.inl (by simp [hqw.1]))
  have hr : t.1.heap (rightFork i) = true :=
    hinv_t.heap_eq_true_of_holdsFork
      ((holdsFork_sideFork hn i (t.1.proc i) .right).mpr hboth.1)
  have hl : t.1.heap (leftFork i) = true :=
    hinv_t.heap_eq_true_of_holdsFork
      ((holdsFork_sideFork hn i (t.1.proc i) .left).mpr hboth.2)
  refine ⟨by rw [hside], hpc, hqw.1, hboth, hr, hl, hheap_ne, hpne, ?_, hinv_t⟩
  intro sd
  cases sd with
  | right => exact hinv_t.neighbor_not_holds_shared hn hboth.1
  | left => exact hinv_t.neighbor_not_holds_shared hn hboth.2

/-! ### 6. Cyclic-User Bridge: Region Agreement, Well-Formedness, Quiescence, Exclusion -/

/-- Full reachable invariant combining physical/logical fork ownership and
user-region agreement. -/
structure FullInvariant {n : Nat} (U : Collection (sig n)) (s : Config U) : Prop where
  machineInv : MachineInvariant s
  regionAgree : ∀ i : Fin n, regionAt U s i = expectedRegion (s.1.proc i).pc

section CyclicBridge

variable {n : Nat} {U : Collection (sig n)}

theorem regionAgree_of_reachable {s : Config U}
    (hr : Reachable (machine n) U s) :
    ∀ i : Fin n, regionAt U s i = expectedRegion (s.1.proc i).pc := by
  refine invariant_of_reachable_generic
    (fun c => ∀ i, regionAt U c i = expectedRegion (c.1.proc i).pc) ?_ ?_ hr
  · intro z hz i
    rcases closed_initial_iff.mp hz with ⟨⟨hproc, _⟩, huser⟩
    have hpc : (z.1.proc i).pc = .rem := hproc i
    rw [hpc]
    exact U.remainder (huser i)
  · intro z a t ih hstep j
    rcases a with ⟨i, op⟩
    by_cases hji : j = i
    · subst hji
      cases op with
      | port d b =>
        cases d with
        | input =>
          rcases closed_step_port_input_iff.mp hstep with ⟨hport, _, _, hsend, _⟩
          cases b with
          | tryEntry =>
            rcases U.sends hsend with ⟨hsrc, hdst⟩
            have hrem : (z.1.proc j).pc = .rem :=
              (expectedRegion_eq_remainder_iff _).mp ((ih j).symm.trans hsrc)
            have hq : t.1.proc j = { z.1.proc j with pc := .flip } := by
              simpa [machine, portStep, hrem] using hport
            rw [hq]
            exact hdst
          | release =>
            rcases U.sends hsend with ⟨hsrc, hdst⟩
            have hcrit : (z.1.proc j).pc = .crit :=
              (expectedRegion_eq_critical_iff _).mp ((ih j).symm.trans hsrc)
            have hq : t.1.proc j = { z.1.proc j with pc := .resetRight } := by
              simpa [machine, portStep, hcrit] using hport
            rw [hq]
            exact hdst
        | output =>
          rcases closed_step_port_output_iff.mp hstep with ⟨hport, _, _, hrecv, _⟩
          cases b with
          | grant =>
            rcases hport with ⟨hpc, hq⟩
            rw [hq]
            exact U.receives hrecv
          | done =>
            rcases hport with ⟨hpc, hq⟩
            rw [hq]
            exact U.receives hrecv
      | internal lop =>
        cases lop
        rcases closed_step_internal_iff.mp hstep with ⟨⟨hpc, hdir⟩, _, _, huj, _⟩
        have hreg : regionAt U t j = regionAt U z j := congrArg U.region huj
        rw [hreg, ih j, hpc]
        rcases hdir with hq | hq <;> rw [hq] <;> rfl
      | access x acc =>
        rcases acc with ⟨_, ⟨side, _, fop⟩⟩
        rcases closed_step_access_iff.mp hstep with ⟨_, hout, _, _, huj, _⟩
        have hreg : regionAt U t j = regionAt U z j := congrArg U.region huj
        rw [hreg, ih j]
        cases fop with
        | pollFirst =>
          rcases hout with ⟨hpc, _, hbranch⟩
          cases hv : z.1.heap x
          · simp [hv] at hbranch
            rw [hbranch.1, hpc]
            rfl
          · simp [hv] at hbranch
            rw [hbranch.1]
        | checkSecond =>
          rcases hout with ⟨hpc, _, hbranch⟩
          cases hv : z.1.heap x <;> simp [hv] at hbranch <;> rw [hpc, hbranch.1] <;> rfl
        | dropFirst =>
          rcases hout with ⟨hpc, _, hq, _⟩
          rw [hpc, hq]; rfl
        | reset =>
          cases side with
          | right =>
            rcases hout with ⟨hpc, hq, _⟩
            rw [hpc, hq]; rfl
          | left =>
            rcases hout with ⟨hpc, hq, _⟩
            rw [hpc, hq]; rfl
      | user a' =>
        rcases closed_step_user_iff.mp hstep with ⟨hpj, _, _, hint, _⟩
        rw [hpj, ← ih j]
        exact U.silent hint
    · rw [closed_step_region_ne hstep hji, closed_step_proc_ne hstep hji]
      exact ih j

theorem fullInvariant_of_reachable (hn : 3 ≤ n) {s : Config U}
    (hr : Reachable (machine n) U s) : FullInvariant U s :=
  ⟨machineInvariant_of_reachable hn hr, regionAgree_of_reachable hr⟩

/-- Reachable output well-formedness of `LehmannRabin`. -/
theorem wellFormed :
    WellFormed (machine n) U := by
  intro s hr i b t hstep
  have hreg := regionAgree_of_reachable hr i
  have hport := (closed_step_port_output_iff.mp hstep).1
  change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
  rw [hreg]
  cases b with
  | grant =>
    rw [(portStep_grant_iff _ _).mp hport |>.1]
    rfl
  | done =>
    rw [(portStep_done_iff _ _).mp hport |>.1]
    rfl

/-- Generalized dining-philosophers exclusion for `LehmannRabin` (`n ≥ 3`):
no two cyclic neighbors are simultaneously in `critical`. -/
theorem exclusion (hn : 3 ≤ n) :
    Exclusion (needsExclusion (dpNeeds n)) (machine n) U := by
  intro s hr
  have hinv := fullInvariant_of_reachable hn hr
  rw [needsExclusion_safe_iff]
  intro i hi j hj hov
  rw [mem_criticalUsers] at hi hj
  have hpi : (s.1.proc i).pc = .crit :=
    (expectedRegion_eq_critical_iff _).mp ((hinv.regionAgree i).symm.trans hi)
  have hpj : (s.1.proc j).pc = .crit :=
    (expectedRegion_eq_critical_iff _).mp ((hinv.regionAgree j).symm.trans hj)
  exact hinv.machineInv.no_overlap_crit_pc (by omega) hpi hpj hov

/-- Reachable quiescence of `LehmannRabin`: processes whose users are in
`remainder` or `critical` have no enabled controlled step. -/
theorem quiescent :
    Quiescent (machine n) U := by
  intro s hr i hnotAct hen
  have hreg := regionAgree_of_reachable hr i
  rw [hreg, active_expectedRegion_iff] at hnotAct
  have hinact : (s.1.proc i).pc = .rem ∨ (s.1.proc i).pc = .crit := by
    by_cases hrem : (s.1.proc i).pc = .rem
    · exact .inl hrem
    · by_cases hcrit : (s.1.proc i).pc = .crit
      · exact .inr hcrit
      · exact (hnotAct ⟨hrem, hcrit⟩).elim
  obtain ⟨⟨j, op⟩, t, ⟨hji, hctrl⟩, hstep⟩ := hen
  subst hji
  apply no_controlled_step_of_inactive hinact _ hstep
  cases op with
  | port d b => cases d <;> simp_all [processOp, IsControlledOp]
  | access _ _ => trivial
  | internal _ => trivial
  | user _ => simp [processOp] at hctrl

end CyclicBridge

/-! ### 7. Exit Service and Independent Entry/Exit Progress under Fairness -/

/-- Exact number of controlled steps remaining in the wait-free exit suffix. -/
def exitStepsRemaining : PC → Nat
  | .resetRight => 3
  | .resetLeft => 2
  | .leaveExit => 1
  | _ => 0

/-- Exact number of controlled steps remaining in the trying region when both
cyclic neighbors remain in `rem` (independent of coin outcomes). -/
def isolatedEntrySteps : PC → Nat
  | .drop => 5
  | .flip => 4
  | .wait => 3
  | .second => 2
  | .leaveTry => 1
  | _ => 0

theorem exitStepsRemaining_pos {p : ProcState} (h : isExiting p) :
    0 < exitStepsRemaining p.pc := by
  rcases h with h | h | h <;> rw [h] <;> decide

theorem isolatedEntrySteps_pos {p : ProcState} (h : isTrying p) :
    0 < isolatedEntrySteps p.pc := by
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

/-- Single-step descent in the exit region: every controlled step of an exiting
process `i` either emits `.done` or strictly decreases `exitStepsRemaining` by 1. -/
theorem exit_controlled_step {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hexit : isExiting (s.1.proc i))
    (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    op = .port .output .done ∨
      (isExiting (t.1.proc i) ∧
        exitStepsRemaining (t.1.proc i).pc + 1 = exitStepsRemaining (s.1.proc i).pc) := by
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant =>
        have hlt : (s.1.proc i).pc = .leaveTry := hport.1
        rcases hexit with h | h | h <;> rw [h] at hlt <;> cases hlt
      | done => exact .inl rfl
  | internal lop =>
    cases lop
    have hfl : (s.1.proc i).pc = .flip := (closed_step_internal_iff.mp hstep).1.1
    rcases hexit with h | h | h <;> rw [h] at hfl <;> cases hfl
  | access x acc =>
    rcases acc with ⟨_, ⟨side, _, fop⟩⟩
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst =>
      have hpc := hout.1
      rcases hexit with h | h | h <;> rw [h] at hpc <;> cases hpc
    | checkSecond =>
      have hpc := hout.1
      rcases hexit with h | h | h <;> rw [h] at hpc <;> cases hpc
    | dropFirst =>
      have hpc := hout.1
      rcases hexit with h | h | h <;> rw [h] at hpc <;> cases hpc
    | reset =>
      cases side with
      | right =>
        rcases hout with ⟨hpc, hq, _⟩
        exact .inr ⟨.inr (.inl (by simp [hq])), by simp [hpc, hq, exitStepsRemaining]⟩
      | left =>
        rcases hout with ⟨hpc, hq, _⟩
        exact .inr ⟨.inr (.inr (by simp [hq])), by simp [hpc, hq, exitStepsRemaining]⟩
  | user _ => exact hctrl.elim

/-- Single-step descent in the trying region when both cyclic neighbors are in
`rem`: every controlled step of `i` either emits `.grant` or strictly decreases
`isolatedEntrySteps` by 1 (regardless of how `.flip` lands). -/
theorem isolated_entry_controlled_step {n : Nat} (hn : 3 ≤ n) {U : Collection (sig n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (sig n)) i}
    (hinv : MachineInvariant s)
    (htry : isTrying (s.1.proc i))
    (hnbr : ∀ j, Overlap (dpNeeds n) i j → (s.1.proc j).pc = .rem)
    (hctrl : IsControlledOp op)
    (hstep : (closed (machine n) U).step s ⟨i, op⟩ t) :
    op = .port .output .grant ∨
      (isTrying (t.1.proc i) ∧
        isolatedEntrySteps (t.1.proc i).pc + 1 = isolatedEntrySteps (s.1.proc i).pc) := by
  have h2 : 2 ≤ n := by omega
  cases op with
  | port d b =>
    cases d with
    | input => exact hctrl.elim
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      cases b with
      | grant => exact .inl rfl
      | done =>
        have hle : (s.1.proc i).pc = .leaveExit := hport.1
        rcases htry with h | h | h | h | h <;> rw [h] at hle <;> cases hle
  | internal lop =>
    cases lop
    rcases (closed_step_internal_iff.mp hstep).1 with ⟨hpc, hdir⟩
    rcases hdir with hq | hq
    · exact .inr ⟨.inr (.inl (by simp [hq])), by simp [hpc, hq, isolatedEntrySteps]⟩
    · exact .inr ⟨.inr (.inl (by simp [hq])), by simp [hpc, hq, isolatedEntrySteps]⟩
  | access x acc =>
    rcases acc with ⟨_, ⟨side, hx, fop⟩⟩
    subst hx
    have hout := (closed_step_access_iff.mp hstep).2.1
    cases fop with
    | pollFirst =>
      rcases hout with ⟨hpc, hfirst, hbranch⟩
      have hni : ¬ HoldsSide s i side := by simp [HoldsSide, holdsSide, hpc]
      have hrem : (s.1.proc (sideNeighbor i side)).pc = .rem :=
        hnbr (sideNeighbor i side) (sideNeighbor_overlap h2 i side)
      have hfree : s.1.heap (sideFork i side) = false :=
        hinv.heap_free_of_side_unheld_and_neighbor_rem h2 hni hrem
      have hq : t.1.proc i = { s.1.proc i with pc := .second } := by
        exact (show _ ∧ _ from by simpa [hfree] using hbranch).1
      exact .inr ⟨.inr (.inr (.inl (by simp [hq]))), by simp [hpc, hq, isolatedEntrySteps]⟩
    | checkSecond =>
      rcases hout with ⟨hpc, hside, hbranch⟩
      have hni : ¬ HoldsSide s i side := by
        have hne : (s.1.proc i).first ≠ side := by
          rw [oppSide_eq_iff.mp hside]
          exact oppSide_ne_self side
        simp [HoldsSide, holdsSide, hpc, hne]
      have hrem : (s.1.proc (sideNeighbor i side)).pc = .rem :=
        hnbr (sideNeighbor i side) (sideNeighbor_overlap h2 i side)
      have hfree : s.1.heap (sideFork i side) = false :=
        hinv.heap_free_of_side_unheld_and_neighbor_rem h2 hni hrem
      have hq : t.1.proc i = { s.1.proc i with pc := .leaveTry } := by
        exact (show _ ∧ _ from by simpa [hfree] using hbranch).1
      exact .inr ⟨.inr (.inr (.inr (.inr (by simp [hq])))), by simp [hpc, hq, isolatedEntrySteps]⟩
    | dropFirst =>
      rcases hout with ⟨hpc, _, hq, _⟩
      exact .inr ⟨.inl (by simp [hq]), by simp [hpc, hq, isolatedEntrySteps]⟩
    | reset =>
      cases side with
      | right =>
        have hpc := hout.1
        rcases htry with h | h | h | h | h <;> rw [h] at hpc <;> cases hpc
      | left =>
        have hpc := hout.1
        rcases htry with h | h | h | h | h <;> rw [h] at hpc <;> cases hpc
  | user _ => exact hctrl.elim

/-! ### 8. Fair Matched-Draw Round-Robin Counterexample (`4 * n`-Step Cycle) -/

/-- Process vector at step `k` (`0 ≤ k ≤ 4 * n`) of the matched-draw round-robin
livelock cycle:
* `0 ≤ k < n`: round 1 — all philosophers flip to `right`, entering `wait`;
* `n ≤ k < 2 * n`: round 2 — all acquire their right fork, entering `second`;
* `2 * n ≤ k < 3 * n`: round 3 — all see their left fork busy, entering `drop`;
* `3 * n ≤ k < 4 * n`: round 4 — all release their right fork, returning to `flip`. -/
def cycleProc (n k : Nat) (i : Fin n) : ProcState :=
  if k < n then
    if i.val < k then ⟨.wait, .right⟩ else ⟨.flip, .right⟩
  else if k < 2 * n then
    if i.val < k - n then ⟨.second, .right⟩ else ⟨.wait, .right⟩
  else if k < 3 * n then
    if i.val < k - 2 * n then ⟨.drop, .right⟩ else ⟨.second, .right⟩
  else
    if i.val < k - 3 * n then ⟨.flip, .right⟩ else ⟨.drop, .right⟩

/-- Boolean fork heap at step `k` (`0 ≤ k ≤ 4 * n`) of the matched-draw cycle. -/
def cycleHeap (n k : Nat) (f : Fin n) : Bool :=
  if k < n then false
  else if k < 2 * n then decide (f.val < k - n)
  else if k < 3 * n then true
  else decide (k - 3 * n ≤ f.val)

/-- Closed configuration at step `k` of the `4 * n`-step matched-draw cycle,
holding any fixed user vector `base.2` (e.g., all users in `trying`). -/
def cycleConfig {n : Nat} {U : Collection (sig n)} (base : Config U) (k : Nat) : Config U :=
  ({ base.1 with proc := cycleProc n k, heap := cycleHeap n k }, base.2)

/-- Label executed at step `k` (`0 ≤ k < 4 * n`) of the matched-draw cycle. -/
def cycleLabel {n : Nat} (hn : 1 ≤ n) (k : Nat) : Label (sig n) :=
  let i : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
  if k < n then ⟨i, .internal .flip⟩
  else if k < 2 * n then ⟨i, .access (rightFork i) (mkAccess i .right .pollFirst)⟩
  else if k < 3 * n then ⟨i, .access (leftFork i) (mkAccess i .left .checkSecond)⟩
  else ⟨i, .access (rightFork i) (mkAccess i .right .dropFirst)⟩

private theorem mod_sub_mul_one {n k : Nat} (hlo : n ≤ k) (hhi : k < 2 * n) :
    k % n = k - n := by
  have hk : k = (k - n) + n := by omega
  conv_lhs => rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - n < n)]

private theorem mod_sub_mul_two {n k : Nat} (hlo : 2 * n ≤ k) (hhi : k < 3 * n) :
    k % n = k - 2 * n := by
  have hk : k = ((k - 2 * n) + n) + n := by omega
  conv_lhs =>
    rw [hk, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 2 * n < n)]

private theorem mod_sub_mul_three {n k : Nat} (hlo : 3 * n ≤ k) (hhi : k < 4 * n) :
    k % n = k - 3 * n := by
  have hk : k = (((k - 3 * n) + n) + n) + n := by omega
  conv_lhs =>
    rw [hk, Nat.add_mod_right, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k - 3 * n < n)]

/-- The `4 * n`-step cycle closes identically back to its starting configuration. -/
theorem cycleConfig_end {n : Nat} (hn : 1 ≤ n) {U : Collection (sig n)} (base : Config U) :
    cycleConfig base (4 * n) = cycleConfig base 0 := by
  apply config_ext
  · funext i
    have hi : i.val < n := i.isLt
    simp only [cycleConfig, cycleProc]
    have h1 : ¬ (4 * n < n) := by omega
    have h2 : ¬ (4 * n < 2 * n) := by omega
    have h3 : ¬ (4 * n < 3 * n) := by omega
    have h4 : i.val < 4 * n - 3 * n := by omega
    have h0 : 0 < n := by omega
    have h0' : ¬ (i.val < 0) := by omega
    simp [h1, h2, h3, h4, h0, h0']
  · funext f
    have hf : f.val < n := f.isLt
    simp only [cycleConfig, cycleHeap]
    have h1 : ¬ (4 * n < n) := by omega
    have h2 : ¬ (4 * n < 2 * n) := by omega
    have h3 : ¬ (4 * n < 3 * n) := by omega
    have h4 : ¬ (4 * n - 3 * n ≤ f.val) := by omega
    have h0 : 0 < n := by omega
    simp [h1, h2, h3, h4, h0]
  · rfl

/-- Every step `0 ≤ k < 4 * n` of the matched-draw cycle is a valid closed step
of `LehmannRabin`. -/
theorem cycle_step {n : Nat} (hn : 1 ≤ n) {U : Collection (sig n)} (base : Config U)
    {k : Nat} (hk : k < 4 * n) :
    (closed (machine n) U).step (cycleConfig base k) (cycleLabel hn k)
      (cycleConfig base (k + 1)) := by
  by_cases hk0 : k < n
  · -- Round 1: process `k` flips to `right` and enters `wait`
    have hmod : k % n = k := Nat.mod_eq_of_lt hk0
    let i : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
    have hival : i.val = k := hmod
    have hlbl : cycleLabel hn k = ⟨i, .internal .flip⟩ := by
      simp [cycleLabel, hk0, i]
    rw [hlbl, closed_step_internal_iff]
    refine ⟨?_, ?_, ?_, rfl, fun _ _ => rfl⟩
    · refine ⟨?_, .inl ?_⟩
      · simp [cycleConfig, cycleProc, hk0, hival]
      · by_cases hk0' : k + 1 < n
        · simp [cycleConfig, cycleProc, hk0', hival]
        · have heq : k + 1 = n := by omega
          have h2n : k + 1 < 2 * n := by omega
          have hsub : k + 1 - n = 0 := by omega
          simp [cycleConfig, cycleProc, hk0', h2n, hsub]
    · funext f
      by_cases hk0' : k + 1 < n
      · simp [cycleConfig, cycleHeap, hk0, hk0']
      · have h2n : k + 1 < 2 * n := by omega
        have hsub : k + 1 - n = 0 := by omega
        simp [cycleConfig, cycleHeap, hk0, hk0', h2n, hsub]
    · intro j hj
      have hjne : j.val ≠ k := fun h => hj (Fin.ext (h.trans hival.symm))
      have hjlt : j.val < n := j.isLt
      by_cases hk0' : k + 1 < n
      · have hiff : j.val < k + 1 ↔ j.val < k := by omega
        simp [cycleConfig, cycleProc, hk0, hk0', hiff]
      · have h2n : k + 1 < 2 * n := by omega
        have hsub : k + 1 - n = 0 := by omega
        have hjk : j.val < k := by omega
        simp [cycleConfig, cycleProc, hk0, hk0', h2n, hsub, hjk]
  · by_cases hk1 : k < 2 * n
    · -- Round 2: process `k - n` acquires its free right fork
      have hmod : k % n = k - n := mod_sub_mul_one (by omega) hk1
      let i : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
      have hival : i.val = k - n := hmod
      have hlbl : cycleLabel hn k =
          ⟨i, .access (rightFork i) (mkAccess i .right .pollFirst)⟩ := by
        simp [cycleLabel, hk0, hk1, i]
      rw [hlbl, closed_step_access_iff]
      have hpk : (cycleConfig base k).1.proc i = ⟨.wait, .right⟩ := by
        simp [cycleConfig, cycleProc, hk0, hk1, hival]
      have hhk : (cycleConfig base k).1.heap (rightFork i) = false := by
        simp [cycleConfig, cycleHeap, rightFork, hk0, hk1, hival]
      have hpk1 : (cycleConfig base (k + 1)).1.proc i = ⟨.second, .right⟩ := by
        have hnot0 : ¬ (k + 1 < n) := by omega
        by_cases hk1' : k + 1 < 2 * n
        · have hlt : i.val < k + 1 - n := by omega
          simp [cycleConfig, cycleProc, hnot0, hk1', hlt]
        · have h3n : k + 1 < 3 * n := by omega
          have hsub : k + 1 - 2 * n = 0 := by omega
          simp [cycleConfig, cycleProc, hnot0, hk1', h3n, hsub]
      have hhk1 : (cycleConfig base (k + 1)).1.heap (rightFork i) = true := by
        have hnot0 : ¬ (k + 1 < n) := by omega
        by_cases hk1' : k + 1 < 2 * n
        · have hlt : i.val < k + 1 - n := by omega
          simp [cycleConfig, cycleHeap, rightFork, hnot0, hk1', hlt]
        · have h3n : k + 1 < 3 * n := by omega
          simp [cycleConfig, cycleHeap, rightFork, hnot0, hk1', h3n]
      refine ⟨?_, ?_, ?_, ?_, rfl, fun _ _ => rfl⟩
      · exact ⟨by simp [hpk], by simp [hpk]⟩
      · exact ⟨by simp [hpk], by simp [hpk], by simp [hhk, hpk, hpk1, hhk1]⟩
      · intro y hy
        have hyne : y.val ≠ k - n := fun h => hy (Fin.ext (h.trans hival.symm))
        have hylt : y.val < n := y.isLt
        have hnot0 : ¬ (k + 1 < n) := by omega
        by_cases hk1' : k + 1 < 2 * n
        · have hiff : y.val < k + 1 - n ↔ y.val < k - n := by omega
          simp [cycleConfig, cycleHeap, hk0, hk1, hnot0, hk1', hiff]
        · have h3n : k + 1 < 3 * n := by omega
          have hyl : y.val < k - n := by omega
          simp [cycleConfig, cycleHeap, hk0, hk1, hnot0, hk1', h3n, hyl]
      · intro j hj
        have hjne : j.val ≠ k - n := fun h => hj (Fin.ext (h.trans hival.symm))
        have hjlt : j.val < n := j.isLt
        have hnot0 : ¬ (k + 1 < n) := by omega
        by_cases hk1' : k + 1 < 2 * n
        · have hiff : j.val < k + 1 - n ↔ j.val < k - n := by omega
          simp [cycleConfig, cycleProc, hk0, hk1, hnot0, hk1', hiff]
        · have h3n : k + 1 < 3 * n := by omega
          have hsub : k + 1 - 2 * n = 0 := by omega
          have hjl : j.val < k - n := by omega
          simp [cycleConfig, cycleProc, hk0, hk1, hnot0, hk1', h3n, hsub, hjl]
    · by_cases hk2 : k < 3 * n
      · -- Round 3: process `k - 2 * n` checks busy left fork and enters `drop`
        have hmod : k % n = k - 2 * n := mod_sub_mul_two (by omega) hk2
        let i : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
        have hival : i.val = k - 2 * n := hmod
        have hlbl : cycleLabel hn k =
            ⟨i, .access (leftFork i) (mkAccess i .left .checkSecond)⟩ := by
          simp [cycleLabel, hk0, hk1, hk2, i]
        rw [hlbl, closed_step_access_iff]
        have hpk : (cycleConfig base k).1.proc i = ⟨.second, .right⟩ := by
          simp [cycleConfig, cycleProc, hk0, hk1, hk2, hival]
        have hhk : (cycleConfig base k).1.heap (leftFork i) = true := by
          simp [cycleConfig, cycleHeap, hk0, hk1, hk2]
        have hpk1 : (cycleConfig base (k + 1)).1.proc i = ⟨.drop, .right⟩ := by
          have hnot0 : ¬ (k + 1 < n) := by omega
          have hnot1 : ¬ (k + 1 < 2 * n) := by omega
          by_cases hk2' : k + 1 < 3 * n
          · have hlt : i.val < k + 1 - 2 * n := by omega
            simp [cycleConfig, cycleProc, hnot0, hnot1, hk2', hlt]
          · have hsub : k + 1 - 3 * n = 0 := by omega
            simp [cycleConfig, cycleProc, hnot0, hnot1, hk2', hsub]
        have hhk1 : ∀ y, (cycleConfig base (k + 1)).1.heap y = true := by
          intro y
          have hnot0 : ¬ (k + 1 < n) := by omega
          have hnot1 : ¬ (k + 1 < 2 * n) := by omega
          by_cases hk2' : k + 1 < 3 * n
          · simp [cycleConfig, cycleHeap, hnot0, hnot1, hk2']
          · have hsub : k + 1 - 3 * n = 0 := by omega
            simp [cycleConfig, cycleHeap, hnot0, hnot1, hk2', hsub]
        refine ⟨?_, ?_, ?_, ?_, rfl, fun _ _ => rfl⟩
        · exact ⟨by simp [hpk], by simp [hpk, oppSide]⟩
        · exact ⟨by simp [hpk], by simp [hpk, oppSide],
            by simp [hhk, hpk, hpk1, hhk1 (leftFork i)]⟩
        · intro y _
          rw [hhk1 y]
          simp [cycleConfig, cycleHeap, hk0, hk1, hk2]
        · intro j hj
          have hjne : j.val ≠ k - 2 * n := fun h => hj (Fin.ext (h.trans hival.symm))
          have hjlt : j.val < n := j.isLt
          have hnot0 : ¬ (k + 1 < n) := by omega
          have hnot1 : ¬ (k + 1 < 2 * n) := by omega
          by_cases hk2' : k + 1 < 3 * n
          · have hiff : j.val < k + 1 - 2 * n ↔ j.val < k - 2 * n := by omega
            simp [cycleConfig, cycleProc, hk0, hk1, hk2, hnot0, hnot1, hk2', hiff]
          · have hsub : k + 1 - 3 * n = 0 := by omega
            have hjl : j.val < k - 2 * n := by omega
            simp [cycleConfig, cycleProc, hk0, hk1, hk2, hnot0, hnot1, hk2', hsub, hjl]
      · -- Round 4: process `k - 3 * n` drops right fork and returns to `flip`
        have hmod : k % n = k - 3 * n := mod_sub_mul_three (by omega) hk
        let i : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
        have hival : i.val = k - 3 * n := hmod
        have hlbl : cycleLabel hn k =
            ⟨i, .access (rightFork i) (mkAccess i .right .dropFirst)⟩ := by
          simp [cycleLabel, hk0, hk1, hk2, i]
        rw [hlbl, closed_step_access_iff]
        have hnot0 : ¬ (k + 1 < n) := by omega
        have hnot1 : ¬ (k + 1 < 2 * n) := by omega
        have hnot2 : ¬ (k + 1 < 3 * n) := by omega
        have hpk : (cycleConfig base k).1.proc i = ⟨.drop, .right⟩ := by
          simp [cycleConfig, cycleProc, hk0, hk1, hk2, hival]
        have hpk1 : (cycleConfig base (k + 1)).1.proc i = ⟨.flip, .right⟩ := by
          have hlt : i.val < k + 1 - 3 * n := by omega
          simp [cycleConfig, cycleProc, hnot0, hnot1, hnot2, hlt]
        have hhk1 : (cycleConfig base (k + 1)).1.heap (rightFork i) = false := by
          have hnotle : ¬ (k + 1 - 3 * n ≤ i.val) := by omega
          simp [cycleConfig, cycleHeap, rightFork, hnot0, hnot1, hnot2, hnotle]
        refine ⟨?_, ?_, ?_, ?_, rfl, fun _ _ => rfl⟩
        · exact ⟨by simp [hpk], by simp [hpk]⟩
        · exact ⟨by simp [hpk], by simp [hpk], by simp [hpk, hpk1], hhk1⟩
        · intro y hy
          have hyne : y.val ≠ k - 3 * n := fun h => hy (Fin.ext (h.trans hival.symm))
          have hiff : k + 1 - 3 * n ≤ y.val ↔ k - 3 * n ≤ y.val := by omega
          simp [cycleConfig, cycleHeap, hk0, hk1, hk2, hnot0, hnot1, hnot2, hiff]
        · intro j hj
          have hjne : j.val ≠ k - 3 * n := fun h => hj (Fin.ext (h.trans hival.symm))
          have hiff : j.val < k + 1 - 3 * n ↔ j.val < k - 3 * n := by omega
          simp [cycleConfig, cycleProc, hk0, hk1, hk2, hnot0, hnot1, hnot2, hiff]

theorem cycle_all_trying (n k : Nat) (i : Fin n) :
    isTrying (cycleProc n k i) := by
  unfold cycleProc
  split_ifs <;> simp [isTrying]

theorem cycle_no_port {n : Nat} (hn : 1 ≤ n) (k : Nat) (i : Fin n) (d : Direction)
    (b : (ports (sig n)).Port i d) :
    cycleLabel hn k ≠ ⟨i, .port d b⟩ := by
  unfold cycleLabel
  split_ifs <;> intro h <;> cases h

/-- Infinite periodic matched-draw round-robin execution. -/
def infCycleConfig {n : Nat} {U : Collection (sig n)} (base : Config U) (k : Nat) : Config U :=
  cycleConfig base (k % (4 * n))

/-- Action sequence of the infinite periodic matched-draw round-robin execution. -/
def infCycleLabel {n : Nat} (hn : 1 ≤ n) (k : Nat) : Label (sig n) :=
  cycleLabel hn (k % (4 * n))

theorem infCycle_step {n : Nat} (hn : 1 ≤ n) {U : Collection (sig n)}
    (base : Config U) (k : Nat) :
    (closed (machine n) U).step (infCycleConfig base k) (infCycleLabel hn k)
      (infCycleConfig base (k + 1)) := by
  have hlt : k % (4 * n) < 4 * n := Nat.mod_lt k (by omega)
  have hstep := cycle_step hn base hlt
  unfold infCycleConfig infCycleLabel
  by_cases hwrap : k % (4 * n) + 1 < 4 * n
  · have hmod : (k + 1) % (4 * n) = k % (4 * n) + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 4 * n), Nat.mod_eq_of_lt hwrap]
    rwa [hmod]
  · have heq : k % (4 * n) + 1 = 4 * n := by omega
    have hmod : (k + 1) % (4 * n) = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 4 * n), heq, Nat.mod_self]
    rw [hmod, ← cycleConfig_end hn base]
    simpa only [heq] using hstep

/-- Every step of the matched-draw livelock execution is supported in `closedProb`. -/
theorem infCycle_supported_by_closedProb {n : Nat} (hn : 1 ≤ n) {U : Collection (sig n)}
    (base : Config U) (k : Nat) :
    (closedProb n U).ordinary.step (infCycleConfig base k) (infCycleLabel hn k)
      (infCycleConfig base (k + 1)) :=
  (closedProb_ordinary_step_iff U _ _ _).mpr (infCycle_step hn base k)

/-- Every philosopher executes `.internal .flip` (hence a controlled step)
infinitely often in the matched-draw round-robin execution. -/
theorem infCycle_visits_all {n : Nat} (hn : 1 ≤ n) (k : Nat) (i : Fin n) :
    ∃ l, k ≤ l ∧ infCycleLabel hn l = ⟨i, .internal .flip⟩ := by
  let l := (k / (4 * n) + 1) * (4 * n) + i.val
  have hkl : k ≤ l := by
    have hdiv := Nat.div_add_mod k (4 * n)
    have hmod := Nat.mod_lt k (by omega : 0 < 4 * n)
    calc
      k = k / (4 * n) * (4 * n) + k % (4 * n) := by
        simpa only [Nat.mul_comm (4 * n) (k / (4 * n))] using hdiv.symm
      _ ≤ l := by
        dsimp only [l]
        rw [Nat.add_mul, one_mul, Nat.add_assoc]
        exact Nat.add_le_add_left (hmod.le.trans (Nat.le_add_right ..)) _
  have hlmod : l % (4 * n) = i.val := by
    dsimp [l]
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : i.val < 4 * n)]
  refine ⟨l, hkl, ?_⟩
  unfold infCycleLabel cycleLabel
  rw [hlmod]
  have hi : i.val < n := i.isLt
  have himod : i.val % n = i.val := Nat.mod_eq_of_lt hi
  simp only [hi, ↓reduceIte]
  have hiEq : (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext himod
  rw [hiEq]

theorem infCycle_no_grant {n : Nat} (hn : 1 ≤ n) (k : Nat) (i : Fin n) :
    infCycleLabel hn k ≠ ⟨i, .port .output .grant⟩ :=
  cycle_no_port hn (k % (4 * n)) i .output .grant

theorem infCycle_all_trying {n : Nat} {U : Collection (sig n)} (base : Config U)
    (k : Nat) (i : Fin n) :
    isTrying ((infCycleConfig base k).1.proc i) :=
  cycle_all_trying n (k % (4 * n)) i

end DistributedAlgorithms.ResourceAllocation.LehmannRabin

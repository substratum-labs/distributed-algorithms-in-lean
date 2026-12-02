import DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement
import Mathlib.Data.Fintype.Card

/-! Lynch, *Distributed Algorithms* (1996), §§12.1 and 12.3, pp. 372–375 and
387–388. Agreement with stopping failures, and a wait-free implementation
using one read-modify-write variable. -/
namespace DistributedAlgorithms.SharedMemory.StoppingRMWAgreement

open IOA

/-- Actions of the `n`-process stopping read-modify-write agreement system
(Lynch, *Distributed Algorithms* (1996), §12.1 and §12.3, pp. 372–375, 387–388). -/
inductive Action (n : Nat) (V : Type) where
  | init (i : Fin n) (v : V)
  | stop (i : Fin n)
  | access (i : Fin n)
  | decide (i : Fin n) (v : V)
  deriving DecidableEq

variable {n : Nat} {V : Type}

/-! ### Signatures (Lynch §12.1, pp. 372–373) -/

/-- The inputs and outputs of the open algorithm. -/
def algorithmRole : Action n V → Role
  | .init .. | .stop .. => .input
  | .access .. => .internal
  | .decide .. => .output

/-- In composition the users supply the init events. Stops remain inputs
from the environment, and access to the cell remains internal. -/
def combinedRole : Action n V → Role
  | .init .. | .decide .. => .output
  | .stop .. => .input
  | .access .. => .internal

/-! ### Independent trace-level specification (Lynch §12.1, pp. 372–375) -/

/-- Port `i` receives an input at trace position `k`. -/
def InitAt (w : Word (Action n V)) (i : Fin n) (k : Nat) : Prop :=
  ∃ v, w.get? k = some (.init i v)

/-- Port `i` outputs a decision at trace position `k`. -/
def DecideAt (w : Word (Action n V)) (i : Fin n) (k : Nat) : Prop :=
  ∃ v, w.get? k = some (.decide i v)

/-- Port `i` stops in `w` if at least one `stop(i)` label occurs in `w`. -/
def Stopped (w : Word (Action n V)) (i : Fin n) : Prop :=
  ∃ k, w.get? k = some (.stop i)

section
open Classical

/-- Distinct ports that receive at least one `stop` label in `w`. -/
noncomputable def stoppedPorts (w : Word (Action n V)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => Stopped w i)

/-- Count of distinct stopped ports in `w`. -/
noncomputable def stoppedCount (w : Word (Action n V)) : Nat :=
  (stoppedPorts w).card

theorem mem_stoppedPorts {w : Word (Action n V)} {i : Fin n} :
    i ∈ stoppedPorts w ↔ Stopped w i := by
  simp [stoppedPorts]

end

theorem stoppedCount_le_n (w : Word (Action n V)) : stoppedCount w ≤ n := by
  calc stoppedCount w
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

theorem stoppedCount_eq_zero_iff (w : Word (Action n V)) :
    stoppedCount w = 0 ↔ ∀ i, ¬ Stopped w i := by
  constructor
  · intro h0 i hi
    have hpos : 0 < stoppedCount w :=
      Finset.card_pos.mpr ⟨i, mem_stoppedPorts.mpr hi⟩
    omega
  · intro hnone
    have hemp : stoppedPorts w = ∅ := by
      ext i
      simp [mem_stoppedPorts, hnone i]
    simp [stoppedCount, hemp]

theorem stoppedCount_le_zero_iff (w : Word (Action n V)) :
    stoppedCount w ≤ 0 ↔ ∀ i, ¬ Stopped w i := by
  rw [Nat.le_zero, stoppedCount_eq_zero_iff]

/-- User-side well-formedness (Lynch §12.1, p. 372): at most one `init` event
occurs on each port, covering all collections of users respecting this port
assumption. -/
def UserWellFormed (w : Word (Action n V)) : Prop :=
  ∀ {k m : Nat} {i : Fin n} {u v : V},
    w.get? k = some (.init i u) → w.get? m = some (.init i v) → k = m

/-- Every port receives an input in `w`. -/
def AllInit (w : Word (Action n V)) : Prop :=
  ∀ i : Fin n, ∃ k, InitAt w i k

/-- Trace-level safety for stopping agreement (Lynch §12.1, p. 373), expressed
solely in terms of observable labels and trace positions:
- `preceding_init`: every `decide(i, v)` is preceded by an `init(i, u)`.
- `unique_decide`: at most one `decide` occurrence per port `i`.
- `agreement`: all decisions across all positions agree on the same value.
- `validity`: if all received inputs equal `v₀` (even with partial inputs),
  then every decision equals `v₀`. -/
structure TraceSafety (w : Word (Action n V)) : Prop where
  preceding_init : ∀ {k i v}, w.get? k = some (.decide i v) →
    ∃ m < k, ∃ u, w.get? m = some (.init i u)
  unique_decide : ∀ {k m i u v},
    w.get? k = some (.decide i u) → w.get? m = some (.decide i v) → k = m
  agreement : ∀ {k m i j u v},
    w.get? k = some (.decide i u) → w.get? m = some (.decide j v) → u = v
  validity : ∀ {v₀ : V},
    (∀ {m j u}, w.get? m = some (.init j u) → u = v₀) →
    ∀ {k i v}, w.get? k = some (.decide i v) → v = v₀

/-- Strong validity on a trace: every decided value was received as some port's
preceding input. -/
def TraceStrongValidity (w : Word (Action n V)) : Prop :=
  ∀ {k i v}, w.get? k = some (.decide i v) → ∃ m < k, ∃ j, w.get? m = some (.init j v)

theorem TraceStrongValidity.to_validity {w : Word (Action n V)}
    (sv : TraceStrongValidity w) {v₀ : V}
    (allEq : ∀ {m j u}, w.get? m = some (.init j u) → u = v₀)
    {k i v} (hd : w.get? k = some (.decide i v)) : v = v₀ := by
  obtain ⟨m, _, j, hi⟩ := sv hd
  exact allEq hi

/-- `f`-failure termination (Lynch §12.1, p. 373): if every port receives an
input and at most `f` distinct ports stop, then every surviving port decides. -/
def FFailureTermination (f : Nat) (w : Word (Action n V)) : Prop :=
  AllInit w → stoppedCount w ≤ f → ∀ i : Fin n, ¬ Stopped w i → ∃ k, DecideAt w i k

/-- Wait-free termination (Lynch §12.1, p. 374): if every port receives an
input, then every surviving port decides, with no bound on the number of
stopped ports. -/
def WaitFreeTermination (w : Word (Action n V)) : Prop :=
  AllInit w → ∀ i : Fin n, ¬ Stopped w i → ∃ k, DecideAt w i k

/-- Failure-free termination (the `f = 0` endpoint): if every port receives an
input and no port stops, then every port decides. -/
def FailureFreeTermination (w : Word (Action n V)) : Prop :=
  AllInit w → (∀ i : Fin n, ¬ Stopped w i) → ∀ i : Fin n, ∃ k, DecideAt w i k

/-- Stronger per-port progress satisfied by the RMW algorithm itself: any
surviving port that receives an input decides, even if peer inputs never
arrive. This is strictly stronger than `WaitFreeTermination` in general; we do
not claim the converse of Lynch Exercise 12.1. -/
def PerPortProgress (w : Word (Action n V)) : Prop :=
  ∀ i : Fin n, (∃ k, InitAt w i k) → ¬ Stopped w i → ∃ m, DecideAt w i m

theorem fFailureTermination_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    {w : Word (Action n V)} :
    FFailureTermination f₂ w → FFailureTermination f₁ w :=
  fun h hall hcnt => h hall (Nat.le_trans hcnt hle)

theorem waitFree_implies_fFailure (f : Nat) {w : Word (Action n V)} :
    WaitFreeTermination w → FFailureTermination f w :=
  fun h hall _ => h hall

/-- The `f = n` endpoint: `n`-failure termination is equivalent to wait-free
termination because at most `n` distinct ports exist. -/
theorem nFailure_iff_waitFree {w : Word (Action n V)} :
    FFailureTermination n w ↔ WaitFreeTermination w := by
  constructor
  · intro h hall
    exact h hall (stoppedCount_le_n w)
  · exact waitFree_implies_fFailure n

/-- The `f = 0` endpoint: `0`-failure termination is equivalent to failure-free
termination. -/
theorem zeroFailure_iff_failureFree {w : Word (Action n V)} :
    FFailureTermination 0 w ↔ FailureFreeTermination w := by
  constructor
  · intro h hall hnone i
    exact h hall ((stoppedCount_le_zero_iff w).mpr hnone) i (hnone i)
  · intro h hall hcnt i _
    exact h hall ((stoppedCount_le_zero_iff w).mp hcnt) i

/-- Per-port progress implies wait-free termination (one direction only; cf.
Lynch Exercise 12.1). -/
theorem perPortProgress_implies_waitFree {w : Word (Action n V)} :
    PerPortProgress w → WaitFreeTermination w :=
  fun h hall i alive => h i (hall i) alive

/-- Lynch, Lemma 12.1. Any failure budget inherits wait-free termination.
Termination under any budget in turn implies failure-free termination. -/
theorem lemma_12_1 (f : Nat) (w : Word (Action n V)) :
    (WaitFreeTermination w → FFailureTermination f w) ∧
    (FFailureTermination f w → FailureFreeTermination w) :=
  ⟨waitFree_implies_fFailure f, fun h =>
    zeroFailure_iff_failureFree.mp (fFailureTermination_mono (Nat.zero_le f) h)⟩

/-! ### Stopping RMW agreement automaton (Lynch §12.3, pp. 387–388) -/

/-- State of the stopping RMW agreement automaton: Chapter 9's shared RMW cell
and local process records (`AtomicFirstAgreement.State`) paired with a
per-process stopping flag. -/
structure State (n : Nat) (V : Type) where
  base : AtomicFirstAgreement.State n V
  stopped : Fin n → Bool

/-- Initial state: Chapter 9's initial RMW state with no stopped ports. -/
def start : State n V :=
  ⟨ReadModifyWriteAgreement.start, fun _ => false⟩

/-- A `stop(i)` step sets port `i`'s stopping flag and preserves the entire
shared-memory and local base state (in particular, it cannot erase the
published RMW cell). -/
def stopProc (s : State n V) (i : Fin n) : State n V :=
  { s with stopped := Function.update s.stopped i true }

/-- Receiving `init(i, v)`: if port `i` is already stopped, it is an enabled
no-op; otherwise it delegates to `AtomicFirstAgreement.receive`. -/
def receive (s : State n V) (i : Fin n) (v : V) : State n V :=
  if s.stopped i then s
  else { s with base := AtomicFirstAgreement.receive s.base i v }

/-- Transition relation of the stopping RMW agreement automaton (Lynch §12.3,
pp. 387–388). `access(i)` uses `ReadModifyWriteAgreement.Access` directly
(one RMW returning the prior value and preserving all peers) guarded by
`s.stopped i = false`. -/
def Step (s : State n V) : Action n V → State n V → Prop
  | .init i v, t => t = receive s i v
  | .stop i, t => t = stopProc s i
  | .access i, t =>
      s.stopped i = false ∧ ReadModifyWriteAgreement.Access s.base i t.base ∧
      t.stopped = s.stopped
  | .decide i v, t =>
      s.stopped i = false ∧ (s.base.proc i).phase = .decide ∧
      (s.base.proc i).output = some v ∧
      t = { s with base := AtomicFirstAgreement.finish s.base i }

/-- Equivalence of the guarded `access` step with `AtomicFirstAgreement.access`
via `ReadModifyWriteAgreement.access_iff`. -/
theorem step_access_iff {s t : State n V} {i : Fin n} :
    Step s (.access i) t ↔
      s.stopped i = false ∧ (s.base.proc i).phase = .access ∧
      t = { s with base := AtomicFirstAgreement.access s.base i } := by
  constructor
  · rintro ⟨live, acc, hst⟩
    obtain ⟨ready, hbase⟩ := (ReadModifyWriteAgreement.access_iff s.base t.base i).mp acc
    refine ⟨live, ready, ?_⟩
    cases t
    exact congrArg₂ State.mk hbase hst
  · rintro ⟨live, ready, rfl⟩
    exact ⟨live, (ReadModifyWriteAgreement.access_iff s.base _ i).mpr ⟨ready, rfl⟩, rfl⟩

/-- `stop(i)` preserves the shared RMW cell. -/
theorem stop_preserves_cell (s : State n V) (i : Fin n) :
    (stopProc s i).base.x = s.base.x := rfl

/-- No transition can erase or overwrite an already-published RMW cell value. -/
theorem cell_stable_step {s t : State n V} {a : Action n V} {d : V}
    (st : Step s a t) (hx : s.base.x = some d) : t.base.x = some d := by
  cases a with
  | init i v =>
    rcases st with rfl
    by_cases hst : s.stopped i = true <;> simp [receive, hst, AtomicFirstAgreement.receive, hx]
  | stop i =>
    rcases st with rfl
    exact hx
  | access i =>
    obtain ⟨_, _, rfl⟩ := step_access_iff.mp st
    change (s.base.x <|> (s.base.proc i).input) = some d
    rw [hx]
    rfl
  | decide i v =>
    obtain ⟨_, _, _, rfl⟩ := st
    exact hx

/-- The stopping RMW agreement I/O automaton (Lynch §12.3, pp. 387–388). -/
def system : Automaton (State n V) (Action n V) where
  initial s := s = start
  role := algorithmRole
  step := Step
  initialized := ⟨start, rfl⟩
  step_labeled := by
    intro s a t _ e
    cases a <;> cases e
  input_enabled := by
    intro s a h
    cases a with
    | init i v => exact ⟨receive s i v, rfl⟩
    | stop i => exact ⟨stopProc s i, rfl⟩
    | access _ => cases h
    | decide _ _ => cases h

/-- Process ownership of locally controlled actions (`access` and `decide`). -/
def owner : Action n V → Option (Fin n)
  | .init .. | .stop .. => none
  | .access i | .decide i _ => some i

/-- Task partition with one task per process `i : Fin n`, containing `access(i)`
and `decide(i, v)`. -/
def tasks : TaskPartition (system (n := n) (V := V)) where
  Task := Fin n
  member i a := owner a = some i
  nonempty i := ⟨.access i, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, system, algorithmRole, owner]
  disjoint h g := Option.some.inj (h.symm.trans g)

/-! ### Generic event-level path properties (independent of algorithm state) -/

abbrev Run (n : Nat) (V : Type) := Path (State n V) (Action n V)

/-- Action `a` occurs at event index `k` of path `r`. -/
def Event (r : Run n V) (k : Nat) (a : Action n V) : Prop :=
  ∃ t, r.events.get? k = some (a, t)

/-- Action `a` occurs strictly before event index `k` of path `r`. -/
def Before (r : Run n V) (k : Nat) (a : Action n V) : Prop :=
  ∃ j < k, Event r j a

def PathInitAt (r : Run n V) (i : Fin n) (k : Nat) : Prop :=
  ∃ v, Event r k (.init i v)

def PathStopped (r : Run n V) (i : Fin n) : Prop :=
  ∃ k, Event r k (.stop i)

structure PathSafety (r : Run n V) : Prop where
  preceding_init : ∀ {k i v}, Event r k (.decide i v) →
    ∃ m < k, ∃ u, Event r m (.init i u)
  unique_decide : ∀ {k m i u v},
    Event r k (.decide i u) → Event r m (.decide i v) → k = m
  agreement : ∀ {k m i j u v},
    Event r k (.decide i u) → Event r m (.decide j v) → u = v
  validity : ∀ {v₀ : V},
    (∀ {m j u}, Event r m (.init j u) → u = v₀) →
    ∀ {k i v}, Event r k (.decide i v) → v = v₀

def PathStrongValidity (r : Run n V) : Prop :=
  ∀ {k i v}, Event r k (.decide i v) → ∃ m < k, ∃ j, Event r m (.init j v)

/-! ### Path invariants, safety, and liveness (Lynch §12.3, Theorem 12.9) -/

private theorem stateAt_zero_eq {r : Run n V} (run : r.IsExecution system) :
    r.stateAt 0 = start := by
  exact run.1

private theorem stateAt_succ_some (r : Run n V) {k : Nat} {a : Action n V} {t : State n V}
    (he : r.events.get? k = some (a, t)) : r.stateAt (k + 1) = t := by
  simp [Path.stateAt, he]

private theorem stateAt_succ_none (r : Run n V) {k : Nat}
    (he : r.events.get? k = none) : r.stateAt (k + 1) = r.stateAt k := by
  simp [Path.stateAt, he]

private theorem propagate {P : State n V → Prop} {r : Run n V}
    (legal : r.Legal system)
    (pres : ∀ {s a t}, Step s a t → P s → P t)
    {k m : Nat} (le : k ≤ m) (hk : P (r.stateAt k)) : P (r.stateAt m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc]
    cases he : r.events.get? (k + d) with
    | none =>
      rw [stateAt_succ_none r he]
      exact ih
    | some p =>
      rcases p with ⟨a, t⟩
      rw [stateAt_succ_some r he]
      exact pres (legal (k + d) a t he) ih

private theorem cell_stable {r : Run n V} (legal : r.Legal system) {k m : Nat} {d : V}
    (le : k ≤ m) (hx : (r.stateAt k).base.x = some d) : (r.stateAt m).base.x = some d :=
  propagate (P := fun s => s.base.x = some d) legal (fun st => cell_stable_step st) le hx

private theorem before_mono {r : Run n V} {k m : Nat} {a : Action n V}
    (le : k ≤ m) : Before r k a → Before r m a :=
  fun ⟨j, hj, e⟩ => ⟨j, Nat.lt_of_lt_of_le hj le, e⟩

private theorem before_succ_iff {r : Run n V} {k : Nat} {a : Action n V} :
    Before r (k + 1) a ↔ Before r k a ∨ Event r k a := by
  constructor
  · rintro ⟨j, hj, e⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact Or.inl ⟨j, hlt, e⟩
    · exact Or.inr e
  · rintro (⟨j, hj, e⟩ | e)
    · exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
    · exact ⟨k, Nat.lt_succ_self k, e⟩

private theorem event_unique_action {r : Run n V} {k : Nat} {a b : Action n V}
    {t : State n V} (he : r.events.get? k = some (a, t)) (hb : Event r k b) : b = a := by
  obtain ⟨t', he'⟩ := hb
  rw [he] at he'
  exact (Prod.mk.inj (Option.some.inj he'.symm)).1

private theorem before_succ_of_ne {r : Run n V} {k : Nat} {a b : Action n V}
    {t : State n V} (he : r.events.get? k = some (a, t)) (hne : b ≠ a) :
    Before r (k + 1) b ↔ Before r k b := by
  rw [before_succ_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact (hne (event_unique_action he h)).elim
  · exact Or.inl

private theorem before_succ_of_none {r : Run n V} {k : Nat} {b : Action n V}
    (he : r.events.get? k = none) :
    Before r (k + 1) b ↔ Before r k b := by
  rw [before_succ_iff]
  constructor
  · rintro (h | ⟨t, ht⟩)
    · exact h
    · rw [he] at ht; cases ht
  · exact Or.inl

/-- Prefix evidence for one process record relative to the published RMW cell. -/
private inductive LocalHistory (past : Action n V → Prop) (i : Fin n) (x : Option V) :
    AtomicFirstAgreement.Local V → Prop where
  | idle : LocalHistory past i x ⟨.idle, none, none⟩
  | access {v} : past (.init i v) → LocalHistory past i x ⟨.access, some v, none⟩
  | decide {v d} : past (.init i v) → x = some d →
      LocalHistory past i x ⟨.decide, some v, some d⟩
  | done {v d} : past (.init i v) → x = some d → past (.decide i d) →
      LocalHistory past i x ⟨.done, some v, some d⟩

private theorem LocalHistory.mono {p₁ p₂ : Action n V → Prop} {i : Fin n}
    {x₁ x₂ : Option V} {l : AtomicFirstAgreement.Local V}
    (hp : ∀ a, p₁ a → p₂ a) (hx : ∀ d, x₁ = some d → x₂ = some d)
    (h : LocalHistory p₁ i x₁ l) : LocalHistory p₂ i x₂ l := by
  cases h with
  | idle => exact .idle
  | access hi => exact .access (hp _ hi)
  | decide hi hcell => exact .decide (hp _ hi) (hx _ hcell)
  | done hi hcell hd => exact .done (hp _ hi) (hx _ hcell) (hp _ hd)

private structure History (past : Action n V → Prop) (s : State n V) : Prop where
  cell : ∀ {d}, s.base.x = some d → ∃ j, past (.init j d)
  locals : ∀ i, LocalHistory past i s.base.x (s.base.proc i)
  stopped : ∀ i, s.stopped i = true ↔ past (.stop i)

/-- Inductive invariant persisting first-writer provenance, local output
agreement with the stable RMW cell, and exact `stopped`-flag correspondence. -/
private theorem history {r : Run n V} (run : r.IsExecution system) (k : Nat) :
    History (Before r k) (r.stateAt k) := by
  induction k with
  | zero =>
    have h0 : r.stateAt 0 = start := stateAt_zero_eq run
    refine ⟨?_, ?_, ?_⟩
    · intro d hx
      rw [h0] at hx
      cases hx
    · intro i
      rw [h0]
      exact .idle
    · intro i
      rw [h0]
      constructor
      · intro h; cases h
      · rintro ⟨j, hj, _⟩; cases hj
  | succ k ih =>
    cases he : r.events.get? k with
    | none =>
      have hst : r.stateAt (k + 1) = r.stateAt k := stateAt_succ_none r he
      refine ⟨?_, ?_, ?_⟩
      · intro d hx
        rw [hst] at hx
        obtain ⟨j, hj⟩ := ih.cell hx
        exact ⟨j, before_mono (Nat.le_succ k) hj⟩
      · intro i
        rw [hst]
        exact (ih.locals i).mono (fun _ => before_mono (Nat.le_succ k)) (fun _ h => h)
      · intro i
        rw [hst, before_succ_of_none he]
        exact ih.stopped i
    | some p =>
      rcases p with ⟨a, t⟩
      have hpost : r.stateAt (k + 1) = t := stateAt_succ_some r he
      have step : Step (r.stateAt k) a t := run.2 k a t he
      have hmono : ∀ b, Before r k b → Before r (k + 1) b := fun _ => before_mono (Nat.le_succ k)
      cases a with
      | init j v =>
        rcases step with rfl
        rw [hpost]
        by_cases hstop : (r.stateAt k).stopped j = true
        · have hrec : receive (r.stateAt k) j v = r.stateAt k := by simp [receive, hstop]
          rw [hrec]
          refine ⟨?_, ?_, ?_⟩
          · intro d hx
            obtain ⟨p, hp⟩ := ih.cell hx
            exact ⟨p, hmono _ hp⟩
          · intro i
            exact (ih.locals i).mono hmono (fun _ h => h)
          · intro i
            rw [before_succ_of_ne he (by intro h; cases h)]
            exact ih.stopped i
        · have hrec : receive (r.stateAt k) j v =
              { r.stateAt k with base := AtomicFirstAgreement.receive (r.stateAt k).base j v } := by
            simp [receive, hstop]
          rw [hrec]
          refine ⟨?_, ?_, ?_⟩
          · intro d hx
            obtain ⟨p, hp⟩ := ih.cell hx
            exact ⟨p, hmono _ hp⟩
          · intro i
            by_cases eq : i = j
            · subst eq
              have hinit : Before r (k + 1) (.init i v) :=
                before_succ_iff.mpr (Or.inr ⟨_, he⟩)
              have loc := ih.locals i
              generalize hl : (r.stateAt k).base.proc i = l at loc
              cases loc with
              | idle =>
                simpa only [AtomicFirstAgreement.receive, Function.update_self, hl,
                  AtomicFirstAgreement.nextPhase] using LocalHistory.access hinit
              | access _ =>
                simpa only [AtomicFirstAgreement.receive, Function.update_self, hl,
                  AtomicFirstAgreement.nextPhase] using LocalHistory.access hinit
              | decide _ hx =>
                simpa only [AtomicFirstAgreement.receive, Function.update_self, hl,
                  AtomicFirstAgreement.nextPhase] using LocalHistory.decide hinit hx
              | done _ hx hd =>
                simpa only [AtomicFirstAgreement.receive, Function.update_self, hl,
                  AtomicFirstAgreement.nextPhase] using
                  LocalHistory.done hinit hx (hmono _ hd)
            · simpa only [AtomicFirstAgreement.receive, Function.update_of_ne eq] using
                (ih.locals i).mono hmono (fun _ h => h)
          · intro i
            rw [before_succ_of_ne he (by intro h; cases h)]
            exact ih.stopped i
      | stop j =>
        rcases step with rfl
        rw [hpost]
        refine ⟨?_, ?_, ?_⟩
        · intro d hx
          obtain ⟨p, hp⟩ := ih.cell hx
          exact ⟨p, hmono _ hp⟩
        · intro i
          exact (ih.locals i).mono hmono (fun _ h => h)
        · intro i
          by_cases eq : i = j
          · subst eq
            simp only [stopProc, Function.update_self, true_iff]
            exact before_succ_iff.mpr (Or.inr ⟨_, he⟩)
          · simp only [stopProc, Function.update_of_ne eq]
            rw [before_succ_of_ne he (fun h => eq (by cases h; rfl))]
            exact ih.stopped i
      | access j =>
        obtain ⟨_, hready, rfl⟩ := step_access_iff.mp step
        rw [hpost]
        have locj := ih.locals j
        generalize hlj : (r.stateAt k).base.proc j = lj at locj hready
        cases locj with
        | idle | decide | done => cases hready
        | @access v hv =>
          have hcell_mono : ∀ d, (r.stateAt k).base.x = some d →
              (AtomicFirstAgreement.access (r.stateAt k).base j).x = some d :=
            fun d hx => cell_stable_step step hx
          cases hx : (r.stateAt k).base.x with
          | none =>
            have hnewx : (AtomicFirstAgreement.access (r.stateAt k).base j).x = some v := by
              change ((r.stateAt k).base.x <|> ((r.stateAt k).base.proc j).input) = some v
              rw [hx, hlj]
              rfl
            refine ⟨?_, ?_, ?_⟩
            · intro d hd
              rw [hnewx] at hd
              cases hd
              exact ⟨j, hmono _ hv⟩
            · intro i
              by_cases eq : i = j
              · subst eq
                have hproc : (AtomicFirstAgreement.access (r.stateAt k).base i).proc i =
                    ⟨.decide, some v, some v⟩ := by
                  simp only [AtomicFirstAgreement.access, Function.update_self, hlj, hx]
                  rfl
                rw [hproc]
                exact LocalHistory.decide (hmono _ hv) hnewx
              · simpa only [AtomicFirstAgreement.access, Function.update_of_ne eq] using
                  (ih.locals i).mono hmono hcell_mono
            · intro i
              rw [before_succ_of_ne he (by intro h; cases h)]
              exact ih.stopped i
          | some d0 =>
            have hnewx : (AtomicFirstAgreement.access (r.stateAt k).base j).x = some d0 := by
              change ((r.stateAt k).base.x <|> ((r.stateAt k).base.proc j).input) = some d0
              rw [hx]
              rfl
            refine ⟨?_, ?_, ?_⟩
            · intro d hd
              rw [hnewx] at hd
              cases hd
              obtain ⟨p, hp⟩ := ih.cell hx
              exact ⟨p, hmono _ hp⟩
            · intro i
              by_cases eq : i = j
              · subst eq
                have hproc : (AtomicFirstAgreement.access (r.stateAt k).base i).proc i =
                    ⟨.decide, some v, some d0⟩ := by
                  simp only [AtomicFirstAgreement.access, Function.update_self, hlj, hx]
                  rfl
                rw [hproc]
                exact LocalHistory.decide (hmono _ hv) hnewx
              · simpa only [AtomicFirstAgreement.access, Function.update_of_ne eq] using
                  (ih.locals i).mono hmono hcell_mono
            · intro i
              rw [before_succ_of_ne he (by intro h; cases h)]
              exact ih.stopped i
      | decide j v =>
        obtain ⟨_, hready, hout, rfl⟩ := step
        rw [hpost]
        have locj := ih.locals j
        generalize hlj : (r.stateAt k).base.proc j = lj at locj hready hout
        cases locj with
        | idle | access | done => cases hready
        | @decide u d hu hx =>
          have hdv : d = v := Option.some.inj hout
          subst hdv
          refine ⟨?_, ?_, ?_⟩
          · intro w hw
            obtain ⟨p, hp⟩ := ih.cell hw
            exact ⟨p, hmono _ hp⟩
          · intro i
            by_cases eq : i = j
            · subst eq
              have hproc : (AtomicFirstAgreement.finish (r.stateAt k).base i).proc i =
                  ⟨.done, some u, some d⟩ := by
                simp only [AtomicFirstAgreement.finish, Function.update_self, hlj]
              rw [hproc]
              exact LocalHistory.done (hmono _ hu) hx (before_succ_iff.mpr (Or.inr ⟨_, he⟩))
            · simpa only [AtomicFirstAgreement.finish, Function.update_of_ne eq] using
                (ih.locals i).mono hmono (fun _ h => h)
          · intro i
            rw [before_succ_of_ne he (by intro h; cases h)]
            exact ih.stopped i

/-- Exact correspondence between the `stopped` flag at state `k` and a prior
`stop` event before index `k`. -/
theorem stopped_flag_iff_before {r : Run n V} (run : r.IsExecution system)
    (k : Nat) (i : Fin n) :
    (r.stateAt k).stopped i = true ↔ Before r k (.stop i) :=
  (history run k).stopped i

private theorem not_stopped_at {r : Run n V} (run : r.IsExecution system)
    {i : Fin n} (alive : ¬ PathStopped r i) (k : Nat) :
    (r.stateAt k).stopped i = false := by
  cases h : (r.stateAt k).stopped i with
  | false => rfl
  | true =>
    obtain ⟨j, _, he⟩ := (stopped_flag_iff_before run k i).mp h
    exact (alive ⟨j, he⟩).elim

/-- Facts holding at any `decide(i, v)` event: port `i` had a prior `init`,
the stable RMW cell already holds `some v`, `i` transitions from `.decide` to
`.done`, and `v` was some process's prior input. -/
private theorem decision_facts {r : Run n V} (run : r.IsExecution system)
    {k : Nat} {i : Fin n} {v : V} (e : Event r k (.decide i v)) :
    (∃ u, Before r k (.init i u)) ∧
    (r.stateAt k).base.x = some v ∧
    ((r.stateAt k).base.proc i).phase = .decide ∧
    ((r.stateAt (k + 1)).base.proc i).phase = .done ∧
    (∃ p, Before r k (.init p v)) := by
  obtain ⟨t, he⟩ := e
  have st : Step (r.stateAt k) (.decide i v) t := run.2 k (.decide i v) t he
  obtain ⟨_, hready, hout, rfl⟩ := st
  have hdone : ((r.stateAt (k + 1)).base.proc i).phase = .done := by
    rw [stateAt_succ_some r he]
    simp only [AtomicFirstAgreement.finish, Function.update_self]
  have loc := (history run k).locals i
  generalize hl : (r.stateAt k).base.proc i = l at loc hready hout
  cases loc with
  | idle | access | done => cases hready
  | @decide u d hu hx =>
    have hdv : d = v := Option.some.inj hout
    subst hdv
    exact ⟨⟨u, hu⟩, hx, rfl, hdone, (history run k).cell hx⟩

/-- Every decision value matches the published RMW cell at that step. -/
theorem decision_matches_cell {r : Run n V} (run : r.IsExecution system)
    {k : Nat} {i : Fin n} {v : V} (e : Event r k (.decide i v)) :
    (r.stateAt k).base.x = some v :=
  (decision_facts run e).2.1

private theorem step_level {s t : State n V} {a : Action n V}
    (st : Step s a t) (i : Fin n) :
    AtomicFirstAgreement.level (s.base.proc i).phase ≤
      AtomicFirstAgreement.level (t.base.proc i).phase ∧
    (owner a = some i →
      AtomicFirstAgreement.level (s.base.proc i).phase <
        AtomicFirstAgreement.level (t.base.proc i).phase) := by
  cases a with
  | init j v =>
    rcases st with rfl
    by_cases hstop : s.stopped j = true
    · simp [receive, hstop, owner]
    · by_cases eq : i = j
      · subst eq
        cases hp : (s.base.proc i).phase <;>
          simp [receive, hstop, AtomicFirstAgreement.receive, hp,
            AtomicFirstAgreement.nextPhase, AtomicFirstAgreement.level, owner]
      · simp [receive, hstop, AtomicFirstAgreement.receive, Function.update_of_ne eq, owner]
  | stop j =>
    rcases st with rfl
    simp [stopProc, owner]
  | access j =>
    obtain ⟨_, hready, rfl⟩ := step_access_iff.mp st
    by_cases eq : i = j
    · subst eq
      simp [AtomicFirstAgreement.access, hready, AtomicFirstAgreement.level, owner]
    · simp [AtomicFirstAgreement.access, Function.update_of_ne eq, owner, Ne.symm eq]
  | decide j v =>
    obtain ⟨_, hready, _, rfl⟩ := st
    by_cases eq : i = j
    · subst eq
      simp [AtomicFirstAgreement.finish, hready, AtomicFirstAgreement.level, owner]
    · simp [AtomicFirstAgreement.finish, Function.update_of_ne eq, owner, Ne.symm eq]

private theorem level_mono {r : Run n V} (legal : r.Legal system) (i : Fin n)
    {k m : Nat} (le : k ≤ m) :
    AtomicFirstAgreement.level ((r.stateAt k).base.proc i).phase ≤
      AtomicFirstAgreement.level ((r.stateAt m).base.proc i).phase :=
  propagate
    (P := fun s =>
      AtomicFirstAgreement.level ((r.stateAt k).base.proc i).phase ≤
        AtomicFirstAgreement.level (s.base.proc i).phase)
    legal (fun st old => Nat.le_trans old (step_level st i).1) le (Nat.le_refl _)

theorem path_agreement {r : Run n V} (run : r.IsExecution system)
    {k m : Nat} {i j : Fin n} {u v : V}
    (left : Event r k (.decide i u)) (right : Event r m (.decide j v)) : u = v := by
  have hx := decision_matches_cell run left
  have hy := decision_matches_cell run right
  rcases Nat.le_total k m with le | le
  · have hEq := cell_stable run.2 le hx
    rw [hy] at hEq
    exact Option.some.inj hEq.symm
  · have hEq := cell_stable run.2 le hy
    rw [hx] at hEq
    exact Option.some.inj hEq

theorem path_decision_unique {r : Run n V} (run : r.IsExecution system)
    {k m : Nat} {i : Fin n} {u v : V}
    (left : Event r k (.decide i u)) (right : Event r m (.decide i v)) : k = m := by
  have impossible {a b : Nat} {w z : V}
      (earlier : Event r a (.decide i w)) (later : Event r b (.decide i z))
      (lt : a < b) : False := by
    have bound := level_mono run.2 i lt
    rw [(decision_facts run earlier).2.2.2.1, (decision_facts run later).2.2.1] at bound
    exact (by decide : ¬ 3 ≤ 2) bound
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (impossible right left))
    (Nat.le_of_not_gt (impossible left right))

theorem path_strong_validity {r : Run n V} (run : r.IsExecution system) :
    PathStrongValidity r := by
  intro k i v hd
  obtain ⟨p, m, lt, hi⟩ := (decision_facts run hd).2.2.2.2
  exact ⟨m, lt, p, hi⟩

/-- Safety on every initialized legal execution (and therefore under
`PathUserWellFormed` for any collection of well-formed users). -/
theorem path_safety {r : Run n V} (run : r.IsExecution system) : PathSafety r where
  preceding_init {k i v} hd := by
    obtain ⟨u, m, lt, hi⟩ := (decision_facts run hd).1
    exact ⟨m, lt, u, hi⟩
  unique_decide := path_decision_unique run
  agreement := path_agreement run
  validity {v₀} allEq {k i v} hd := by
    obtain ⟨m, _, j, hi⟩ := path_strong_validity run hd
    exact allEq hi

private theorem enabled_pending {r : Run n V} (run : r.IsExecution system)
    {k : Nat} {i : Fin n} (live : (r.stateAt k).stopped i = false)
    (positive : 0 < AtomicFirstAgreement.level ((r.stateAt k).base.proc i).phase)
    (pending : AtomicFirstAgreement.level ((r.stateAt k).base.proc i).phase < 3) :
    tasks.Enabled i (r.stateAt k) := by
  have loc := (history run k).locals i
  generalize hl : (r.stateAt k).base.proc i = l at loc positive pending
  cases loc with
  | idle => exact False.elim ((Nat.lt_irrefl 0) positive)
  | done => exact False.elim ((Nat.lt_irrefl 3) pending)
  | access =>
    exact ⟨.access i,
      { r.stateAt k with base := AtomicFirstAgreement.access (r.stateAt k).base i },
      rfl, step_access_iff.mpr ⟨live, by rw [hl], rfl⟩⟩
  | @decide _ d _ _ =>
    exact ⟨.decide i d,
      { r.stateAt k with base := AtomicFirstAgreement.finish (r.stateAt k).base i },
      rfl, ⟨live, by rw [hl], by rw [hl], rfl⟩⟩

/-- On a fair execution, once a surviving port becomes active (`level > 0`), it
reaches `.done` in finitely many steps. -/
theorem fair_reaches_done {r : Run n V} (fair : r.IsFairExecution tasks)
    {k : Nat} {i : Fin n} (alive : ¬ PathStopped r i)
    (active : 0 < AtomicFirstAgreement.level ((r.stateAt k).base.proc i).phase) :
    ∃ m ≥ k, ((r.stateAt m).base.proc i).phase = .done := by
  classical
  let reached (b : Nat) :=
    ∃ m ≥ k, AtomicFirstAgreement.level ((r.stateAt m).base.proc i).phase = b
  have bound (m : Nat) :
      AtomicFirstAgreement.level ((r.stateAt m).base.proc i).phase ≤ 3 := by
    cases ((r.stateAt m).base.proc i).phase <;> decide
  have initial : reached (AtomicFirstAgreement.level ((r.stateAt k).base.proc i).phase) :=
    ⟨k, le_rfl, rfl⟩
  obtain ⟨m, km, hm⟩ := Nat.findGreatest_spec (P := reached) (bound k) initial
  have steady (j : Nat) (mj : m ≤ j) :
      AtomicFirstAgreement.level ((r.stateAt j).base.proc i).phase =
        AtomicFirstAgreement.level ((r.stateAt m).base.proc i).phase := by
    apply Nat.le_antisymm _ (level_mono fair.1.2 i mj)
    rw [hm]
    exact Nat.le_findGreatest (P := reached) (bound j) ⟨j, km.trans mj, rfl⟩
  refine ⟨m, km, ?_⟩
  by_contra unfinished
  have pos := Nat.lt_of_lt_of_le active (level_mono fair.1.2 i km)
  have pending : AtomicFirstAgreement.level ((r.stateAt m).base.proc i).phase < 3 := by
    cases h : ((r.stateAt m).base.proc i).phase <;> first | exact (unfinished h).elim | decide
  rcases fair.2 i with acts | disabled
  · obtain ⟨j, mj, a, t, he, member⟩ := acts m
    have strict := (step_level (fair.1.2 j a t he) i).2 member
    have post : r.stateAt (j + 1) = t := stateAt_succ_some r he
    rw [← post, steady j mj, steady (j + 1) (Nat.le_succ_of_le mj)] at strict
    exact Nat.lt_irrefl _ strict
  · obtain ⟨j, mj, off⟩ := disabled m
    exact off (enabled_pending fair.1 (not_stopped_at fair.1 alive j)
      (by rwa [steady j mj]) (by rwa [steady j mj]))

/-- Per-port progress on fair executions: an `init` at a surviving port `i`
guarantees a `decide` at port `i`, even if peer inputs never arrive. -/
theorem input_has_decision {r : Run n V} (fair : r.IsFairExecution tasks)
    {k : Nat} {i : Fin n} {v : V}
    (e : Event r k (.init i v)) (alive : ¬ PathStopped r i) :
    ∃ m d, Event r m (.decide i d) := by
  obtain ⟨t, he⟩ := e
  have st : Step (r.stateAt k) (.init i v) t := fair.1.2 k (.init i v) t he
  have hlive : (r.stateAt k).stopped i = false := not_stopped_at fair.1 alive k
  have hpost : r.stateAt (k + 1) = receive (r.stateAt k) i v := by
    rw [stateAt_succ_some r he]
    exact st
  have active : 0 < AtomicFirstAgreement.level (((r.stateAt (k + 1)).base.proc i).phase) := by
    rw [hpost]
    simp [receive, hlive, AtomicFirstAgreement.receive]
    cases ((r.stateAt k).base.proc i).phase <;> decide
  obtain ⟨m, _, hm⟩ := fair_reaches_done fair alive active
  have loc := (history fair.1 m).locals i
  generalize hl : (r.stateAt m).base.proc i = l at loc hm
  cases loc with
  | done _ _ hd =>
    obtain ⟨j, _, hdec⟩ := hd
    exact ⟨j, _, hdec⟩
  | idle | access | decide => cases hm

/-- Strict ordering after the first `init` at a surviving port `i`. -/
theorem first_input_progress {r : Run n V} (fair : r.IsFairExecution tasks)
    {k : Nat} {i : Fin n} {v : V}
    (e : Event r k (.init i v)) (first : ∀ u, ¬ Before r k (.init i u))
    (alive : ¬ PathStopped r i) :
    ∃ m > k, ∃ d, Event r m (.decide i d) := by
  obtain ⟨m, d, hd⟩ := input_has_decision fair e alive
  obtain ⟨u, j, jm, hj⟩ := (decision_facts fair.1 hd).1
  exact ⟨m, Nat.lt_of_le_of_lt (Nat.le_of_not_gt fun lt => first u ⟨j, lt, hj⟩) jm, d, hd⟩

/-! ### Observable behavior -/

private def visibleLetter (e : Action n V × State n V) : Option (Action n V) :=
  Option.guard (external system) e.1

private def visibleCount (r : Run n V) := r.events.count visibleLetter

private theorem observable_iff {r : Run n V} {a : Action n V}
    (visible : external system a = true) (k : Nat) :
    (r.observable system).get? k = some a ↔ ∃ j, visibleCount r j = k ∧ Event r j a := by
  have word : r.observable system = r.events.filterMap visibleLetter := by
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    rfl
  rw [word, Word.filterMap_get?_iff]
  constructor
  · rintro ⟨j, rank, hit⟩
    obtain ⟨⟨b, t⟩, he, keep⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl, _⟩ := Option.guard_eq_some_iff.mp keep
    exact ⟨j, rank, t, he⟩
  · rintro ⟨j, rank, t, he⟩
    exact ⟨j, rank, by simp [he, visibleLetter, Option.guard, visible]⟩

private theorem visible_order {r : Run n V} {a : Action n V}
    (visible : external system a = true) {j k} (hit : Event r j a) (lt : j < k) :
    visibleCount r j < visibleCount r k := by
  obtain ⟨t, he⟩ := hit
  have le : visibleCount r (j + 1) ≤ visibleCount r k := Word.rank_mono _ lt
  change visibleCount r j + 1 ≤ visibleCount r k
  simpa [visibleCount, Word.count_succ, he, visibleLetter, Option.guard, visible] using le

private theorem observable_before {r : Run n V} {a : Action n V}
    (visible : external system a = true) {k} (h : Before r k a) :
    ∃ m < visibleCount r k, (r.observable system).get? m = some a := by
  obtain ⟨j, lt, e⟩ := h
  exact ⟨_, visible_order visible e lt, (observable_iff visible _).2 ⟨j, rfl, e⟩⟩

/-- The selected cell value always comes from an earlier input, also on unfair
executions and in traces missing inputs at some ports. -/
theorem trace_strong_validity {w : Word (Action n V)} (tr : IsTrace system w) :
    TraceStrongValidity w := by
  obtain ⟨r, run, rfl⟩ := tr
  intro k i v hit
  obtain ⟨j, rfl, e⟩ := (observable_iff rfl k).1 hit
  obtain ⟨m, lt, p, h⟩ := path_strong_validity run e
  obtain ⟨l, before, input⟩ := observable_before rfl ⟨m, lt, h⟩
  exact ⟨l, before, p, input⟩

/-- Internal RMW steps can be erased without changing the port order or
the set of visible decisions. -/
theorem trace_safety {w : Word (Action n V)} (tr : IsTrace system w) : TraceSafety w := by
  have valid : TraceStrongValidity w := trace_strong_validity tr
  obtain ⟨r, run, rfl⟩ := tr
  constructor
  · intro k i v hit
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl k).1 hit
    obtain ⟨u, h⟩ := (decision_facts run e).1
    obtain ⟨m, lt, input⟩ := observable_before rfl h
    exact ⟨m, lt, u, input⟩
  · intro k m i u v left right
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl k).1 left
    obtain ⟨l, rfl, f⟩ := (observable_iff rfl m).1 right
    exact congrArg (visibleCount r) (path_decision_unique run e f)
  · intro k m i j u v left right
    obtain ⟨p, _, e⟩ := (observable_iff rfl k).1 left
    obtain ⟨q, _, f⟩ := (observable_iff rfl m).1 right
    exact path_agreement run e f
  · intro v allEq k i d hit
    exact valid.to_validity allEq hit

/-- A surviving initialized port decides on every fair execution of the
RMW algorithm, even if other ports have yet to supply inputs. -/
theorem trace_per_port_progress {w : Word (Action n V)} (tr : IsFairTrace tasks w) :
    PerPortProgress w := by
  obtain ⟨r, fair, rfl⟩ := tr
  rintro i ⟨k, v, input⟩ live
  obtain ⟨j, _, e⟩ := (observable_iff rfl k).1 input
  have alive : ¬ PathStopped r i := by
    rintro ⟨p, stop⟩
    exact live ⟨visibleCount r p, (observable_iff rfl _).2 ⟨p, rfl, stop⟩⟩
  obtain ⟨m, d, dec⟩ := input_has_decision fair e alive
  exact ⟨visibleCount r m, d, (observable_iff rfl _).2 ⟨m, rfl, dec⟩⟩

/-- Lynch, Theorem 12.9. The single-cell RMW algorithm gives agreement safety on
all executions with one-shot inputs, and wait-free termination on fair executions.
The first conjunct includes the users' at-most-once input restriction as part
of port well-formedness. -/
theorem theorem_12_9 :
    (∀ w : Word (Action n V), IsTrace system w → UserWellFormed w →
      UserWellFormed w ∧ TraceSafety w) ∧
    (∀ w : Word (Action n V), IsFairTrace tasks w → WaitFreeTermination w) :=
  ⟨fun _ tr users => ⟨users, trace_safety tr⟩,
    fun _ tr => perPortProgress_implies_waitFree (trace_per_port_progress tr)⟩

end DistributedAlgorithms.SharedMemory.StoppingRMWAgreement
